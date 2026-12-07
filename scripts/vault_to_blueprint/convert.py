#!/usr/bin/env python3
"""Convert Rudolf Zeidler's Higson index theory vault into Blueprint LaTeX.

Usage::

    python3 scripts/vault_to_blueprint/convert.py PATH/TO/Higson-Index-Theory-Vault

The script reads the definition, statement and proof notes of the vault and
writes one LaTeX file per Blueprint chapter to ``blueprint/src/generated/``,
together with ``blueprint/src/generated/status_tables.tex`` (the tables of the
roadmap chapter).  It never writes into the vault.

* Every definition and statement becomes a Blueprint environment labelled
  ``def:``, ``thm:``, ``lem:``, ``prop:`` or ``rem:`` followed by the vault
  note name.  Its ``depends_on`` list becomes ``\\uses``; each proof is placed
  directly after its statement and its own ``depends_on`` list becomes the
  ``\\uses`` of the proof.  Inline Obsidian links that are not declared as
  dependencies are rendered as plain cross-references.
* Statements with a Mathlib counterpart listed in ``mathlib.py`` receive
  ``\\lean`` and ``\\mathlibok``.
* The formalisation status in Zeidler's IndexTheory library (the directory
  ``IndexTheory/`` of this repository) is read from
  ``data/zeidler_lean_status.json``: ``complete`` items receive ``\\lean`` and
  ``\\leanok`` (statement and proof), ``partial`` items receive ``\\lean`` only,
  ``related`` items list the declarations in the text only.
* ``source`` and ``source_location`` become citations of the bibliography in
  ``blueprint/src/chapters/bibliography.tex``.

The chapter plan is in ``structure.py``.
"""

from __future__ import annotations

import json
import re
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))

from structure import CHAPTERS, GUIDE_LABELS, SOURCE_KEYS  # noqa: E402
from mathlib import MATHLIB  # noqa: E402

OUT = REPO / "blueprint" / "src" / "generated"

# --------------------------------------------------------------------------
# Reading the vault
# --------------------------------------------------------------------------


def parse_frontmatter(text: str) -> tuple[dict, str]:
    """Parse the small YAML subset used by the vault."""
    if not text.startswith("---"):
        return {}, text
    end = text.index("\n---", 3)
    fm_text = text[3:end]
    body = text[end + 4:].lstrip("\n")
    data: dict = {}
    key = None
    for line in fm_text.splitlines():
        if not line.strip():
            continue
        m = re.match(r"^([A-Za-z_]+):\s*(.*)$", line)
        if m:
            key, val = m.group(1), m.group(2).strip()
            if val == "[]":
                data[key] = []
            elif val == "":
                data[key] = []
            else:
                data[key] = unquote(val)
        elif line.lstrip().startswith("- ") and key is not None:
            data.setdefault(key, [])
            if not isinstance(data[key], list):
                data[key] = [data[key]]
            data[key].append(unquote(line.lstrip()[2:].strip()))
    return data, body


def unquote(s: str) -> str:
    if len(s) >= 2 and s[0] == s[-1] and s[0] in "\"'":
        s = s[1:-1]
    return s.replace("\\\"", "\"")


def link_target(s: str) -> str:
    m = re.match(r"\[\[([^\]|#]+)", s)
    return m.group(1) if m else s


class Note:
    def __init__(self, path: Path):
        self.path = path
        self.name = path.stem
        self.folder = path.parent.name
        self.fm, self.body = parse_frontmatter(path.read_text(encoding="utf-8"))
        self.kind = self.fm.get("kind", "")
        self.title = self.fm.get("title", self.name)
        self.label_kind = self.fm.get("label", "")
        self.deps = [link_target(x) for x in self.fm.get("depends_on", [])]
        self.proofs = [link_target(x) for x in self.fm.get("proofs", [])]
        self.proves = link_target(self.fm.get("proves", "")) if self.fm.get("proves") else None
        self.source = link_target(self.fm.get("source", "")) if self.fm.get("source") else None
        self.source_location = self.fm.get("source_location")


def load_vault(vault: Path) -> dict[str, Note]:
    notes = {}
    for folder in ("definitions", "statements", "proofs"):
        for p in sorted((vault / folder).glob("*.md")):
            n = Note(p)
            notes[n.name] = n
    return notes


def load_reviews(vault: Path) -> dict[tuple[str, str], tuple[str, str]]:
    """Latest recorded review per (note, review kind): (timestamp, result)."""
    latest: dict[tuple[str, str], tuple[str, str]] = {}
    for p in (vault / "reviews").glob("*/*.md"):
        fm, _ = parse_frontmatter(p.read_text(encoding="utf-8"))
        kind = fm.get("kind")
        if kind not in ("proof_review", "clarity_review"):
            continue
        target = link_target(fm.get("proof") or fm.get("note") or "")
        stamp, result = fm.get("reviewed_at", ""), fm.get("result", "")
        key = (target, kind)
        if key not in latest or stamp > latest[key][0]:
            latest[key] = (stamp, result)
    return latest


# --------------------------------------------------------------------------
# Labels
# --------------------------------------------------------------------------

ENV_OF_LABEL = {
    "theorem": ("theorem", "thm"),
    "proposition": ("proposition", "prop"),
    "lemma": ("lemma", "lem"),
    "corollary": ("corollary", "cor"),
    "claim": ("lemma", "lem"),
    "remark": ("remark", "rem"),
}


def env_and_prefix(note: Note) -> tuple[str, str]:
    if note.kind == "definition":
        return "definition", "def"
    return ENV_OF_LABEL.get(note.label_kind or "proposition", ("proposition", "prop"))


LABELS: dict[str, str] = {}
CHAPTER_OF: dict[str, str] = {}  # label -> chapter id (the web page containing it)


def blink(lab: str, text: str) -> str:
    chap = CHAPTER_OF.get(lab) or lab.split(":", 1)[1].split("--")[0]
    return r"\blink{" + lab + "}{" + chap + "}{" + text + "}"


def label_of(name: str) -> str | None:
    if name in LABELS:
        return LABELS[name]
    if name in GUIDE_LABELS:
        return GUIDE_LABELS[name]
    return None


# --------------------------------------------------------------------------
# Markdown to LaTeX
# --------------------------------------------------------------------------

TEXT_ESCAPES = {
    "&": r"\&", "%": r"\%", "#": r"\#", "_": r"\_", "^": r"\^{}",
    "~": r"\textasciitilde{}", "{": r"\{", "}": r"\}", "\\": r"\textbackslash{}",
    "$": r"\$",
}

PH = "\x00"

# Unicode mathematics occurring in running text (mainly in note titles).
TEXT_UNICODE_MATH = {
    "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}", "ℤ": r"\mathbb{Z}", "ℕ": r"\mathbb{N}",
    "ⁿ": r"^{n}", "ᵏ": r"^{k}", "ᵐ": r"^{m}", "²": r"^{2}", "⊗": r"\otimes", "⊕": r"\oplus",
    "𝔄": r"\mathfrak{A}", "≅": r"\cong", "→": r"\to", "∘": r"\circ", "×": r"\times",
    "α": r"\alpha", "β": r"\beta", "γ": r"\gamma", "δ": r"\delta", "ε": r"\varepsilon",
    "θ": r"\theta", "ι": r"\iota", "λ": r"\lambda", "σ": r"\sigma", "τ": r"\tau",
    "φ": r"\varphi", "ψ": r"\psi", "Λ": r"\Lambda", "Δ": r"\Delta", "Θ": r"\Theta",
    "Φ": r"\Phi", "Ψ": r"\Psi", "Γ": r"\Gamma", "Ω": r"\Omega", "≤": r"\le", "≥": r"\ge",
}


# British spelling of the running text.  Quotations from the literature
# (plain block quotes) keep the original spelling; mathematics, code, labels,
# vault note names and Lean names are never changed.
BRITISH = True
_IZE = re.compile(r"\b([A-Za-z]{2,}?)(i|y)z(e|es|ed|ing|ings|ation|ations|able|er|ers|ability)\b")
_IZE_KEEP = {"s", "si", "sei", "pri", "capsi", "bla", "ga", "ma", "co", "do", "fro", "free"}
_WORDS = {
    "fiber": "fibre", "fibers": "fibres", "fibered": "fibred", "fiberwise": "fibrewise",
    "neighborhood": "neighbourhood", "neighborhoods": "neighbourhoods",
    "center": "centre", "centers": "centres", "centered": "centred",
    "behavior": "behaviour", "labeled": "labelled", "labeling": "labelling",
    "modeled": "modelled", "modeling": "modelling", "color": "colour", "colors": "colours",
    "analog": "analogue", "analogs": "analogues", "toward": "towards",
    "nonunital": "non-unital", "nondegenerate": "non-degenerate", "nonnegative": "non-negative",
    "nonzero": "non-zero", "nontrivial": "non-trivial", "nonempty": "non-empty",
    "nonsmooth": "non-smooth", "noncompact": "non-compact", "nonorientable": "non-orientable",
}


def british(s: str) -> str:
    if not BRITISH:
        return s

    def ize(m: re.Match) -> str:
        stem, letter, suffix = m.groups()
        if stem.lower() in _IZE_KEEP:
            return m.group(0)
        return stem + letter + "s" + suffix

    s = _IZE.sub(ize, s)

    def word(m: re.Match) -> str:
        w = m.group(0)
        r = _WORDS.get(w.lower())
        if r is None:
            return w
        return r[0].upper() + r[1:] if w[0].isupper() else r

    return re.sub(r"\b[A-Za-z]+\b", word, s)


def text_unicode(s: str) -> str:
    """Put runs of Unicode mathematical characters in running text into math mode."""
    pat = "[" + "".join(re.escape(c) for c in TEXT_UNICODE_MATH) + "]+"
    return re.sub(pat, lambda m: "$" + "".join(TEXT_UNICODE_MATH[c] + " " for c in m.group(0)).rstrip() + "$", s)


def escape_text(s: str) -> str:
    return "".join(TEXT_ESCAPES.get(c, c) for c in s)


def fix_math(m: str) -> str:
    """Adapt Obsidian (MathJax) mathematics to LaTeX."""
    m = re.sub(r"\\tag(?=[0-9A-Za-z(])([0-9A-Za-z.()]+)", r"\\tag{\1}", m)
    # \xmapsto (mathtools) is not available in every MathJax configuration
    m = re.sub(r"\\xmapsto\{([^{}]*)\}", r"\\overset{\1}{\\longmapsto}", m)
    # a line break followed by a bracket on the next line is not an optional
    # argument in LaTeX, but MathJax reads it as one
    m = re.sub(r"\\\\(\s+)\[", r"\\\\{}\1[", m)
    m = m.replace("%", r"\%")
    m = re.sub(r"(?<!\\)#", r"\\#", m)
    return m


class Inline:
    """Inline conversion with placeholders for protected material."""

    def __init__(self, ctx: "Context"):
        self.ctx = ctx
        self.store: list[str] = []

    def keep(self, latex: str) -> str:
        self.store.append(latex)
        return f"{PH}{len(self.store) - 1}{PH}"

    def convert(self, s: str) -> str:
        # code spans
        s = re.sub(r"`([^`]+)`", lambda m: self.keep(r"\texttt{" + escape_text(m.group(1)) + "}"), s)
        # embeds and wikilinks
        s = re.sub(r"!?\[\[([^\]]+)\]\]", lambda m: self.keep(self.ctx.wikilink(m.group(1))), s)
        # markdown links
        s = re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)",
                   lambda m: self.keep(r"\href{" + m.group(2).replace("%", r"\%").replace("#", r"\#") + "}{"
                                       + Inline(self.ctx).convert(m.group(1)) + "}"), s)
        # inline mathematics (display mathematics is handled at block level)
        s = re.sub(r"(?<![\\$])\$(?!\$)((?:\\\$|[^$])+?)\$(?!\$)",
                   lambda m: self.keep("$" + fix_math(m.group(1)) + "$"), s)
        s = re.sub(r"\$\$(.+?)\$\$", lambda m: self.keep(r"\[" + fix_math(m.group(1)) + r"\]"), s)
        # markdown backslash escapes
        s = re.sub(r"\\([*_\[\]|`$#>()!.+\-])", lambda m: self.keep(escape_text(m.group(1))), s)
        # emphasis
        s = re.sub(r"\*\*(?!\s)(.+?)(?<!\s)\*\*", lambda m: "\x02" + m.group(1) + "\x03", s)
        s = re.sub(r"(?<![*\w])\*(?![\s*])(.+?)(?<![\s*])\*(?![*\w])", lambda m: "\x04" + m.group(1) + "\x05", s)
        s = re.sub(r"(?<![\w\\])_(?![\s_])(.+?)(?<![\s_])_(?!\w)", lambda m: "\x04" + m.group(1) + "\x05", s)
        s = text_unicode(escape_text(british(s)))
        s = (s.replace("\x02", r"\textbf{").replace("\x03", "}")
              .replace("\x04", r"\emph{").replace("\x05", "}"))
        s = s.replace("<br>", r"\newline ")
        # restore placeholders (possibly nested)
        for _ in range(4):
            s = re.sub(PH + r"(\d+)" + PH, lambda m: self.store[int(m.group(1))], s)
        return s


class Context:
    """Conversion context of one note (for links and citations)."""

    def __init__(self, notes: dict[str, Note], current: str):
        self.notes = notes
        self.current = current

    def wikilink(self, inner: str) -> str:
        target, _, alias = inner.partition("|")
        target, _, _heading = target.partition("#")
        target = target.strip()
        if target.startswith("sources/") or target in SOURCE_KEYS:
            key = SOURCE_KEYS.get(target)
            if key is None:
                return Inline(self).convert(alias or target)
            return (Inline(self).convert(alias) + r"~\cite{" + key + "}") if alias else r"\cite{" + key + "}"
        lab = label_of(target)
        if alias:
            text = Inline(self).convert(alias)
        elif target in self.notes:
            text = Inline(self).convert(self.notes[target].title)
        else:
            text = escape_text(target.replace("_", " "))
        if lab is None:
            return text
        return blink(lab, text)

    def cite_source(self, note: Note) -> str:
        if not note.source:
            return ""
        key = SOURCE_KEYS.get(note.source)
        loc = note.source_location
        if key is None:
            return escape_text(note.source)
        if loc:
            return r"\cite[" + Inline(self).convert(loc).replace("]", "{]}") + "]{" + key + "}"
        return r"\cite{" + key + "}"


LIST_RE = re.compile(r"^( *)([-*+]|\d+[.)]) +(.*)$")


def convert_blocks(lines: list[str], ctx: Context, heading_cmd: str = "note") -> str:
    """Convert a list of Markdown lines (block level)."""
    out: list[str] = []
    i = 0
    n = len(lines)
    para: list[str] = []

    def flush():
        if para:
            out.append(Inline(ctx).convert("\n".join(para)))
            out.append("")
            para.clear()

    while i < n:
        line = lines[i]
        stripped = line.strip()
        if not stripped:
            flush()
            i += 1
            continue
        # display mathematics
        if stripped.startswith("$$"):
            flush()
            rest = stripped[2:]
            if rest.rstrip().endswith("$$") and len(rest.rstrip()) >= 2:
                content = rest.rstrip()[:-2]
                trailing = ""
                i += 1
            else:
                buf = [rest] if rest else []
                i += 1
                trailing = ""
                while i < n:
                    s = lines[i].rstrip()
                    if "$$" in s:
                        before, _, after = s.partition("$$")
                        if before.strip():
                            buf.append(before)
                        trailing = after.strip()
                        i += 1
                        break
                    buf.append(s)
                    i += 1
                content = "\n".join(buf)
            out.append(r"\[" + "\n" + fix_math(content.strip()) + "\n" + r"\]")
            if trailing:
                out.append(Inline(ctx).convert(trailing))
            continue
        # headings
        m = re.match(r"^(#{1,6})\s+(.*)$", stripped)
        if m:
            flush()
            title = Inline(ctx).convert(m.group(2).strip())
            if heading_cmd == "section":
                level = len(m.group(1))
                cmd = {1: "section", 2: "subsection"}.get(level, "subsubsection")
                out.append("\\" + cmd + "*{" + title + "}")
            else:
                out.append(r"\par\medskip\noindent\textbf{" + title + ".}\\enspace")
            i += 1
            continue
        # block quotes and callouts
        if stripped.startswith(">"):
            flush()
            quote = []
            while i < n and lines[i].strip().startswith(">"):
                q = lines[i].strip()[1:]
                quote.append(q[1:] if q.startswith(" ") else q)
                i += 1
            cm = re.match(r"^\[!(\w+)\][-+]?\s*(.*)$", quote[0].strip()) if quote else None
            if cm:
                kind, title = cm.group(1).lower(), cm.group(2).strip()
                if not title:
                    title = {"info": "Source", "warning": "Warning"}.get(kind, kind.capitalize())
                inner = convert_blocks(quote[1:], ctx)
                env = "provenance" if kind == "info" else "caveat"
                out.append(r"\begin{" + env + "}{" + Inline(ctx).convert(title) + "}\n" + inner.strip() + "\n\\end{" + env + "}")
            else:
                # quotations keep the spelling of the quoted source
                global BRITISH
                saved, BRITISH = BRITISH, False
                try:
                    out.append("\\begin{quote}\n" + convert_blocks(quote, ctx).strip() + "\n\\end{quote}")
                finally:
                    BRITISH = saved
            continue
        # tables
        if stripped.startswith("|"):
            flush()
            rows = []
            while i < n and lines[i].strip().startswith("|"):
                rows.append(lines[i].strip())
                i += 1
            out.append(convert_table(rows, ctx))
            continue
        # horizontal rules
        if re.match(r"^(-{3,}|\*{3,})$", stripped):
            flush()
            out.append(r"\par\noindent\rule{\linewidth}{0.4pt}")
            i += 1
            continue
        # lists
        m = LIST_RE.match(line)
        if m and len(m.group(1)) <= 3:
            flush()
            i = convert_list(lines, i, ctx, out)
            continue
        para.append(line)
        i += 1
    flush()
    return "\n".join(out).strip() + "\n"


def convert_list(lines: list[str], i: int, ctx: Context, out: list[str]) -> int:
    n = len(lines)
    first = LIST_RE.match(lines[i])
    ordered = first.group(2)[0].isdigit()
    base_indent = len(first.group(1))
    items: list[list[str]] = []
    start_num = int(re.match(r"\d+", first.group(2)).group(0)) if ordered else 1
    while i < n:
        line = lines[i]
        m = LIST_RE.match(line)
        if m and len(m.group(1)) == base_indent and (m.group(2)[0].isdigit() == ordered):
            items.append([m.group(3)])
            content_indent = len(m.group(1)) + len(m.group(2)) + 1
            i += 1
            in_math = m.group(3).strip().startswith("$$") and m.group(3).count("$$") == 1
            while i < n:
                l2 = lines[i]
                if in_math:
                    items[-1].append(l2.strip())
                    if "$$" in l2:
                        in_math = False
                    i += 1
                    continue
                if not l2.strip():
                    # blank line: continue only if the next non-blank line is indented
                    j = i + 1
                    while j < n and not lines[j].strip():
                        j += 1
                    if j < n and (len(lines[j]) - len(lines[j].lstrip())) >= max(2, content_indent - 1) and not (
                            LIST_RE.match(lines[j]) and len(LIST_RE.match(lines[j]).group(1)) == base_indent):
                        items[-1].append("")
                        i += 1
                        continue
                    break
                m2 = LIST_RE.match(l2)
                if m2 and len(m2.group(1)) <= base_indent:
                    break
                indent = len(l2) - len(l2.lstrip())
                if indent >= 2:
                    items[-1].append(l2[min(indent, content_indent):])
                else:
                    if l2.lstrip().startswith(("|", ">", "#")):
                        break
                    items[-1].append(l2)
                if l2.strip().startswith("$$") and l2.strip().count("$$") == 1:
                    in_math = True
                i += 1
            continue
        break
    env = "enumerate" if ordered else "itemize"
    res = ["\\begin{" + env + "}"]
    if ordered and start_num != 1:
        res.append(r"\setcounter{enumi}{" + str(start_num - 1) + "}")
    for it in items:
        res.append(r"\item " + convert_blocks(it, ctx).strip())
    res.append("\\end{" + env + "}")
    out.append("\n".join(res))
    return i


def split_row(row: str) -> list[str]:
    row = row.strip()
    if row.startswith("|"):
        row = row[1:]
    if row.endswith("|") and not row.endswith("\\|"):
        row = row[:-1]
    cells, cur, in_math, k = [], "", False, 0
    while k < len(row):
        c = row[k]
        if c == "\\" and k + 1 < len(row) and row[k + 1] == "|":
            cur += r"\|" if in_math else "|"
            k += 2
            continue
        if c == "$":
            in_math = not in_math
        if c == "|" and not in_math:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += c
        k += 1
    cells.append(cur.strip())
    return cells


def convert_table(rows: list[str], ctx: Context) -> str:
    parsed = [split_row(r) for r in rows if not re.match(r"^\|?\s*:?-{2,}", r.strip())]
    ncols = max(len(r) for r in parsed)
    width = f"{0.95 / ncols:.3f}"
    spec = "|".join([f"p{{{width}\\linewidth}}"] * ncols)
    body = []
    for k, r in enumerate(parsed):
        r = r + [""] * (ncols - len(r))
        cells = [Inline(ctx).convert(c) for c in r]
        if k == 0:
            cells = [r"\textbf{" + c + "}" for c in cells]
        body.append(" & ".join(cells) + r" \\ \hline")
    return ("\\begin{center}\\small\n\\begin{tabular}{|" + spec + "|}\n\\hline\n" + "\n".join(body)
            + "\n\\end{tabular}\n\\end{center}")


# --------------------------------------------------------------------------
# Notes to Blueprint environments
# --------------------------------------------------------------------------


def tt(s: str) -> str:
    return r"\texttt{" + escape_text(s).replace(".", r".\allowbreak{}") + "}"


def uses_line(names: list[str], self_name: str | None = None) -> str:
    labs = []
    for d in names:
        if d == self_name:
            continue
        lab = LABELS.get(d)
        if lab and lab not in labs:
            labs.append(lab)
    return r"\uses{" + ", ".join(labs) + "}" if labs else ""


LEAN_STATUS_TEXT = {
    "complete": "formalised",
    "partial": "partially formalised",
    "related": "related declarations",
}


def lean_status_block(name: str, lean_status: dict, ctx: "Context") -> tuple[list[str], str, bool]:
    """``\\lean``/``\\leanok`` lines, the annotation in the text, and whether the proof is formalised."""
    entry = lean_status.get(name)
    if not entry or entry["status"] not in LEAN_STATUS_TEXT:
        return [], "", False
    decls = entry["plain"] + entry["real"]
    head = []
    if entry["status"] in ("complete", "partial") and decls:
        head.append(r"\lean{" + ", ".join(decls) + "}")
    if entry["status"] == "complete":
        head.append(r"\leanok")
    parts = []
    if entry["plain"]:
        parts.append(", ".join(tt(d) for d in entry["plain"]))
    if entry["real"]:
        parts.append("Real version: " + ", ".join(tt(d) for d in entry["real"]))
    comment = Inline(ctx).convert(entry.get("comment", "")).strip()
    text = (r"\leanstatus{" + LEAN_STATUS_TEXT[entry["status"]] + "}{" + "; ".join(parts) + "}{"
            + comment + "}")
    return head, text, entry["status"] == "complete"


GAP_NOTES: dict[str, str] = {}


def note_env(note: Note, notes: dict[str, Note], lean_status: dict, reviews: dict) -> str:
    ctx = Context(notes, note.name)
    lean_head, lean_text, proof_ok = lean_status_block(note.name, lean_status, ctx)
    env, _ = env_and_prefix(note)
    title = Inline(ctx).convert(note.title)
    lines = [f"% vault note: {note.folder}/{note.name}.md",
             r"\begin{" + env + "}[" + title.replace("]", "{]}") + "]",
             r"\label{" + LABELS[note.name] + "}"]
    u = uses_line(note.deps, note.name)
    if u:
        lines.append(u)
    if MATHLIB.get(note.name, {}).get("exact"):
        lines.append(r"\lean{" + ", ".join(MATHLIB[note.name]["names"]) + "}")
        lines.append(r"\mathlibok")
    lines.extend(lean_head)
    if note.kind == "proposition" and not note.proofs:
        lines.append(r"\notready")
    if note.kind == "external_proposition":
        lines.append(r"\externalinput{" + ctx.cite_source(note) + "}")
    lines.append(convert_blocks(note.body.splitlines(), ctx).rstrip())
    if note.name in MATHLIB and not MATHLIB[note.name].get("exact"):
        lines.append(r"\mathlibnote{" + ", ".join(tt(x) for x in MATHLIB[note.name]["names"]) + "}{"
                     + MATHLIB[note.name]["comment"] + "}")
    if lean_text:
        lines.append(lean_text)
    src = ctx.cite_source(note) if note.kind != "external_proposition" else ""
    lines.append(r"\vaultnote{" + escape_text(note.name) + "}{" + (" Source: " + src + "." if src else "") + "}")
    clarity = reviews.get((note.name, "clarity_review"))
    if clarity and clarity[1] not in ("clear",):
        lines.append(r"\reviewflag{latest recorded clarity review: " + escape_text(clarity[1]) + "}")
        GAP_NOTES[note.name] = f"clarity review {clarity[1]}"
    lines.append(r"\end{" + env + "}")
    out = "\n".join(lines) + "\n"
    if proof_ok and not note.proofs and note.kind == "external_proposition":
        # a quoted statement that the Lean library proves: record the Lean proof
        out += ("\\begin{proof}\n\\leanok\n"
                "Not proved in this Blueprint (external input); the Lean declarations listed above prove it.\n"
                "\\end{proof}\n")
    for pname in note.proofs:
        proof = notes[pname]
        pctx = Context(notes, pname)
        plines = [f"% vault note: proofs/{pname}.md", r"\begin{proof}"]
        u = uses_line(proof.deps, note.name)
        if u:
            plines.append(u)
        if proof_ok:
            plines.append(r"\leanok")
        plines.append(convert_blocks(proof.body.splitlines(), pctx).rstrip())
        pr = reviews.get((pname, "proof_review"))
        if pr and pr[1] != "correct":
            plines.append(r"\reviewflag{latest recorded proof review: " + escape_text(pr[1]) + "}")
            GAP_NOTES[note.name] = f"proof review {pr[1]}"
        psrc = pctx.cite_source(proof)
        plines.append(r"\vaultnote{" + escape_text(pname) + "}{" + (" Source: " + psrc + "." if psrc else "") + "}")
        plines.append(r"\end{proof}")
        out += "\n".join(plines) + "\n"
    return out


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def main(vault: Path) -> None:
    notes = load_vault(vault)
    reviews = load_reviews(vault)
    lean_status = json.loads((HERE / "data" / "zeidler_lean_status.json").read_text(encoding="utf-8"))
    unknown = sorted(set(lean_status) - {n for n, v in notes.items() if v.kind != "proof"})
    if unknown:
        raise SystemExit(f"data/zeidler_lean_status.json: unknown notes {unknown}")

    # assignment checks
    placed: dict[str, tuple[str, str]] = {}
    for cid, _, sections in CHAPTERS:
        for sid, _, names in sections:
            for nm in names:
                if nm in placed:
                    raise SystemExit(f"note {nm} placed twice")
                if nm not in notes:
                    raise SystemExit(f"unknown note {nm}")
                placed[nm] = (cid, sid)
    missing = [n for n, v in notes.items() if v.kind != "proof" and n not in placed]
    if missing:
        raise SystemExit(f"notes not placed: {missing}")
    for n, v in notes.items():
        if v.kind == "proof" and (v.proves not in notes or n not in notes[v.proves].proofs):
            raise SystemExit(f"proof {n} does not match its statement")

    for n, v in notes.items():
        if v.kind != "proof":
            LABELS[n] = env_and_prefix(v)[1] + ":" + n
            CHAPTER_OF[LABELS[n]] = placed[n][0]

    OUT.mkdir(parents=True, exist_ok=True)
    for old in OUT.glob("*.tex"):
        old.unlink()
    header = ("% This file is generated by scripts/vault_to_blueprint/convert.py from\n"
              "% Rudolf Zeidler's Higson index theory vault.  See scripts/vault_to_blueprint/README.md.\n")
    prose = REPO / "blueprint" / "src" / "prose"
    chapter_files = []
    for cid, ctitle, sections in CHAPTERS:
        parts = [header, r"\chapter{" + escape_text(ctitle).replace(r"\-\-", "--") + "}",
                 r"\label{chap:" + cid + "}", ""]
        if (prose / f"{cid}.tex").exists():
            parts.append(r"\input{prose/" + cid + "}\n")
        for sid, stitle, names in sections:
            parts.append(r"\section{" + escape_text(stitle).replace(r"\-\-", "--") + "}")
            parts.append(r"\label{sec:" + cid + "--" + sid + "}\n")
            if (prose / f"{cid}--{sid}.tex").exists():
                parts.append(r"\input{prose/" + cid + "--" + sid + "}\n")
            for nm in names:
                parts.append(note_env(notes[nm], notes, lean_status, reviews))
        fname = f"{cid}.tex"
        (OUT / fname).write_text("\n".join(parts), encoding="utf-8")
        chapter_files.append(cid)

    (OUT / "chapters.tex").write_text(
        header + "".join(r"\input{generated/" + c + "}" + "\n" for c in chapter_files), encoding="utf-8")
    write_status_tables(notes, placed, lean_status, reviews)
    names = sorted({x for v in MATHLIB.values() for x in v["names"]})
    (HERE / "data" / "mathlib_names.txt").write_text("\n".join(names) + "\n", encoding="utf-8")
    print(f"wrote {len(chapter_files)} chapters with "
          f"{sum(1 for v in notes.values() if v.kind != 'proof')} statements/definitions and "
          f"{sum(1 for v in notes.values() if v.kind == 'proof')} proofs")


def write_status_tables(notes, placed, lean_status, reviews) -> None:
    """Per-chapter formalisation status for the roadmap chapter."""
    rows = []
    totals = defaultdict(int)
    for cid, ctitle, sections in CHAPTERS:
        names = [nm for _, _, ns in sections for nm in ns]
        defs = sum(1 for nm in names if notes[nm].kind == "definition")
        props = sum(1 for nm in names if notes[nm].kind == "proposition")
        ext = sum(1 for nm in names if notes[nm].kind == "external_proposition")
        st = [lean_status.get(nm, {}).get("status") for nm in names]
        zc, zp, zr = st.count("complete"), st.count("partial"), st.count("related")
        ml = sum(1 for nm in names if nm in MATHLIB)
        rows.append((cid, ctitle, defs, props, ext, zc, zp, zr, ml))
        for k, v in zip(("defs", "props", "ext", "zc", "zp", "zr", "ml"), (defs, props, ext, zc, zp, zr, ml)):
            totals[k] += v
    lines = [r"\begin{center}\small",
             r"\begin{tabular}{|p{0.32\linewidth}|r|r|r|r|r|r|r|}", r"\hline",
             r"\textbf{Chapter} & \textbf{Def.} & \textbf{Stat.} & \textbf{Ext.} & \textbf{Lean} & \textbf{Part.} & \textbf{Rel.} & \textbf{Mathlib (rel.)} \\ \hline"]
    for cid, ctitle, *vals in rows:
        lines.append(blink("chap:" + cid, escape_text(ctitle)) + " & " + " & ".join(map(str, vals)) + r" \\ \hline")
    lines.append(r"\textbf{Total} & " + " & ".join(str(totals[k]) for k in ("defs", "props", "ext", "zc", "zp", "zr", "ml")) + r" \\ \hline")
    lines += [r"\end{tabular}", r"\end{center}"]
    (OUT / "status_tables.tex").write_text(
        "% generated by scripts/vault_to_blueprint/convert.py\n" + "\n".join(lines) + "\n", encoding="utf-8")

    # notes flagged in the vault's review records or without proof
    flagged = []
    for nm, reason in sorted(GAP_NOTES.items()):
        flagged.append(r"\item " + blink(LABELS[nm], Inline(Context(notes, nm)).convert(notes[nm].title))
                       + ": latest recorded " + escape_text(reason) + ".")
    (OUT / "review_flags.tex").write_text(
        "% generated by scripts/vault_to_blueprint/convert.py\n\\begin{itemize}\n" + "\n".join(flagged)
        + "\n\\end{itemize}\n", encoding="utf-8")

    # statements without any Lean counterpart, per chapter
    out = []
    for cid, ctitle, sections in CHAPTERS:
        names = [nm for _, _, ns in sections for nm in ns
                 if notes[nm].kind != "external_proposition" and nm not in lean_status and nm not in MATHLIB]
        if not names:
            continue
        refs = ", ".join(r"\ref{" + LABELS[nm] + "}" for nm in names)
        out.append(r"\item " + blink("chap:" + cid, escape_text(ctitle)) + " (" + str(len(names)) + "): " + refs + ".")
    (OUT / "unformalised.tex").write_text(
        "% generated by scripts/vault_to_blueprint/convert.py\n\\begin{itemize}\n" + "\n".join(out)
        + "\n\\end{itemize}\n", encoding="utf-8")

    # partially formalised and related items, with what is missing
    for status, fname in (("partial", "lean_partial.tex"), ("related", "lean_related.tex")):
        out = []
        for cid, ctitle, sections in CHAPTERS:
            for nm in (nm for _, _, ns in sections for nm in ns):
                entry = lean_status.get(nm)
                if entry and entry["status"] == status:
                    ctx = Context(notes, nm)
                    out.append(r"\item \ref{" + LABELS[nm] + "} " + blink(LABELS[nm], Inline(ctx).convert(notes[nm].title))
                               + ": " + Inline(ctx).convert(entry["comment"]).strip())
        (OUT / fname).write_text(
            "% generated by scripts/vault_to_blueprint/convert.py\n\\begin{itemize}\n" + "\n".join(out)
            + "\n\\end{itemize}\n", encoding="utf-8")

    # Mathlib counterparts
    rows = [r"\begin{center}\small", r"\begin{tabular}{|p{0.3\linewidth}|p{0.62\linewidth}|}", r"\hline",
            r"\textbf{Item} & \textbf{Related Mathlib declarations} \\ \hline"]
    for nm, entry in MATHLIB.items():
        rows.append(r"\ref{" + LABELS[nm] + "} " + blink(LABELS[nm], Inline(Context(notes, nm)).convert(notes[nm].title))
                    + " & " + ", ".join(tt(x) for x in entry["names"]) + r" \\ \hline")
    rows += [r"\end{tabular}", r"\end{center}"]
    (OUT / "mathlib_table.tex").write_text(
        "% generated by scripts/vault_to_blueprint/convert.py\n" + "\n".join(rows) + "\n", encoding="utf-8")

    # Starting points: items on the route to a principal theorem which have no
    # Lean counterpart yet, but all of whose dependencies (in the statement or
    # in the proof) are external inputs or cited by IndexTheory.
    graph = {}
    for nm, v in notes.items():
        if v.kind == "proof":
            continue
        deps = set(v.deps)
        for p in v.proofs:
            deps |= set(notes[p].deps)
        deps.discard(nm)
        graph[nm] = deps

    def closure(root: str) -> set[str]:
        seen, todo = set(), [root]
        while todo:
            for d in graph[todo.pop()]:
                if d not in seen:
                    seen.add(d)
                    todo.append(d)
        return seen

    def covered(nm: str) -> bool:
        return lean_status.get(nm, {}).get("status") == "complete" or notes[nm].kind == "external_proposition"

    items = []
    for root in ("joint_index_theorem", "cohomological_index_formula"):
        cl = closure(root) | {root}
        ready = sorted((x for x in cl if not covered(x) and all(covered(d) for d in graph[x])),
                       key=lambda x: (placed[x][0], x))
        missing = sum(1 for x in cl if not covered(x))
        refs = ", ".join(r"\ref{" + LABELS[x] + "} (" + escape_text(x) + ")" for x in ready)
        items.append(r"\item " + blink(LABELS[root], Inline(Context(notes, root)).convert(notes[root].title))
                     + f": depends on {len(cl) - 1} items, of which {missing} are neither formalised completely in "
                     + "IndexTheory nor external inputs.  Items that are not formalised but all of whose "
                     + "dependencies are formalised or external inputs: " + refs + ".")
    (OUT / "starting_points.tex").write_text(
        "% generated by scripts/vault_to_blueprint/convert.py\n\\begin{itemize}\n" + "\n".join(items)
        + "\n\\end{itemize}\n", encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(Path(sys.argv[1]).resolve())
