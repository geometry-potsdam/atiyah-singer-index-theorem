#!/usr/bin/env python3
"""Generate the Verso Blueprint from Rudolf Zeidler's Higson index theory vault.

Usage::

    python3 scripts/vault_to_verso/convert.py PATH/TO/Higson-Index-Theory-Vault

The script reads the vault (it never writes into it) and writes

* ``Blueprint/Chapters/*.lean``: one Verso chapter per topic guide of the vault,
* ``Blueprint/Chapters/Bibliography.lean``: the bibliography,
* ``Blueprint/Document.lean``: the top-level Blueprint document,
* ``Blueprint.lean``: the root module of the library ``Blueprint`` (imports only, in the
  format of ``lake exe mk_all``).

Placement.  The chapters follow the topic guides listed in the vault's table of
contents.  Every definition and statement note is placed exactly once: in the
section of the first guide (in reading order) that mentions it, at the position
of its embed if the guide embeds it, otherwise after the text of that section.
The introduction and the source guide only link to results.  Notes that no
guide mentions are placed in the chapter of the first note that depends on
them (section "Further results"); the script fails if a note remains unplaced.
An embed of a note that is placed elsewhere is shown as a graft of that note.

Blueprint nodes.  The Blueprint label of a note is its vault name.  Its
``depends_on`` list becomes ``uses``; the proofs of a statement are combined
in the ``proof`` block of its label, with the union of their ``depends_on``
lists as proof ``uses``.  Inline links become link-only references
(``bpref``), so the dependency graph contains exactly the vault's declared
dependencies.  ``source`` and ``source_location`` are shown as a source line
linking to the bibliography.  The latest recorded proof and clarity reviews
are shown when they are not ``correct`` or ``clear`` and recorded as tags.

Formalisation.  ``data/zeidler_lean_status.json`` records, per note, the
declarations of the Lean library ``IndexTheory`` that formalise it:
``complete`` notes are attached to their declarations with ``(lean := ...)``,
so Verso Blueprint computes their status from the Lean code; ``partial`` and
``related`` notes list the declarations in the text only and are tagged
``lean-partial`` or ``lean-related``.

Text.  Markdown is converted to Verso markup.  Running text is converted to
British spelling; quotations (plain block quotes), mathematics, code, labels
and names are left unchanged.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
CHAPTER_DIR = REPO / "Blueprint" / "Chapters"
STATUS_FILE = HERE / "data" / "zeidler_lean_status.json"

# Topic guides of the vault, in the order of its table of contents:
# (guide note, chapter module, places notes?).
GUIDES = [
    ("introduction", "Introduction", False),
    ("conventions_and_foundations", "Foundations", True),
    ("oscillator_theorem", "Oscillator", True),
    ("index_theorem", "IndexTheorem", True),
    ("bott_periodicity_guide", "BottPeriodicity", True),
    ("cohomological_index_guide", "CohomologicalIndex", True),
    ("long_exact_sequences_guide", "LongExactSequences", True),
    ("source_dispositions", "Sources", False),
]

# Bibliography: vault source file -> key; key -> (short citation, entry in Verso markup).
SOURCE_KEYS = {
    "sources/pdf/higson-1993-k-theory-proof-index-theorem.pdf": "Higson1993",
    "sources/arxiv/2410.21606v1/main.tex": "Datta2024",
    "sources/arxiv/2410.21606v1.pdf": "Datta2024",
    "sources/pdf/lance-1995-hilbert-cstar-modules.pdf": "Lance1995",
    "sources/pdf/higson-guentner-2004-group-cstar-algebras-k-theory.pdf": "HigsonGuentner2004",
    "sources/arxiv/math_9906106v2/main.tex": "Trout2000",
    "sources/arxiv/math_9906106v2.pdf": "Trout2000",
    "sources/arxiv/math_9906098v2/main.tex": "Trout1999",
    "sources/arxiv/math_9906098v2.pdf": "Trout1999",
    "sources/pdf/raeburn-thompson-2003-countably-generated-hilbert-modules.pdf": "RaeburnThompson2003",
    "sources/pdf/atiyah-1966-k-theory-and-reality.pdf": "Atiyah1966",
    "sources/pdf/atiyah-singer-1971-index-IV.pdf": "AtiyahSingerIV",
    "sources/pdf/atiyah-singer-1971-index-V.pdf": "AtiyahSingerV",
    "sources/pdf/blackadar-1998-k-theory-operator-algebras.pdf": "Blackadar1998",
    "sources/pdf/atiyah-bott-shapiro-1964-clifford-modules.pdf": "AtiyahBottShapiro1964",
    "sources/pdf/murphy-1990-cstar-algebras-operator-theory.pdf": "Murphy1990",
    "sources/pdf/higson-roe-2000-analytic-k-homology.pdf": "HigsonRoe2000",
    "sources/pdf/shubin-2001-pseudodifferential-operators-spectral-theory.pdf": "Shubin2001",
    "sources/pdf/taylor-2023-pde-I-basic-theory.pdf": "TaylorPDE1",
    "sources/pdf/taylor-2023-pde-II-qualitative-linear.pdf": "TaylorPDE2",
    "sources/pdf/bott-tu-1982-differential-forms-algebraic-topology.pdf": "BottTu1982",
    "sources/pdf/hatcher-2017-vector-bundles-k-theory.pdf": "HatcherVBKT",
    "sources/pdf/hatcher-algebraic-topology-online-2022.pdf": "HatcherAT",
}

BIBLIOGRAPHY = [
    ("AtiyahSingerI", "Atiyah–Singer (1968)",
     "M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. (2) 87 "
     "(1968), 484–530. [doi:10.2307/1970715](https://doi.org/10.2307/1970715)."),
    ("AtiyahSingerIV", "Atiyah–Singer IV (1971)",
     "M. F. Atiyah and I. M. Singer, _The index of elliptic operators: IV_, Ann. of Math. (2) 93 "
     "(1971), 119–138. [doi:10.2307/1970756](https://doi.org/10.2307/1970756)."),
    ("AtiyahSingerV", "Atiyah–Singer V (1971)",
     "M. F. Atiyah and I. M. Singer, _The index of elliptic operators: V_, Ann. of Math. (2) 93 "
     "(1971), 139–149. [doi:10.2307/1970757](https://doi.org/10.2307/1970757)."),
    ("Atiyah1966", "Atiyah (1966)",
     "M. F. Atiyah, _K-theory and reality_, Quart. J. Math. Oxford Ser. (2) 17 (1966), 367–386. "
     "[doi:10.1093/qmath/17.1.367](https://doi.org/10.1093/qmath/17.1.367)."),
    ("AtiyahBottShapiro1964", "Atiyah–Bott–Shapiro (1964)",
     "M. F. Atiyah, R. Bott and A. Shapiro, _Clifford modules_, Topology 3 (1964), suppl. 1, "
     "3–38. [doi:10.1016/0040-9383(64)90003-5](https://doi.org/10.1016/0040-9383(64)90003-5)."),
    ("Blackadar1998", "Blackadar (1998)",
     "B. Blackadar, _K-Theory for Operator Algebras_, 2nd ed., Math. Sci. Res. Inst. Publ. 5, "
     "Cambridge University Press, 1998."),
    ("BottTu1982", "Bott–Tu (1982)",
     "R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in "
     "Mathematics 82, Springer, New York, 1982. "
     "[doi:10.1007/978-1-4757-3951-0](https://doi.org/10.1007/978-1-4757-3951-0)."),
    ("Datta2024", "Datta (2024)",
     "S. Datta, _The spectral model of (Real) K-theory_, preprint, 2024. "
     "[arXiv:2410.21606v1](https://arxiv.org/abs/2410.21606v1)."),
    ("HatcherAT", "Hatcher, Algebraic Topology",
     "A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002; online edition. "
     "[Author's page](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html)."),
    ("HatcherVBKT", "Hatcher, Vector Bundles and K-Theory",
     "A. Hatcher, _Vector Bundles and K-Theory_, version 2.2, November 2017. "
     "[Author's page](https://pi.math.cornell.edu/~hatcher/VBKT/VBpage.html)."),
    ("Higson1993", "Higson (1993)",
     "N. Higson, _On the K-theory proof of the index theorem_, in: _Index Theory and Operator "
     "Algebras_ (Boulder, CO, 1991), Contemp. Math. 148, Amer. Math. Soc., Providence, RI, 1993, "
     "67–86. [Volume page](https://bookstore.ams.org/conm-148)."),
    ("HigsonGuentner2004", "Higson–Guentner (2004)",
     "N. Higson and E. Guentner, _Group C\\*-algebras and K-theory_, in: _Noncommutative "
     "Geometry_, Lecture Notes in Math. 1831, Springer, Berlin, 2004, 137–251. "
     "[doi:10.1007/978-3-540-39702-1\\_3](https://doi.org/10.1007/978-3-540-39702-1_3)."),
    ("HigsonRoe2000", "Higson–Roe (2000)",
     "N. Higson and J. Roe, _Analytic K-Homology_, Oxford Mathematical Monographs, Oxford "
     "University Press, 2000."),
    ("Lance1995", "Lance (1995)",
     "E. C. Lance, _Hilbert C\\*-Modules: A Toolkit for Operator Algebraists_, London Math. Soc. "
     "Lecture Note Ser. 210, Cambridge University Press, 1995. "
     "[doi:10.1017/CBO9780511526206](https://doi.org/10.1017/CBO9780511526206)."),
    ("Murphy1990", "Murphy (1990)",
     "G. J. Murphy, _C\\*-Algebras and Operator Theory_, Academic Press, Boston, 1990."),
    ("RaeburnThompson2003", "Raeburn–Thompson (2003)",
     "I. Raeburn and S. J. Thompson, _Countably generated Hilbert modules, the Kasparov "
     "stabilisation theorem, and frames in Hilbert modules_, Proc. Amer. Math. Soc. 131 (2003), "
     "no. 5, 1557–1564. "
     "[doi:10.1090/S0002-9939-02-06787-4](https://doi.org/10.1090/S0002-9939-02-06787-4)."),
    ("Shubin2001", "Shubin (2001)",
     "M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, "
     "Berlin, 2001. [doi:10.1007/978-3-642-56579-3](https://doi.org/10.1007/978-3-642-56579-3)."),
    ("TaylorPDE1", "Taylor, PDE I (2023)",
     "M. E. Taylor, _Partial Differential Equations I: Basic Theory_, 3rd ed., Applied "
     "Mathematical Sciences 115, Springer, Cham, 2023. "
     "[doi:10.1007/978-3-031-33859-5](https://doi.org/10.1007/978-3-031-33859-5)."),
    ("TaylorPDE2", "Taylor, PDE II (2023)",
     "M. E. Taylor, _Partial Differential Equations II: Qualitative Studies of Linear "
     "Equations_, 3rd ed., Applied Mathematical Sciences 116, Springer, Cham, 2023. "
     "[doi:10.1007/978-3-031-33700-0](https://doi.org/10.1007/978-3-031-33700-0)."),
    ("Trout1999", "Trout (1999)",
     "J. Trout, _Asymptotic morphisms and elliptic operators over C\\*-algebras_, preprint, 1999. "
     "[arXiv:math/9906098v2](https://arxiv.org/abs/math/9906098v2)."),
    ("Trout2000", "Trout (2000)",
     "J. Trout, _On graded K-theory, elliptic operators and the functional calculus_, preprint, "
     "1999. [arXiv:math/9906106v2](https://arxiv.org/abs/math/9906106v2)."),
]
BIB_SHORT = {key: short for key, short, _ in BIBLIOGRAPHY}

# --------------------------------------------------------------------------
# Reading the vault
# --------------------------------------------------------------------------


def unquote(s: str) -> str:
    if len(s) >= 2 and s[0] == s[-1] and s[0] in "\"'":
        s = s[1:-1]
    return s.replace("\\\"", "\"")


def parse_frontmatter(text: str) -> tuple[dict, str]:
    """Parse the small YAML subset used by the vault."""
    if not text.startswith("---"):
        return {}, text
    end = text.index("\n---", 3)
    data: dict = {}
    key = None
    for line in text[3:end].splitlines():
        if not line.strip():
            continue
        m = re.match(r"^([A-Za-z_]+):\s*(.*)$", line)
        if m:
            key, val = m.group(1), m.group(2).strip()
            data[key] = [] if val in ("", "[]") else unquote(val)
        elif line.lstrip().startswith("- ") and key is not None:
            if not isinstance(data.get(key), list):
                data[key] = []
            data[key].append(unquote(line.lstrip()[2:].strip()))
    return data, text[end + 4:].lstrip("\n")


def link_target(s: str) -> str:
    m = re.match(r"\[\[([^\]|#]+)", s)
    return (m.group(1) if m else s).strip()


class Note:
    def __init__(self, path: Path):
        self.name = path.stem
        self.folder = path.parent.name
        self.fm, self.body = parse_frontmatter(path.read_text(encoding="utf-8"))
        self.kind = self.fm.get("kind", "")
        self.title = self.fm.get("title", self.name)
        self.label_kind = self.fm.get("label", "")
        self.deps = [link_target(x) for x in self.fm.get("depends_on", [])]
        self.proofs = [link_target(x) for x in self.fm.get("proofs", [])]
        self.proves = link_target(self.fm["proves"]) if self.fm.get("proves") else None
        self.source = link_target(self.fm["source"]) if self.fm.get("source") else None
        self.source_location = self.fm.get("source_location") or None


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
        if (target, kind) not in latest or stamp > latest[(target, kind)][0]:
            latest[(target, kind)] = (stamp, result)
    return latest


# --------------------------------------------------------------------------
# Spelling
# --------------------------------------------------------------------------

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
    def ize(m: re.Match) -> str:
        stem, letter, suffix = m.groups()
        return m.group(0) if stem.lower() in _IZE_KEEP else stem + letter + "s" + suffix

    def word(m: re.Match) -> str:
        w = m.group(0)
        r = _WORDS.get(w.lower())
        if r is None:
            return w
        return r[0].upper() + r[1:] if w[0].isupper() else r

    return re.sub(r"\b[A-Za-z]+\b", word, _IZE.sub(ize, s))


# --------------------------------------------------------------------------
# Verso markup
# --------------------------------------------------------------------------

PH = "\x00"


def escape(s: str) -> str:
    """Escape plain text for Verso inline markup."""
    s = re.sub(r"([\\*_\[\]{}`])", r"\\\1", s)
    return s.replace("$", "\\$")


def code(s: str) -> str:
    """An inline code span (also used for mathematics)."""
    run = max((len(r) for r in re.findall(r"`+", s)), default=0)
    fence = "`" * (run + 1)
    if s.startswith("`") or s.endswith("`"):
        s = " " + s + " "
    return fence + s + fence


def fix_math(m: str) -> str:
    """Adapt Obsidian (MathJax) mathematics to KaTeX."""
    m = re.sub(r"\\tag(?=[0-9A-Za-z(])([0-9A-Za-z.()]+)", r"\\tag{\1}", m)
    return m.strip()


def lean_string(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


class Converter:
    """Markdown to Verso conversion in the context of the whole vault."""

    def __init__(self, notes: dict[str, Note], guides: dict[str, Note], placement: dict[str, str]):
        self.notes = notes
        self.guides = guides
        self.placement = placement  # note -> chapter module

    # ---- links ------------------------------------------------------------

    def target_label(self, target: str) -> str | None:
        """Blueprint label of a vault note (proofs link to their statement)."""
        n = self.notes.get(target)
        if n is None:
            return None
        if n.kind == "proof":
            return n.proves if n.proves in self.notes else None
        return n.name

    def wikilink(self, inner: str, british_text: bool) -> str:
        target, _, alias = inner.partition("|")
        target = target.partition("#")[0].strip()
        if target.startswith("sources/") or target in SOURCE_KEYS:
            key = SOURCE_KEYS.get(target)
            text = alias or (BIB_SHORT[key] if key else target)
            return self.bibref(self.inline(text, british_text))
        if target in self.guides:
            title = alias or self.guides[target].title
            return "{ref " + lean_string(guide_tag(target)) + "}[" + self.inline(title, british_text) + "]"
        label = self.target_label(target)
        if label is None:
            print(f"warning: unresolved link [[{inner}]]", file=sys.stderr)
            return self.inline(alias or target.replace("_", " "), british_text)
        if alias:
            text = alias
        elif self.notes[target].kind == "proof":
            text = "proof of " + self.notes[label].title
        else:
            text = self.notes[target].title
        return "{bpref " + lean_string(label) + "}[" + self.inline(text, british_text) + "]"

    def bibref(self, text: str) -> str:
        return "{ref \"bibliography\"}[" + text + "]"

    # ---- inline -------------------------------------------------------------

    def inline(self, s: str, british_text: bool = True) -> str:
        store: list[str] = []

        def keep(v: str) -> str:
            store.append(v)
            return f"{PH}{len(store) - 1}{PH}"

        s = s.replace("<br>", " ")
        s = re.sub(r"!?\[\[([^\]]+)\]\]", lambda m: keep(self.wikilink(m.group(1), british_text)), s)
        s = re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)",
                   lambda m: keep("[" + self.inline(m.group(1), british_text) + "](" + m.group(2) + ")"), s)
        s = re.sub(r"`([^`]+)`", lambda m: keep(code(m.group(1))), s)
        s = re.sub(r"\$\$(.+?)\$\$", lambda m: keep("$$" + code(fix_math(m.group(1)))), s, flags=re.S)
        s = re.sub(r"(?<![\\$])\$(?!\$)((?:\\\$|[^$])+?)\$(?!\$)",
                   lambda m: keep("$" + code(fix_math(m.group(1)))), s)
        # markdown backslash escapes
        s = re.sub(r"\\([*_\[\]|`$#>()!.+\-~])", lambda m: keep(escape(m.group(1))), s)
        # emphasis
        s = re.sub(r"\*\*(?!\s)(.+?)(?<!\s)\*\*", lambda m: "\x02" + m.group(1) + "\x03", s)
        s = re.sub(r"(?<![*\w])\*(?![\s*])(.+?)(?<![\s*])\*(?![*\w])", lambda m: "\x04" + m.group(1) + "\x05", s)
        s = re.sub(r"(?<![\w\\])_(?![\s_])(.+?)(?<![\s_])_(?!\w)", lambda m: "\x04" + m.group(1) + "\x05", s)
        if british_text:
            s = british(s)
        s = escape(s)
        s = s.replace("\x02", "*").replace("\x03", "*").replace("\x04", "_").replace("\x05", "_")
        for _ in range(6):
            s = re.sub(PH + r"(\d+)" + PH, lambda m: store[int(m.group(1))], s)
        return s

    # ---- blocks -------------------------------------------------------------

    def blocks(self, text: str, british_text: bool = True, on_embed=None, heading_shift: int = 1) -> list[str]:
        """Convert Markdown blocks; returns Verso blocks (each a string, possibly multi-line).

        ``on_embed(target)`` is called for a line consisting of an embed only and returns the
        Verso blocks to put in its place."""
        lines = text.split("\n")
        out: list[str] = []
        para: list[str] = []
        i = 0

        def flush():
            if para:
                out.append(paragraph(self.inline(" ".join(x.strip() for x in para), british_text)))
                para.clear()

        while i < len(lines):
            line = lines[i]
            stripped = line.strip()
            if para and display_open(para):
                # display mathematics is an inline element in Verso: keep it in its paragraph
                para.append(line)
                i += 1
                continue
            if not stripped:
                flush()
                i += 1
                continue
            m = re.fullmatch(r"!\[\[([^\]|#]+)(?:[|#][^\]]*)?\]\]", stripped)
            if m and on_embed is not None:
                flush()
                out.extend(on_embed(m.group(1).strip()))
                i += 1
                continue
            m = re.match(r"^(#{1,6})\s+(.*)$", line)
            if m:
                flush()
                level = max(1, len(m.group(1)) - heading_shift)
                out.append("#" * level + " " + self.inline(m.group(2), british_text))
                i += 1
                continue
            if stripped.startswith(">"):
                flush()
                quote = []
                while i < len(lines) and lines[i].strip().startswith(">"):
                    quote.append(re.sub(r"^\s*> ?", "", lines[i]))
                    i += 1
                out.append(self.blockquote(quote, british_text))
                continue
            if stripped.startswith("|"):
                flush()
                rows = []
                while i < len(lines) and lines[i].strip().startswith("|"):
                    rows.append(lines[i].strip())
                    i += 1
                out.append(self.table(rows, british_text))
                continue
            if LIST_RE.match(line):
                flush()
                i = self.list_block(lines, i, out, british_text)
                continue
            para.append(line)
            i += 1
        flush()
        return out

    def blockquote(self, lines: list[str], british_text: bool) -> str:
        callout = re.match(r"^\[!(\w+)\][+-]?\s*(.*)$", lines[0]) if lines else None
        if callout:
            title = callout.group(2) or callout.group(1).capitalize()
            inner = self.blocks("\n".join(lines[1:]), british_text)
            inner.insert(0, paragraph("*" + self.inline(title, british_text) + "*"))
        else:
            # plain block quotes are quotations from the literature: keep the spelling
            inner = self.blocks("\n".join(lines), False)
        return "\n".join(("> " + l) if l else ">" for l in "\n\n".join(inner).split("\n"))

    def table(self, rows: list[str], british_text: bool) -> str:
        cells = [split_row(r) for r in rows if not re.fullmatch(r"\|[\s:|-]+\|?", r)]
        width = max(len(c) for c in cells)
        out = [":::table +header"]
        for row in cells:
            row = row + [""] * (width - len(row))
            for j, cell in enumerate(row):
                text = self.inline(cell, british_text) if cell else "—"
                out.append(("* * " if j == 0 else "  * ") + text)
        out.append(":::")
        return "\n".join(out)

    def list_block(self, lines: list[str], i: int, out: list[str], british_text: bool) -> int:
        base = len(LIST_RE.match(lines[i]).group(1))
        items: list[tuple[str, list[str]]] = []
        ordered = bool(re.match(r"\d", LIST_RE.match(lines[i]).group(2)))
        while i < len(lines):
            m = LIST_RE.match(lines[i])
            if m and len(m.group(1)) == base:
                items.append((m.group(2), [m.group(3)]))
                i += 1
                continue
            if not lines[i].strip():
                # a blank line ends the list unless the next line continues an item
                j = i + 1
                if j < len(lines) and (lines[j].startswith(" " * (base + 2)) or
                                       (LIST_RE.match(lines[j]) and len(LIST_RE.match(lines[j]).group(1)) == base)):
                    items[-1][1].append("")
                    i += 1
                    continue
                break
            if lines[i].startswith(" " * (base + 1)):
                items[-1][1].append(lines[i][base + 2:] if lines[i].startswith(" " * (base + 2)) else lines[i].lstrip())
                i += 1
                continue
            if LIST_RE.match(lines[i]) and len(LIST_RE.match(lines[i]).group(1)) < base:
                break
            # lazy continuation of the paragraph of the last item
            items[-1][1].append(lines[i].strip())
            i += 1
        rendered = []
        for k, (_marker, body) in enumerate(items):
            marker = f"{k + 1}. " if ordered else "* "
            blocks = self.blocks("\n".join(body), british_text)
            text = "\n\n".join(blocks)
            pad = " " * len(marker)
            first, *rest = text.split("\n")
            rendered.append(marker + first + "".join("\n" + (pad + l if l else "") for l in rest))
        out.append("\n".join(rendered))
        return i


LIST_RE = re.compile(r"^( *)([-*+]|\d+[.)]) +(.*)$")


def display_open(lines: list[str]) -> bool:
    """Whether the lines contain an unclosed display-mathematics delimiter."""
    return len(re.findall(r"(?<!\\)\$\$", "\n".join(lines))) % 2 == 1


def split_row(row: str) -> list[str]:
    row = row.strip()
    if row.startswith("|"):
        row = row[1:]
    if row.endswith("|") and not row.endswith("\\|"):
        row = row[:-1]
    cells, cur, depth, math = [], "", 0, False
    k = 0
    while k < len(row):
        c = row[k]
        if c == "\\" and k + 1 < len(row):
            cur += row[k:k + 2]
            k += 2
            continue
        if c == "$":
            math = not math
        elif c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
        if c == "|" and depth == 0 and not math:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += c
        k += 1
    cells.append(cur.strip())
    return cells


def paragraph(s: str) -> str:
    """A paragraph whose first character cannot open another block."""
    if re.match(r"^([-+:>#%|]|\d+[.)]\s)", s):
        s = "\\" + s
    return s


def guide_tag(name: str) -> str:
    return name.replace("_", "-")


def group_label(guide: str, heading: str) -> str:
    return guide + "__" + slug(heading).replace("-", "_")


def slug(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")


# --------------------------------------------------------------------------
# Blueprint nodes
# --------------------------------------------------------------------------

DIRECTIVE = {
    "theorem": "theorem", "proposition": "proposition", "lemma": "lemma_",
    "corollary": "corollary", "claim": "lemma_", "remark": "lemma_",
}

REVIEW_TEXT = {
    "minor gap": "minor gap", "severe gap": "severe gap", "false": "false",
    "ambiguous": "ambiguous", "ill-formed": "ill-formed",
}


class Builder:
    def __init__(self, vault: Path):
        self.vault = vault
        self.notes: dict[str, Note] = {}
        for folder in ("definitions", "statements", "proofs"):
            for p in sorted((vault / folder).glob("*.md")):
                n = Note(p)
                self.notes[n.name] = n
        self.guides = {p.stem: Note(p) for p in sorted((vault / "content").glob("*.md"))}
        self.reviews = load_reviews(vault)
        self.status = json.loads(STATUS_FILE.read_text(encoding="utf-8"))
        self.items = [n for n in self.notes.values() if n.kind != "proof"]
        self.proofs_of: dict[str, list[str]] = {}
        for n in self.notes.values():
            if n.kind == "proof":
                if n.proves not in self.notes:
                    raise SystemExit(f"error: proof {n.name} proves unknown note {n.proves}")
                if n.name not in self.notes[n.proves].proofs:
                    raise SystemExit(f"error: {n.proves} does not list its proof {n.name}")
                self.proofs_of.setdefault(n.proves, []).append(n.name)
        for n in self.items:
            for p in n.proofs:
                if p not in self.notes or self.notes[p].proves != n.name:
                    raise SystemExit(f"error: proof {p} of {n.name} is missing or proves another note")
        unknown = set(self.status) - {n.name for n in self.items}
        if unknown:
            raise SystemExit(f"error: Lean status for unknown notes: {sorted(unknown)}")

    # ---- placement ------------------------------------------------------------

    def place(self) -> None:
        """Assign every item to a (chapter, section index) and record embed positions."""
        self.placement: dict[str, tuple[str, int]] = {}
        self.sections: dict[str, list[tuple[str, str]]] = {}  # chapter -> [(heading, text)]
        for guide, chapter, places in GUIDES:
            secs = split_sections(self.guides[guide].body)
            self.sections[chapter] = secs
            if not places:
                continue
            for k, (_h, text) in enumerate(secs):
                for target in re.findall(r"!?\[\[([^\]|#]+)", text):
                    label = self.label_of(target.strip())
                    if label and label not in self.placement:
                        self.placement[label] = (chapter, k)
        # notes not mentioned in any guide: chapter of their first dependent
        order = [n.name for n in self.items]
        changed = True
        while changed:
            changed = False
            for name in order:
                if name in self.placement:
                    continue
                users = [u for u in order if u in self.placement and
                         (name in self.notes[u].deps or
                          any(name in self.notes[p].deps for p in self.notes[u].proofs))]
                if users:
                    chapter = self.placement[users[0]][0]
                    self.placement[name] = (chapter, -1)
                    changed = True
            if not changed:
                # notes that nothing uses (quoted inputs kept for the record): chapter of
                # their first placed dependency
                for name in order:
                    deps = [d for d in self.notes[name].deps if d in self.placement]
                    if name not in self.placement and deps:
                        self.placement[name] = (self.placement[deps[0]][0], -1)
                        changed = True
        missing = [n for n in order if n not in self.placement]
        if missing:
            raise SystemExit(f"error: notes not placed: {missing}")

    def label_of(self, target: str) -> str | None:
        n = self.notes.get(target)
        if n is None:
            return None
        return n.proves if n.kind == "proof" else n.name

    # ---- nodes ---------------------------------------------------------------

    def uses(self, names: list[str], own: str) -> list[str]:
        out = []
        for d in names:
            label = self.label_of(d)
            if label is None:
                print(f"warning: {own}: unknown dependency {d}", file=sys.stderr)
                continue
            if label != own and label not in out:
                out.append(label)
        return out

    def source_line(self, note: Note, conv: Converter) -> str | None:
        if not note.source:
            return None
        key = SOURCE_KEYS.get(note.source)
        if key is None:
            raise SystemExit(f"error: {note.name}: unknown source {note.source}")
        text = "_Source:_ " + conv.bibref(escape(BIB_SHORT[key]))
        if note.source_location:
            text += ", " + conv.inline(note.source_location, False)
        return paragraph(text + ".")

    def lean_lines(self, note: Note, conv: Converter) -> tuple[list[str], list[str], list[str]]:
        """(Lean declarations to attach, Verso blocks to show, tags)."""
        st = self.status.get(note.name)
        if st is None:
            return [], [], []
        decls = st.get("plain", []) + st.get("real", [])
        kind = st["status"]
        if kind == "complete":
            text = "_Formalised in IndexTheory._"
            attach, tags = decls, []
        else:
            names = ", ".join(code(d) for d in decls)
            text = ("_Partially formalised in IndexTheory:_ " if kind == "partial"
                    else "_Related declarations in IndexTheory:_ ") + names + "."
            attach, tags = [], ["lean-" + kind]
        if st.get("comment"):
            text += " " + conv.inline(st["comment"])
        return attach, [paragraph(text)], tags

    def node(self, note: Note, conv: Converter, group: str | None) -> list[str]:
        name = note.name
        directive = "definition" if note.kind == "definition" else DIRECTIVE.get(note.label_kind or "proposition", "proposition")
        attach, lean_blocks, tags = self.lean_lines(note, conv)
        if note.kind == "external_proposition":
            tags.append("external")
        clarity = self.reviews.get((name, "clarity_review"))
        if clarity is None:
            tags.append("clarity-unreviewed")
        elif clarity[1] != "clear":
            tags.append("clarity-" + slug(clarity[1]))
        opts = []
        uses = self.uses(note.deps, name)
        if uses:
            opts.append("(uses := " + lean_string(", ".join(uses)) + ")")
        if attach:
            opts.append("(lean := " + lean_string(", ".join(attach)) + ")")
        if group:
            opts.append("(parent := " + lean_string(group) + ")")
        proofs = [self.notes[p] for p in note.proofs]
        proof_tags = []
        for p in proofs:
            rev = self.reviews.get((p.name, "proof_review"))
            if rev is None:
                proof_tags.append("proof-unreviewed")
            elif rev[1] != "correct":
                proof_tags.append("proof-" + slug(rev[1]))
        tags += [t for t in dict.fromkeys(proof_tags)]
        if tags:
            opts.append("(tags := " + lean_string(", ".join(dict.fromkeys(tags))) + ")")
        body = [paragraph("*" + conv.inline(note.title) + ".*")]
        if note.label_kind == "remark":
            body[0] = paragraph("*Remark: " + conv.inline(note.title) + ".*")
        quoted = note.kind == "external_proposition"
        body += conv.blocks(note.body.strip(), british_text=not quoted)
        src = self.source_line(note, conv)
        if src:
            body.append(src)
        if clarity is not None and clarity[1] != "clear":
            body.append(paragraph(f"_Latest recorded clarity review ({clarity[0][:10]}):_ "
                                  + escape(REVIEW_TEXT.get(clarity[1], clarity[1])) + "."))
        body += lean_blocks
        out = [f":::{directive} {lean_string(name)}" + "".join(" " + o for o in opts)]
        out.append("\n\n".join(body))
        out.append(":::")
        blocks = ["\n".join(out)]
        if proofs:
            puses = []
            for p in proofs:
                for u in self.uses(p.deps, name):
                    if u not in puses:
                        puses.append(u)
            popts = " (uses := " + lean_string(", ".join(puses)) + ")" if puses else ""
            pbody: list[str] = []
            for k, p in enumerate(proofs):
                if len(proofs) > 1:
                    pbody.append(paragraph(f"*{['First', 'Second', 'Third', 'Fourth'][k]} proof ("
                                           + conv.inline(p.title) + ").*"))
                pbody += conv.blocks(p.body.strip())
                src = self.source_line(p, conv)
                if src:
                    pbody.append(src)
                rev = self.reviews.get((p.name, "proof_review"))
                if rev is not None and rev[1] != "correct":
                    pbody.append(paragraph(f"_Latest recorded proof review ({rev[0][:10]}):_ "
                                           + escape(REVIEW_TEXT.get(rev[1], rev[1])) + "."))
                elif rev is None:
                    pbody.append(paragraph("_This proof has no recorded review._"))
            blocks.append("\n".join([f":::proof {lean_string(name)}{popts}", "\n\n".join(pbody), ":::"]))
        return blocks

    # ---- chapters ------------------------------------------------------------

    def write(self) -> None:
        self.place()
        conv = Converter(self.notes, self.guides, {k: v[0] for k, v in self.placement.items()})
        CHAPTER_DIR.mkdir(parents=True, exist_ok=True)
        for old in CHAPTER_DIR.glob("*.lean"):
            old.unlink()
        emitted: set[str] = set()
        for guide, chapter, _places in GUIDES:
            g = self.guides[guide]
            secs = self.sections[chapter]
            parts: list[str] = []
            for k, (heading, text) in enumerate(secs):
                group = group_label(guide, heading or "main")
                here = [n for n, (c, s) in self.placement.items() if c == chapter and s == k]
                if heading:
                    parts.append("# " + conv.inline(heading))
                if here:
                    parts.append(f":::group {lean_string(group)}\n"
                                 + conv.inline(heading or g.title) + "\n:::")

                def on_embed(target: str, k=k, group=group) -> list[str]:
                    label = self.label_of(target)
                    if label is None:
                        return [conv.inline(f"[[{target}]]")]
                    if self.placement.get(label) == (chapter, k) and label not in emitted:
                        emitted.add(label)
                        return self.node(self.notes[label], conv, group)
                    return ["{blueprint_node " + lean_string(label) + "}"]

                # "(proof: [[x_proof]])" after an embed is redundant where the node itself (with
                # its proof) is shown
                def drop_proof_line(m: re.Match, k=k) -> str:
                    label = self.label_of(m.group(1))
                    return "" if label and self.placement.get(label) == (chapter, k) else m.group(0)

                text = re.sub(r"(?m)^\(proof: \[\[([^\]|#]+)\]\]\)\s*$", drop_proof_line, text)
                parts += conv.blocks(text, on_embed=on_embed)
                rest = [n for n in self.mention_order(text) if n in here and n not in emitted]
                for n in rest:
                    emitted.add(n)
                    parts += self.node(self.notes[n], conv, group)
            further = [n.name for n in self.items
                       if self.placement[n.name] == (chapter, -1) and n.name not in emitted]
            if further:
                group = group_label(guide, "further results")
                parts.append("# Further results")
                parts.append(paragraph("Results that the guide of this chapter does not mention, placed "
                                       "here because results of this chapter depend on them."))
                parts.append(f":::group {lean_string(group)}\nFurther results\n:::")
                for n in self.sort_by_deps(further):
                    emitted.add(n)
                    parts += self.node(self.notes[n], conv, group)
            self.write_chapter(chapter, g.title, guide_tag(guide), parts)
        missing = [n.name for n in self.items if n.name not in emitted]
        if missing:
            raise SystemExit(f"error: notes not emitted: {missing}")
        self.write_bibliography()
        self.write_root(conv)
        print(f"{len(emitted)} Blueprint nodes in {len(GUIDES)} chapters", file=sys.stderr)

    def mention_order(self, text: str) -> list[str]:
        out = []
        for target in re.findall(r"!?\[\[([^\]|#]+)", text):
            label = self.label_of(target.strip())
            if label and label not in out:
                out.append(label)
        return out

    def sort_by_deps(self, names: list[str]) -> list[str]:
        """Order notes so that dependencies come first where possible (stable)."""
        result: list[str] = []
        pending = list(names)
        while pending:
            for n in pending:
                if not any(d in pending and d != n for d in self.notes[n].deps):
                    result.append(n)
                    pending.remove(n)
                    break
            else:
                result.append(pending.pop(0))
        return result

    def write_chapter(self, module: str, title: str, tag: str, parts: list[str]) -> None:
        header = HEADER.format(source="the vault guide " + tag)
        text = (header + "import VersoManual\nimport VersoBlueprint\nimport IndexTheory\n\n"
                "open Verso.Genre\nopen Verso.Genre.Manual\nopen Informal\n\n"
                "set_option verso.blueprint.externalCode.strictResolve true\n\n"
                f"#doc (Manual) {lean_string(title)} =>\n%%%\ntag := {lean_string(tag)}\n%%%\n\n"
                + "\n\n".join(parts) + "\n")
        (CHAPTER_DIR / f"{module}.lean").write_text(text, encoding="utf-8")

    def write_bibliography(self) -> None:
        intro = paragraph("The sources of the vault. Only bibliographic data and links to the "
                          "publications are given; no publication files are redistributed.")
        entries = "\n".join("* *" + escape(short) + ".* " + entry for _key, short, entry in BIBLIOGRAPHY)
        header = HEADER.format(source="the source list of the generator")
        text = (header + "import VersoManual\nimport VersoBlueprint\n\n"
                "open Verso.Genre\nopen Verso.Genre.Manual\n\n"
                '#doc (Manual) "Bibliography" =>\n%%%\ntag := "bibliography"\n%%%\n\n'
                + intro + "\n\n" + entries + "\n")
        (CHAPTER_DIR / "Bibliography.lean").write_text(text, encoding="utf-8")

    def write_root(self, conv: Converter) -> None:
        toc = self.guides["table_of_content"]
        intro = conv.blocks(toc.body.split("\n1.")[0].strip())
        imports = "".join(f"import Blueprint.Chapters.{c}\n" for _g, c, _p in GUIDES)
        includes = "".join(f"{{include 0 Blueprint.Chapters.{c}}}\n\n" for _g, c, _p in GUIDES)
        text = (HEADER.format(source="the vault's table of contents")
                + "import VersoManual\nimport VersoBlueprint\nimport VersoBlueprint.Commands.Graph\n"
                "import VersoBlueprint.Commands.Summary\n" + imports
                + "import Blueprint.Chapters.Bibliography\n\n"
                "open Verso.Genre\nopen Verso.Genre.Manual\nopen Informal\n\n"
                '#doc (Manual) "The Atiyah–Singer Index Theorem: Blueprint" =>\n\n'
                + "\n\n".join(intro) + "\n\n" + ROOT_TEXT + "\n\n" + includes
                + "{include 0 Blueprint.Chapters.Bibliography}\n\n{blueprint_graph}\n\n{blueprint_summary}\n")
        (REPO / "Blueprint" / "Document.lean").write_text(text, encoding="utf-8")
        modules = sorted(["Blueprint.Document", "Blueprint.Chapters.Bibliography"]
                         + [f"Blueprint.Chapters.{c}" for _g, c, _p in GUIDES])
        (REPO / "Blueprint.lean").write_text("".join(f"import {m}\n" for m in modules), encoding="utf-8")


HEADER = """/-
Generated by scripts/vault_to_verso/convert.py from {source} of Rudolf Zeidler's
Higson index theory vault. Do not edit by hand; edit the vault or the generator and regenerate.
-/
"""

ROOT_TEXT = """This Blueprint is generated from Rudolf Zeidler's Higson index theory vault (Obsidian notes) by \
`scripts/vault_to_verso/convert.py`. Each chapter follows one topic guide of the vault. Every \
definition and statement of the vault is a Blueprint node labelled by its vault name; its declared \
dependencies are the edges of the dependency graph, and its proofs are shown with the proof \
dependencies. Results formalised completely in the Lean library `IndexTheory` are linked to \
their declarations, so their status is computed from the Lean code; partially formalised results \
list the relevant declarations in their text and carry the tag `lean-partial`. Notes whose latest \
recorded proof or clarity review is not positive carry a corresponding tag. The dependency graph \
and the progress summary are at the end."""


def split_sections(body: str) -> list[tuple[str, str]]:
    """Split a guide into (heading, text) sections at level-2 headings."""
    secs: list[tuple[str, str]] = [("", "")]
    for line in body.split("\n"):
        m = re.match(r"^##\s+(.*)$", line)
        if m:
            secs.append((m.group(1).strip(), ""))
        else:
            h, t = secs[-1]
            secs[-1] = (h, t + line + "\n")
    if not secs[0][1].strip() and len(secs) > 1:
        secs.pop(0)
    return secs


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    Builder(Path(sys.argv[1])).write()


if __name__ == "__main__":
    main()
