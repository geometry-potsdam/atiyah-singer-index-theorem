# Generating the Verso Blueprint from the Higson index theory vault

The Blueprint of this repository (`Blueprint/Document.lean` and `Blueprint/Chapters/*.lean`) is
generated from Rudolf Zeidler's *Higson index theory vault* (Obsidian notes; kept in the internal
workspace repository of the Potsdam geometry group, `Higson-Index-Theory-Vault/`) by the scripts in
this directory. The vault itself is not part of this repository.

| File | Purpose |
| --- | --- |
| `convert.py` | generates the Blueprint chapters, the bibliography, `Blueprint/Document.lean` and `Blueprint.lean` |
| `data/zeidler_lean_status.json` | vault note → formalisation status in IndexTheory (reviewed; drives the Lean links) |
| `DumpDecls.lean` | dumps the declarations and docstrings of the Lean library `IndexTheory` |
| `extract_lean_map.py` | turns that dump into `data/zeidler_lean_map.json`, the vault notes cited by IndexTheory docstrings (candidates for the status file) |

## Regenerating

```bash
python3 scripts/vault_to_verso/convert.py PATH/TO/Higson-Index-Theory-Vault
lake exe vbp build
```

The script reads the vault and never writes into it. It stops with an error if a proof does not
match its statement, if a note cannot be placed, or if the status file names an unknown note.
Regenerate whenever the vault or the status file changes. Do not edit the generated files by hand
while the vault is the primary source.

## What the generator does

- **Chapters.** Each topic guide of the vault (in the order of its table of contents) becomes a
  chapter, each level-2 heading of a guide a section; the guide text becomes the chapter text. The
  table of contents becomes the introduction of `Blueprint/Document.lean`; the dependency graph and
  the progress summary are at the end, after the bibliography.
- **Placement.** Every definition and statement note is placed exactly once: in the section of the
  first guide that mentions it (the introduction and the source guide only link). An embedded note
  (`![[note]]`) is placed at the embed; other notes follow the text of their section. Notes that no
  guide mentions are placed under *Further results* in the chapter of the first note that depends
  on them (or, if nothing depends on them, of their first dependency). An embed of a note placed
  elsewhere is shown as a graft (`{blueprint_node …}`).
- **Nodes.** A definition becomes `:::definition`, a statement `:::theorem`, `:::proposition`,
  `:::lemma_` or `:::corollary` according to its presentation label (claims and remarks become
  lemmas). The Blueprint label is the vault note name. The note's `depends_on` becomes the
  statement's `uses`; the proofs of a statement are combined in its `:::proof` block, with the union
  of their `depends_on` lists as proof `uses`. Inline links become link-only references (`bpref`),
  so that the dependency graph contains exactly the declared dependencies. Each node is assigned to
  the group of its section.
- **Sources.** `source` and `source_location` become a source line linking to the bibliography
  chapter (bibliographic data and links only; no source files are copied).
- **Reviews.** The latest recorded review of each note is read from `reviews/`. A proof whose
  latest proof review is not `correct`, or a note whose latest clarity review is not `clear`, is
  marked in the text and tagged (`proof-minor-gap`, `clarity-ambiguous`, …; `proof-unreviewed` and
  `clarity-unreviewed` when no review is recorded). Quoted external inputs are tagged `external`.
- **Formalisation.** For every note in `data/zeidler_lean_status.json`:
  - `complete`: the declarations formalise every assertion of the note (including its Real
    version, if it asserts one). The node is linked to them with `(lean := "…")`, so Verso
    Blueprint computes its status from the Lean code and the build fails if a declaration is
    missing.
  - `partial`: a genuine part is formalised. The declarations are listed in the text with the
    comment on what is missing; the node is tagged `lean-partial` and not linked, so that it is
    not shown as complete.
  - `related`: the declarations are related but do not formalise the note; listed in the text,
    tagged `lean-related`.
- **Text.** Markdown is converted to Verso markup (emphasis, lists, tables, block quotes,
  callouts, inline and display mathematics, links). The running text is converted to British
  spelling; quotations from the literature (plain block quotes and quoted external inputs), all
  mathematics, labels and names are left unchanged.

## The formalisation status

`data/zeidler_lean_status.json` is the source of truth for the Lean links. It is maintained by hand
(it was produced by comparing, for each of the 165 notes cited by IndexTheory, the Lean statements
with the note). Each entry has the form

```json
"note_name": {"status": "complete | partial | related", "plain": ["IndexTheory.…"],
              "real": ["IndexTheory.Real.…"], "real_asserted": true, "comment": "…"}
```

To update the candidate list after IndexTheory changes:

```bash
lake env lean scripts/vault_to_verso/DumpDecls.lean        # writes decls.jsonl and moddocs.jsonl
python3 scripts/vault_to_verso/extract_lean_map.py PATH/TO/Higson-Index-Theory-Vault decls.jsonl moddocs.jsonl
```
