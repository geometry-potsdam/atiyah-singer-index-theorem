# Instructions for AI coding agents

This repository formalises the Atiyah–Singer index theorem in Lean 4 with Mathlib, organised
around a Verso Blueprint. You are assisting mathematicians, many of whom are new to Lean. Be
precise, explain what you did, and never overstate what has been proved.

## Repository layout

- `AtiyahSingerIndexTheorem/` – Lean sources. `AtiyahSingerIndexTheorem/Mathlib/` holds
  results that are missing from Mathlib and could be upstreamed.
- `AtiyahSingerIndexTheorem.lean` – imports every Lean file of the library. Regenerate it with
  `lake exe mk_all` after adding or removing files (CI checks this with `lake exe mk_all --check`).
- `IndexTheory/` – Rudolf Zeidler's Lean library (see `IndexTheory/README.md`).
- `Blueprint/` – the Verso Blueprint (Lean files in Verso markup): `Blueprint/Document.lean` is the
  top-level document, `Blueprint/Chapters/` the chapters. They are generated from Rudolf Zeidler's
  vault by `scripts/vault_to_verso/convert.py`; do not edit them by hand. `BlueprintMain.lean`
  renders the website.
- `home_page/` – the Jekyll project home page.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` – pinned Lean and Mathlib versions.
  Do not change them unless explicitly asked; do not run `lake update` on your own initiative.

## Lean development and verification

- Lean 4 with Mathlib; `autoImplicit` is disabled, so declare all variables explicitly.
- Check a single file with `lake env lean AtiyahSingerIndexTheorem/Foo.lean`, and the whole
  project with `lake build`. A task is only finished when `lake build` succeeds without errors.
- Read compiler output carefully. Warnings about `sorry` mean the proof is incomplete.
- Search Mathlib before defining something new (`grep -rn` in `.lake/packages/mathlib/Mathlib`,
  or `exact?`, `apply?` and `#check` in a scratch file). Prefer existing
  Mathlib definitions and naming conventions over parallel ones.
- Follow Mathlib style: lines of at most 100 characters, two-space indentation, `theorem` for
  propositions, docstrings (`/-- ... -/`) for every public definition and main theorem, and
  Mathlib naming conventions (`snake_case` for theorems, `UpperCamelCase` for types/structures).
- Never mark something as proved by weakening its statement. If a statement turns out to be
  false or ill-typed as formalised, stop and explain the problem instead of changing its meaning.

## Mathematical correctness

- The Lean statement must faithfully express the mathematical statement in the Blueprint,
  including all hypotheses (e.g. compactness, smoothness, ellipticity, finite-dimensionality).
  Point out any discrepancy between the informal and the formal statement.
- Do not invent references, theorem numbers or results. If you rely on the literature, name the
  source only if you are certain of it, and say so when you are not.
- When unsure whether a mathematical claim is true, say so and ask.

## Blueprint structure and dependencies

- Each definition, lemma or theorem is a Verso Blueprint block (`:::definition "label"`,
  `:::theorem "label"`, …) labelled by its vault note name; its proof is `:::proof "label"`.
- Dependencies are `(uses := "label1, label2")` on the statement and, separately, on the proof.
  They are exactly the `depends_on` lists of the vault; other references are links only
  (`{bpref "label"}[text]`). Keep the dependency graph honest.
- A block is linked to Lean declarations with `(lean := "Full.Declaration.Name, …")`. The
  generator adds this only for items recorded as `complete` in
  `scripts/vault_to_verso/data/zeidler_lean_status.json`.
- After changing the generator, the vault data or the status file, regenerate the chapters and run
  `lake exe vbp build`. It must succeed; it fails if a linked declaration does not exist.

## Representing formalisation status accurately

- Verso Blueprint computes the status of a linked item from its Lean declarations: it is
  complete only if they are free of `sorry` (also transitively). Link an item with `lean :=` only
  if the declarations formalise all of it; record partial formalisations as `partial` (tag
  `lean-partial`), so that they are not shown as complete.
- In summaries, distinguish clearly between "stated", "proved modulo `sorry`" and "fully proved".

## Responsible use of `sorry` and axioms

- `sorry` is acceptable as a clearly visible placeholder for work in progress, never as a hidden
  way to make something compile. Report every `sorry` you introduce or leave behind.
- Never add `axiom` declarations, `@[implemented_by]` tricks, `native_decide`, or `unsafe` code
  to close goals without explicit approval from a maintainer.
- For finished results, verify the axioms with `#print axioms TheoremName`; only `propext`,
  `Classical.choice` and `Quot.sound` are acceptable.

## Preservation of existing content

- Do not delete, rename or restate existing definitions, theorems, proofs or Blueprint text
  unless the task requires it; explain every such change.
- Keep changes minimal and focused on the task. Do not reformat unrelated code.
- Never discard uncommitted changes (`git checkout -- …`, `git restore`, `git reset --hard`,
  `git clean`, `git stash`) unless explicitly asked.

## Git workflow and branch discipline

- Work on a feature branch, never directly on `main`. If you are on `main`, ask before creating
  a branch.
- **Never commit, push, merge, rebase or create pull requests without explicit approval** from the
  user for that specific action. Suggest a commit message instead and let the user decide.
- Before proposing a commit, run `lake build` (and `lake exe vbp build` if the Blueprint changed)
  and show `git status` and a summary of the diff.
- Never rewrite published history or force-push.

## Working environment

Inside the development container, everything is preinstalled: `lake`, `lean`, LaTeX, Graphviz
and Jekyll; Verso Blueprint is a Lake dependency (`lake exe vbp build`). The Mathlib cache is already downloaded; if Mathlib is rebuilt from
source after a dependency change, run `lake exe cache get` instead. The container has no access
to the contributor's GitHub credentials, so pushing happens outside the container.
