# Instructions for AI coding agents

This repository formalises the Atiyah–Singer index theorem in Lean 4 with Mathlib, organised
around a Lean Blueprint. You are assisting mathematicians, many of whom are new to Lean. Be
precise, explain what you did, and never overstate what has been proved.

## Repository layout

- `AtiyahSingerIndexTheorem/` – Lean sources. `AtiyahSingerIndexTheorem/Mathlib/` holds
  results that are missing from Mathlib and could be upstreamed.
- `AtiyahSingerIndexTheorem.lean` – imports every Lean file of the library. Regenerate it with
  `lake exe mk_all` after adding or removing files (CI checks this with `lake exe mk_all --check`).
- `blueprint/src/content.tex` – the mathematical content of the Blueprint (shared by the web
  and PDF versions). `blueprint/src/macros/` holds LaTeX macros.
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

- Each definition, lemma or theorem in `blueprint/src/content.tex` has a `\label{...}`.
- Link a node to its Lean declaration(s) with `\lean{Full.Declaration.Name}`.
- Record mathematical dependencies with `\uses{label1, label2}`, both on the statement and,
  separately, inside the `proof` environment. Keep the dependency graph honest: list exactly the
  results that the statement or proof genuinely depends on.
- After editing the Blueprint, run `leanblueprint all` (builds PDF and web version and runs
  `checkdecls`). It must succeed; `checkdecls` fails if a `\lean{...}` name does not exist.

## Representing formalisation status accurately

- `\leanok` on a statement means the Lean statement exists and compiles; `\leanok` inside a proof
  means the proof is complete **without `sorry`** (also transitively in what it uses).
- `\mathlibok` means the result is already in Mathlib. `\notready` means the informal statement
  is not yet ready for formalisation.
- Only add these markers when they are true. Remove `\leanok` if a proof is reverted to `sorry`.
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
- Before proposing a commit, run `lake build` (and `leanblueprint all` if the Blueprint changed)
  and show `git status` and a summary of the diff.
- Never rewrite published history or force-push.

## Working environment

Inside the development container, everything is preinstalled: `lake`, `lean`, `leanblueprint`,
LaTeX, Graphviz and Jekyll. The Mathlib cache is already downloaded; if Mathlib is rebuilt from
source after a dependency change, run `lake exe cache get` instead. The container has no access
to the contributor's GitHub credentials, so pushing happens outside the container.
