# Formalisation of the Atiyah–Singer Index Theorem

> **Contributors to the Atiyah–Singer index theorem project:** start with
> [`CONTRIBUTING.md`](CONTRIBUTING.md). It explains how to set up the ready-made development
> environment (`./setup.sh`, `./start.sh`, `./stop.sh`) and how to work with Lean, the Blueprint
> and the AI coding agent. Rules for coding agents are in [`AGENTS.md`](AGENTS.md).

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Blueprint](https://img.shields.io/badge/Blueprint-web-blue.svg)](https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/)
[![Dependency graph](https://img.shields.io/badge/Blueprint-dependency_graph-blue.svg)](https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/Dependency-Graph/)

This project aims to formalise the **Atiyah–Singer index theorem** in [Lean 4](https://lean-lang.org/),
building on [Mathlib](https://github.com/leanprover-community/mathlib4). The work is organised
around a Blueprint written with [Verso Blueprint](https://github.com/leanprover/verso-blueprint):
a mathematical text, itself a Lean document, in which every definition, statement and proof is
labelled and linked to its prerequisites and, where it exists, to its Lean formalisation, whose
status is computed from the Lean code.

- **Project homepage:** <https://geometry-potsdam.github.io/atiyah-singer-index-theorem/>
- **Blueprint (web):** <https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/>
- **Dependency graph:** <https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/Dependency-Graph/>
- **Progress summary:** <https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/Blueprint-Summary/>

## The theorem

Let $D\colon C^\infty(M,E)\to C^\infty(M,F)$ be an elliptic differential operator between smooth
complex vector bundles over a closed smooth manifold $M$. Then $D$ is Fredholm, and its analytic
index $\dim\ker D-\dim\operatorname{coker} D$ is determined by the K-theory class of its principal
symbol. In cohomological form, for $M$ of dimension $n$,

$$
\operatorname{Index}(D)=(-1)^n\int_{T^*M}\operatorname{ch}_c(\sigma_D)\smile\pi^*\operatorname{Todd}(TM\otimes_{\mathbb R}\mathbb C).
$$

The goal of the project is a formalisation of the index theorem as such. The proof followed at
present is one route to it, not a restriction of the project's scope; other proofs and
generalisations (families, equivariant and Real versions) are within scope.

## Mathematical approach

The current route follows Nigel Higson's K-theoretic proof,
*On the K-theory proof of the index theorem*, Contemp. Math. 148 (1993), 67–86
([AMS volume page](https://bookstore.ams.org/conm-148)). Higson constructs, for a closed manifold
$M$ and every compact Hausdorff space $X$, homomorphisms
$\operatorname{Ind}_X\colon K(X\times T^*M)\to K(X)$ by quantising symbols to asymptotic
morphisms, and proves four properties: module structure, naturality, the value on the symbol
class of an elliptic operator (its index), and the value on a *distinguished class* (the unit).
The last property reduces to an explicit computation with the harmonic oscillator. The
cohomological formula then follows from Bott periodicity and a Chern character computation.

The development in the Blueprint uses

- the **spectral model of K-theory** of graded C\*-algebras of S. Datta,
  [arXiv:2410.21606](https://arxiv.org/abs/2410.21606), in which a cycle is a graded Hilbert module
  with a graded \*-homomorphism from $C_0(\mathbb R)$ into its compact operators;
- **Bott periodicity** proved inside this model by the Dirac and harmonic-oscillator argument;
- a generalisation of Higson's third property to elliptic operators of **arbitrary order**;
- an explicit comparison with **bundle K-theory** and an intrinsic compactly supported
  **de Rham Chern character**, giving the cohomological formula on possibly non-orientable
  manifolds;
- plain (complex) and **Real** versions of all reusable notions.

Further background: Atiyah–Singer, *The index of elliptic operators I*
([doi:10.2307/1970715](https://doi.org/10.2307/1970715)); Lance, *Hilbert C\*-Modules*
([doi:10.1017/CBO9780511526206](https://doi.org/10.1017/CBO9780511526206)); Higson–Roe,
*Analytic K-Homology*; Bott–Tu, *Differential Forms in Algebraic Topology*
([doi:10.1007/978-1-4757-3951-0](https://doi.org/10.1007/978-1-4757-3951-0)). The full
bibliography, with links to the original publications, is part of the Blueprint. This repository
does not contain copies of any of these publications.

## The Blueprint

The Blueprint (the Lean library `Blueprint`, chapters in [`Blueprint/Chapters/`](Blueprint/Chapters))
contains the complete mathematical development. It is generated from Rudolf Zeidler's vault, and
its chapters follow the topic guides of the vault:

| Chapter | Content |
| --- | --- |
| Introduction | the two principal theorems, the model, how the proofs fit together |
| Conventions and foundations | conventions, quoted background on C\*-algebras and Hilbert C\*-modules, graded operator theory, spectral K-theory, $K(\mathbb C)\cong\mathbb Z$, products and asymptotic morphisms |
| The harmonic oscillator | exterior algebras, Fourier analysis, Hermite functions, the family oscillator theorem |
| The joint index theorem | quantisation and the analytic index map, elliptic operators, the distinguished class |
| Bott periodicity | Clifford coefficient algebras, Bott and Dirac maps, complex and Real periodicity |
| Bundle interface and cohomological formula | bundle K-theory, the compactly supported de Rham character, the Todd correction |
| Long exact sequences | suspensions, half-exactness, mapping cones, the long exact sequence |
| Sources | what became of the source results, the quoted external inputs, the scope |

It has 99 definitions and 221 statements: 195 statements of the development (194 of them with
proofs; the exception is the planned Real index theorem) and 26 quoted external inputs (one of
which also receives a proof). The dependency graph shows the dependencies declared in the vault,
separately for statements and proofs, and the progress summary shows what is formalised and what
is ready to be formalised.

## Current state

- **Mathematics.** Every definition and statement of the Blueprint has a complete written
  argument relative to the quoted external inputs, except the planned Real version of the index
  theorem. The arguments have been checked by automated reviews only; human verification is
  outstanding. Items whose latest recorded review is not positive carry a tag in the Blueprint.
- **Formalisation.** The Lean library [`IndexTheory/`](IndexTheory) is Rudolf Zeidler's
  formalisation (about 73,000 lines in 157 modules, free of `sorry`, using only the standard
  axioms), incorporated from his IndexTheory project with his permission and ported to Mathlib
  `v4.36.0`. It formalises graded Hilbert C\*-modules and Kasparov stabilisation, spectral
  K-theory, half-exactness and the long exact sequence, the K-homomorphisms induced by asymptotic
  morphisms, the harmonic oscillator, and complex, Real and eightfold Real Bott periodicity. Of the
  320 Blueprint items, 94 are formalised completely (linked to their declarations, whose status
  Verso Blueprint checks), 63 partially (tagged `lean-partial`, with the declarations and a note on
  what is missing) and 8 have related declarations only (tagged `lean-related`). The library
  `AtiyahSingerIndexTheorem/` is still a placeholder.

## Remaining work

1. Have Rudolf Zeidler confirm the formalisation status of the Blueprint items, and complete the
   partially formalised ones (often only the Real version or a separately stated item is missing).
2. Formalise the remaining K-theoretic foundations of the index theorem: $K(\mathbb C)\cong\mathbb Z$,
   K-groups of spaces, balanced products, family cycles, the family oscillator theorem.
3. Formalise semiclassical quantisation and the analytic index map, then the fourth property
   (distinguished class).
4. Develop differential operators, Sobolev spaces and elliptic regularity on closed manifolds, and
   formalise the third property (elliptic operators).
5. Develop compactly supported de Rham cohomology and characteristic classes, and formalise the
   cohomological formula.
6. Verify the written arguments by human review, starting with the index-theoretic chapters.

The progress summary of the Blueprint lists the items that are ready to be formalised.

## Acknowledgements

The mathematical content of the Blueprint is taken from **Rudolf Zeidler's** *Higson index theory
vault*, a collection of Obsidian notes developing Higson's proof and Bott periodicity in the
spectral model, which is kept in a separate workspace repository of the Potsdam geometry group and
is not copied into this repository. The Lean library `IndexTheory/` is **Rudolf Zeidler's** work,
incorporated from his IndexTheory project with his permission; its provenance and the changes made
in porting it are recorded in [`IndexTheory/README.md`](IndexTheory/README.md). The Blueprint is generated from the notes by
[`scripts/vault_to_verso`](scripts/vault_to_verso). The mathematical sources of the vault
are, above all, Higson's paper and Datta's spectral model of K-theory; all sources are cited in the
Blueprint.

## Repository layout

- [`IndexTheory/`](IndexTheory) — Rudolf Zeidler's Lean library (spectral K-theory, Bott
  periodicity, …); see its [README](IndexTheory/README.md).
- [`AtiyahSingerIndexTheorem/`](AtiyahSingerIndexTheorem) — further Lean sources (currently a placeholder);
  [`AtiyahSingerIndexTheorem/Mathlib`](AtiyahSingerIndexTheorem/Mathlib) is reserved for material
  intended for Mathlib.
- [`Blueprint/`](Blueprint) — the Verso Blueprint (`Document.lean`, the top-level document, and
  `Chapters/`), generated from the vault (do not edit by hand; see below);
  [`BlueprintMain.lean`](BlueprintMain.lean) renders it.
- [`scripts/vault_to_verso/`](scripts/vault_to_verso) — the generator and the formalisation status
  of the items.
- [`scripts/CheckAxioms.lean`](scripts/CheckAxioms.lean) — checks the axioms of every declaration
  of `IndexTheory`.
- [`.github/workflows/`](.github/workflows) — CI: building the Lean project, the Blueprint and the
  website.

## Building

The Lean project:

```bash
lake exe cache get
lake build
lake env lean -DmaxSynthPendingDepth=3 scripts/CheckAxioms.lean   # axioms of IndexTheory
```

The Blueprint (no further tools needed; the first build compiles Verso):

```bash
lake exe vbp build          # writes the website to _out/site/html-multi/
lake exe vbp build --serve  # preview the Blueprint at the URL printed by Verso
lake exe vbp check          # reports unresolved references and missing declarations
```

Preview the homepage and Blueprint together. Open the local URL printed by Verso.

```bash
./scripts/build-site.sh
lake exe verso-serve _out/www
```

Regenerating the Blueprint chapters (requires a checkout of the vault; see
[`scripts/vault_to_verso/README.md`](scripts/vault_to_verso/README.md)):

```bash
python3 scripts/vault_to_verso/convert.py PATH/TO/Higson-Index-Theory-Vault
```

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Discussion of Lean formalisation projects takes place on
the [Lean Zulip](https://leanprover.zulipchat.com/).

## Licence

The contents of this repository are licensed under the [Apache License 2.0](LICENSE).
