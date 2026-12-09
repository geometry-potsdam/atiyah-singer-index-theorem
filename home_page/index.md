---
usemathjax: true
---

## About the project

This project aims to formalise the **Atiyah–Singer index theorem** in
[Lean 4](https://lean-lang.org/), building on
[Mathlib](https://github.com/leanprover-community/mathlib4).

For an elliptic differential operator $D\colon C^\infty(M,E)\to C^\infty(M,F)$ between complex
vector bundles over a closed manifold $M$ of dimension $n$, the theorem computes the analytic index
$\dim\ker D-\dim\operatorname{coker}D$ from the symbol of $D$:

$$
\operatorname{Index}(D)=(-1)^n\int_{T^*M}\operatorname{ch}_c(\sigma_D)\smile\pi^*\operatorname{Todd}(TM\otimes_{\mathbb R}\mathbb C).
$$

The project formalises the index theorem as such. The proof followed at present is one route to
it, not a limit on the project's scope.

## Approach

The current route follows Nigel Higson's K-theoretic proof
(*On the K-theory proof of the index theorem*, Contemp. Math. 148, 1993;
[AMS volume](https://bookstore.ams.org/conm-148)). For a closed manifold $M$ and every compact
Hausdorff space $X$, analytic index maps $\operatorname{Ind}_X\colon K(X\times T^*M)\to K(X)$ are
constructed by quantising symbols, and four properties are proved: they are module
homomorphisms, they are natural, they send the symbol class of an elliptic operator to its index,
and they send a distinguished class to the unit. The last property is a computation with the
harmonic oscillator. The cohomological formula follows with Bott periodicity and the Chern
character.

K-theory is developed in the spectral model of graded C\*-algebras due to S. Datta
([arXiv:2410.21606](https://arxiv.org/abs/2410.21606)), in which Bott periodicity is proved by a
Dirac and harmonic-oscillator argument. The development generalises Higson's argument to elliptic
operators of arbitrary order and derives the cohomological formula on manifolds that need not be
orientable.

## The Blueprint

The [Blueprint]({{ site.url }}/blueprint/) is the mathematical plan of the project, written with
[Verso Blueprint](https://github.com/leanprover/verso-blueprint). Every definition, statement and
proof is written out, labelled and linked to its prerequisites; the
[dependency graph]({{ site.url }}/blueprint/Dependency-Graph/) shows how they fit together, and
the [progress summary]({{ site.url }}/blueprint/Blueprint-Summary/) shows what has been
formalised. The formalisation status of each item is computed from the Lean code it is linked to.

The Blueprint is generated from Rudolf Zeidler's notes and contains 99 definitions and 221
statements, organised into chapters on operator-algebraic foundations and spectral K-theory, the
harmonic oscillator, the joint index theorem (quantisation, elliptic operators, the distinguished
class), Bott periodicity, the cohomological formula and long exact sequences.

## Current state

- **Mathematics:** every statement has a complete written argument relative to a small set of
  quoted textbook results, except for a planned Real version of the index theorem. The arguments
  have so far been checked only by automated reviews; human verification is outstanding.
- **Formalisation:** the repository contains Rudolf Zeidler's Lean library *IndexTheory*
  (about 73,000 lines, free of `sorry`), which formalises graded Hilbert C\*-modules, spectral
  K-theory and its long exact sequence, the K-theory maps induced by asymptotic morphisms, the
  harmonic oscillator, and complex and Real Bott periodicity. Of the 320 Blueprint items, 94 are
  formalised completely and 63 partially; the progress summary shows which.
- **Not yet formalised:** the index-theoretic part (quantisation, the analytic index map and its
  four properties, elliptic operators) and the cohomological formula.
- **Remaining work:** completing the partially formalised items, the K-theoretic foundations of
  the index map, quantisation, the analytic index map and its four properties, elliptic regularity
  on closed manifolds, compactly supported de Rham cohomology and the Chern character, and the
  cohomological formula.

## Acknowledgements

The mathematical content of the Blueprint is taken from Rudolf Zeidler's notes on Higson's proof
(an Obsidian vault), and the formalisation in this repository starts from his Lean library
*IndexTheory*, incorporated with his permission. The main sources are
Higson's paper and Datta's spectral model of K-theory; all sources are cited, with links to the
original publications, in the Blueprint.

## Links

* [GitHub repository](https://github.com/geometry-potsdam/atiyah-singer-index-theorem)
* [Lean Zulip chat](https://leanprover.zulipchat.com/) for coordination
