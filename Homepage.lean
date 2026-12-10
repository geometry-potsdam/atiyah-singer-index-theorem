import VersoBlog

open Verso Genre Blog

#docs (Page) homepage "Formalising the Atiyah–Singer index theorem" :=
:::::::
This project aims to formalise the Atiyah–Singer index theorem in
[Lean 4](https://lean-lang.org/) with [Mathlib](https://github.com/leanprover-community/mathlib4).

[Read the Blueprint](blueprint/) · [Explore the dependency graph](blueprint/Dependency-Graph/) ·
[View the progress summary](blueprint/Blueprint-Summary/)

# The theorem

Let $`D\colon C^\infty(M,E)\to C^\infty(M,F)` be an elliptic differential operator between
complex vector bundles over a closed manifold $`M` of dimension $`n`. Its analytic index is
the dimension of its kernel minus the dimension of its cokernel. The theorem computes this integer
from the symbol class $`\sigma_D` on the cotangent bundle:

$$`\operatorname{Index}(D)=(-1)^n\int_{T^*M}\operatorname{ch}_c(\sigma_D)\smile
\pi^*\operatorname{Todd}(TM\otimes_{\mathbb R}\mathbb C).`

Here $`\pi\colon T^*M\to M` is the bundle projection.

# Approach

The current formalisation follows Nigel Higson’s [K-theoretic proof of the index theorem][higson]
(Contemporary Mathematics 148, 1993).
For each compact Hausdorff space $`X`, quantisation of symbols gives an analytic index map
$`\operatorname{Ind}_X\colon K(X\times T^*M)\to K(X)`. The proof establishes that these maps are
module homomorphisms, are natural in $`X`, send the symbol class of an elliptic operator to its
index, and send a distinguished class to the unit. The last step is a computation with the
harmonic oscillator.

The argument uses [Trout's spectral model of K-theory][trout] for graded C\*-algebras and partly [Datta's formulation][datta] thereof.
Bott periodicity and the Chern character connect the K-theoretic index to the integral above.
The Blueprint treats elliptic differential operators of arbitrary order and includes the
cohomological formula for manifolds that need not be orientable.

[higson]: https://bookstore.ams.org/conm-148
[datta]: https://arxiv.org/abs/2410.21606
[trout]: https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-44/issue-2/On-graded-K-theory-elliptic-operators-and-the-functional-calculus/10.1215/ijm/1255984842.full

# The Blueprint

The [Blueprint](blueprint/) develops the argument in 99 definitions and 221 statements, from the
operator-algebraic foundations to the joint index theorem, Bott periodicity, the cohomological
formula and long exact sequences. Each statement and proof records its prerequisites. The
[dependency graph](blueprint/Dependency-Graph/) shows how the steps fit together.

# Formalisation progress

Rudolf Zeidler’s Lean library `IndexTheory` formalises graded Hilbert C\*-modules, spectral
K-theory and its long exact sequence, the maps induced by asymptotic morphisms, the harmonic
oscillator, and complex and Real Bott periodicity. The library comprises about 73,000 lines of
Lean and is free of `sorry`. Of the 320 Blueprint items, 94 are fully formalised and 63 partially
formalised.

The analytic index map, its four properties, and the cohomological index formula still await Lean
proofs. The Blueprint gives written arguments relative to the quoted textbook results, apart from
a planned Real version of the index theorem. Automated reviews have checked the written arguments;
human verification is still outstanding. The [progress summary](blueprint/Blueprint-Summary/)
tracks the Lean declarations linked to individual statements.

Remaining work includes the K-theoretic foundations of the index map, quantisation, elliptic
regularity on closed manifolds, compactly supported de Rham cohomology and the Chern character.

# Acknowledgements and participation

Rudolf Zeidler and Christoph Stephan maintain the project.

The Blueprint draws on Rudolf Zeidler’s notes on Higson’s proof. His `IndexTheory` library is
included with his permission. The [bibliography](blueprint/Bibliography/) lists the mathematical
sources. The [project repository](https://github.com/geometry-potsdam/atiyah-singer-index-theorem)
contains the Lean code and contributor instructions.
:::::::

/-- Render the project homepage with the default Verso theme. -/
def main (args : List String) : IO UInt32 :=
  blogMain Theme.default (.page ``homepage homepage.toPart #[]) (options := args)
