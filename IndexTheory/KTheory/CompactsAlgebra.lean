/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.KGroup

@[expose] public section

/-!
# The compact operators as a coefficient algebra of K-theory

`𝒦_B(E)` is a closed ⋆-ideal of `𝓛_B(E)`; its underlying type carries no order instance, so
`K (𝒦[B](E))` does not typecheck. `CompactsAlg B E` is a type synonym of `𝒦_B(E)` carrying the
canonical (spectral) order of a C⋆-algebra, as `GradedSubalgebra.Carrier` and
`Bott.CliffTensor` do, so that `K (CompactsAlg B E)` makes sense.
-/

noncomputable section

universe u

namespace IndexTheory.KTheory

open HilbertModules

variable (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
  [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule B E]

/-- `𝒦_B(E)` as a graded C⋆-algebra with its canonical (spectral) order. -/
def CompactsAlg : Type u := 𝒦[B](E)

instance : NonUnitalCStarAlgebra (CompactsAlg B E) :=
  inferInstanceAs (NonUnitalCStarAlgebra 𝒦[B](E))

instance : Grading (CompactsAlg B E) := inferInstanceAs (Grading 𝒦[B](E))

/-- The order of `CompactsAlg B E` is its canonical (spectral) order. -/
instance : PartialOrder (CompactsAlg B E) := CStarAlgebra.spectralOrder _

instance : StarOrderedRing (CompactsAlg B E) := CStarAlgebra.spectralOrderedRing _

/-- The identification `𝒦_B(E) → CompactsAlg B E` (the identity). -/
def CompactsAlg.of : 𝒦[B](E) →⋆ᵍ CompactsAlg B E := GradedHom.id _

/-- The identification `CompactsAlg B E → 𝒦_B(E)` (the identity). -/
def CompactsAlg.to : CompactsAlg B E →⋆ᵍ 𝒦[B](E) := GradedHom.id _

example : Type (u + 1) := K (CompactsAlg B E)

end IndexTheory.KTheory
