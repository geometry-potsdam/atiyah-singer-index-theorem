/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Conj
public import IndexTheory.CStarAlgebra.ClosedStarIdeal

@[expose] public section

/-!
# Real structures on invariant closed ideals

A closed ⋆-ideal `I` of a Real graded C⋆-algebra `A` that is invariant under the grading and the
Real structure is a Real graded C⋆-algebra with the restricted Real structure (the Real
counterpart of `ClosedStarIdeal.GradingInvariant`).
-/

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj

variable {A : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]

/-- A closed ⋆-ideal of a Real graded C⋆-algebra is **Real-invariant** if `τ(I) ⊆ I`. -/
class _root_.IndexTheory.ClosedStarIdeal.RealInvariant (I : ClosedStarIdeal A) : Prop where
  realConj_mem : ∀ {x : A}, x ∈ I → realConj x ∈ I

variable (I : ClosedStarIdeal A) [I.GradingInvariant] [I.RealInvariant]

/-- The restricted Real structure `I → Ī`. -/
def idealConjHom : I →⋆ᵍ Conj I where
  toFun x := toConj ⟨realConj (x : A), ClosedStarIdeal.RealInvariant.realConj_mem x.2⟩
  map_smul' c x := Subtype.ext (realConj_smul c (x : A))
  map_zero' := Subtype.ext realConj_zero
  map_add' x y := Subtype.ext (realConj_add (x : A) y)
  map_mul' x y := Subtype.ext (realConj_mul (x : A) y)
  map_star' x := Subtype.ext (realConj_star (x : A))
  map_grading' x := Subtype.ext (realConj_grading (x : A))

/-- A grading- and Real-invariant closed ⋆-ideal is a Real graded C⋆-algebra. -/
instance instRealStructureIdeal : RealStructure I where
  conjHom := idealConjHom I
  conjHom_conjHom x := Subtype.ext (realConj_realConj (x : A))

variable {I} in
@[simp] lemma coe_realConj_ideal (x : I) : ((realConj x : I) : A) = realConj (x : A) := rfl

end IndexTheory.Real
