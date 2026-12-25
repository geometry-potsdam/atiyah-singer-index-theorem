/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.GradedAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Function algebras as graded C⋆-algebras; the graded spectral algebra `𝒮`

Vault: `definitions/function_algebras.md` (items 3, 4 for `Y = [0,1]`),
`definitions/graded_spectral_algebra.md`.

* `𝒮 = C₀(ℝ)` with the grading `(ε f)(x) = f(-x)`.
* `A[0,1] = C([0,1], A)` with the pointwise grading, and the evaluations `ev_t : A[0,1] → A`.

The standard elements `u, v` of `𝒮` and the general `C₀(Y, A)` are not needed for the
definition of `K(A)` and are omitted.
-/

open scoped ZeroAtInfty CStarAlgebra

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

/-! ### The graded spectral algebra -/

/-- The graded spectral algebra `𝒮`: the C⋆-algebra `C₀(ℝ, ℂ)`, graded by reflection
(see `SpectralAlgebra.instGrading`). A type synonym, so that `C₀(ℝ, ℂ)` itself keeps no grading. -/
def SpectralAlgebra : Type := C₀(ℝ, ℂ)

@[inherit_doc] scoped notation "𝒮" => SpectralAlgebra

namespace SpectralAlgebra

noncomputable instance : NonUnitalCStarAlgebra 𝒮 := inferInstanceAs (NonUnitalCStarAlgebra C₀(ℝ, ℂ))

/-- View an element of `𝒮` as a function `ℝ → ℂ`. -/
noncomputable instance : FunLike 𝒮 ℝ ℂ := inferInstanceAs (FunLike C₀(ℝ, ℂ) ℝ ℂ)

/-- The reflection `f ↦ f(-·)` as a ⋆-endomorphism of `𝒮`. -/
noncomputable def reflection : 𝒮 →⋆ₙₐ[ℂ] 𝒮 where
  toFun f := ZeroAtInftyContinuousMap.comp (show C₀(ℝ, ℂ) from f) (Homeomorph.neg ℝ).toCocompactMap
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

lemma reflection_apply (f : 𝒮) (x : ℝ) : reflection f x = f (-x) := rfl

/-- The grading of `𝒮`: `(ε f)(x) = f(-x)`. Its even elements are the even functions and its odd
elements the odd functions. -/
noncomputable instance instGrading : Grading 𝒮 where
  grading := reflection
  grading_grading f := by
    change ZeroAtInftyContinuousMap.comp (ZeroAtInftyContinuousMap.comp (show C₀(ℝ, ℂ) from f) _) _
      = (show C₀(ℝ, ℂ) from f)
    ext x
    change (show C₀(ℝ, ℂ) from f) (-(-x)) = _
    rw [neg_neg]

end SpectralAlgebra

/-! ### `A[0,1] = C([0,1], A)` -/

section Interval

variable (A : Type*) [NonUnitalCStarAlgebra A] [Grading A]

/-- `A[0,1] = C([0,1], A)` (a C⋆-algebra with the supremum norm). -/
abbrev IntervalAlgebra : Type _ := C(unitInterval, A)

variable {A}

/-- The pointwise grading `(ε f)(t) = ε_A (f t)` on `C([0,1], A)` as a ⋆-endomorphism. -/
noncomputable def IntervalAlgebra.pointwiseGrading :
    C(unitInterval, A) →⋆ₙₐ[ℂ] C(unitInterval, A) where
  toFun f := (⟨grading, map_continuous _⟩ : C(A, A)).comp f
  map_smul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_star' _ := by ext; exact map_star grading _

noncomputable instance IntervalAlgebra.instGrading : Grading C(unitInterval, A) where
  grading := pointwiseGrading
  grading_grading f := by ext; simp [pointwiseGrading]

@[simp]
lemma IntervalAlgebra.grading_apply (f : C(unitInterval, A)) (t : unitInterval) :
    grading f t = grading (f t) := rfl

/-- The evaluation `ev_t : A[0,1] → A`, a graded ⋆-homomorphism. -/
noncomputable def ev (t : unitInterval) : C(unitInterval, A) →⋆ᵍ A where
  toFun f := f t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

/-- `C([0,1], A)` with the pointwise order is a star-ordered ring: an element is positive iff it is
pointwise positive. (Needed because Mathlib's Hilbert C⋆-modules take the order as data; for a
C⋆-algebra it is the canonical one.) Mathlib derives this from a continuous square root on the
positive cone (`ContinuousSqrt`), which a C⋆-algebra has by `CFC.continuousOn_sqrt`. The
`ContinuousSqrt A` structure is kept local: as a global instance it would form a diamond at
`A = ℂ`. -/
instance IntervalAlgebra.instStarOrderedRing [PartialOrder A] [StarOrderedRing A] :
    StarOrderedRing C(unitInterval, A) := by
  let _ : ContinuousSqrt A :=
    { sqrt := fun x => CFC.sqrt (x.2 - x.1)
      continuousOn_sqrt :=
        CFC.continuousOn_sqrt.comp (continuous_snd.sub continuous_fst).continuousOn
          fun x hx => sub_nonneg.mpr hx
      sqrt_nonneg := fun x _ => CFC.sqrt_nonneg _
      sqrt_mul_sqrt := fun x hx => by
        rw [CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hx), add_sub_cancel] }
  infer_instance

@[simp] lemma ev_apply (t : unitInterval) (f : C(unitInterval, A)) : ev t f = f t := rfl

end Interval

end IndexTheory.KTheory
