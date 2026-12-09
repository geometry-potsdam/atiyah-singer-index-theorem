/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.IsometryConstructions
public import IndexTheory.KTheory.IntervalModules

@[expose] public section

/-!
# Operations on fixed-carrier homotopies

For families `(φ_s)_{s ∈ [0,1]}` of graded ⋆-homomorphisms `C → 𝒦_A(H)` (`HomFamily`):
the reversed family `HomFamily.symm`, the concatenation `HomFamily.trans`, and the family
`HomFamily.zeroDirectSum M χ = (0 ⊕ χ_s)` on `M ⊕ H`.
-/

open scoped RightActions CStarAlgebra unitInterval

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules


variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H M : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule A H]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] [CompleteSpace M]
  [GradedHilbertModule A M]

namespace HomFamily

/-- The reversed family `s ↦ φ_{1-s}`. -/
def symm (χ : HomFamily C A H) : HomFamily C A H where
  toFun s := χ.toFun (σ s)
  continuous_apply f := (χ.continuous_apply f).comp unitInterval.continuous_symm

@[simp] lemma symm_zero (χ : HomFamily C A H) : χ.symm.toFun 0 = χ.toFun 1 := by
  change χ.toFun (σ 0) = _; rw [unitInterval.symm_zero]

@[simp] lemma symm_one (χ : HomFamily C A H) : χ.symm.toFun 1 = χ.toFun 0 := by
  change χ.toFun (σ 1) = _; rw [unitInterval.symm_one]

/-- The concatenation of two families with `χ₁(1) = χ₂(0)`. -/
def trans (χ₁ χ₂ : HomFamily C A H) (h : χ₁.toFun 1 = χ₂.toFun 0) : HomFamily C A H where
  toFun s := if (s : ℝ) ≤ 1 / 2 then χ₁.toFun (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * s))
    else χ₂.toFun (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1))
  continuous_apply f := by
    have h1 : Continuous fun s : I =>
        ((χ₁.toFun (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * s)) f : 𝒦[A](H)) : 𝓛[A](H)) :=
      (χ₁.continuous_apply f).comp (continuous_projIcc.comp (by fun_prop))
    have h2 : Continuous fun s : I =>
        ((χ₂.toFun (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1)) f : 𝒦[A](H)) : 𝓛[A](H)) :=
      (χ₂.continuous_apply f).comp (continuous_projIcc.comp (by fun_prop))
    have h3 := Continuous.if_le h1 h2 (continuous_subtype_val : Continuous fun s : I => (s : ℝ))
      (continuous_const (y := (1 / 2 : ℝ))) (fun s hs => by
        have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ)) = 1 := by
          rw [hs]; exact Subtype.ext (by rw [Set.coe_projIcc]; norm_num)
        have e2 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ) - 1) = 0 := by
          rw [hs]; exact Subtype.ext (by rw [Set.coe_projIcc]; norm_num)
        rw [e1, e2, h])
    refine h3.congr fun s => ?_
    split_ifs <;> rfl

lemma trans_zero (χ₁ χ₂ : HomFamily C A H) (h : χ₁.toFun 1 = χ₂.toFun 0) :
    (χ₁.trans χ₂ h).toFun 0 = χ₁.toFun 0 := by
  have e : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 :=
    Subtype.ext (by rw [Set.coe_projIcc]; norm_num)
  change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)), e]

lemma trans_one (χ₁ χ₂ : HomFamily C A H) (h : χ₁.toFun 1 = χ₂.toFun 0) :
    (χ₁.trans χ₂ h).toFun 1 = χ₂.toFun 1 := by
  have e : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 :=
    Subtype.ext (by rw [Set.coe_projIcc]; norm_num)
  change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), e]

variable (M) in
/-- The family `s ↦ 0 ⊕ φ_s` on `M ⊕ H`. -/
def zeroDirectSum (χ : HomFamily C A H) : HomFamily C A (M ⊕[A] H) where
  toFun s := (0 : C →⋆ᵍ 𝒦[A](M)).directSum (χ.toFun s)
  continuous_apply f := by
    have hiso : Isometry fun T : 𝓛[A](H) => (0 : 𝓛[A](M)).blockDiag T :=
      Isometry.of_dist_eq fun T T' => by
        rw [dist_eq_norm, dist_eq_norm]
        exact ((EvenIsometry.isEmb_inr (E := M) T).sub (EvenIsometry.isEmb_inr T')).norm_eq
    exact hiso.continuous.comp (χ.continuous_apply f)

@[simp] lemma zeroDirectSum_apply (χ : HomFamily C A H) (s : I) :
    (χ.zeroDirectSum M).toFun s = (0 : C →⋆ᵍ 𝒦[A](M)).directSum (χ.toFun s) := rfl

end HomFamily

end IndexTheory.KTheory

end
