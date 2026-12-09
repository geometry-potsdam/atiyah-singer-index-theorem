/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Basic

@[expose] public section

/-!
# Continuity of the operations of a Hilbert module

The right action `x ↦ x a`, the inner product and the grading operator of a (graded) Hilbert
`A`-module are continuous; the grading operator is isometric.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

lemma continuous_smul_op (a : A) : Continuous fun x : E => x <• a :=
  let f : E →+ E :=
    { toFun := fun x => x <• a
      map_zero' := zero_smul_op (A := A) a
      map_add' := fun x y => smul_op_add x y a }
  AddMonoidHomClass.continuous_of_bound f ‖a‖ fun x => by
    rw [mul_comm]; exact norm_smul_op_le (A := A) x a

lemma continuous_hinner : Continuous fun p : E × E => ⟪p.1, p.2⟫_[A] :=
  continuous_unop.comp CStarModule.continuous_inner

lemma _root_.Continuous.hinner {α : Type*} [TopologicalSpace α] {f g : α → E} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => ⟪f x, g x⟫_[A] :=
  continuous_hinner.comp (hf.prodMk hg)

variable [Grading A] [GradedHilbertModule A E]

/-- The grading operator of a graded Hilbert module is isometric. -/
lemma norm_gradingOp (x : E) : ‖gradingOp (A := A) x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_norm_hinner (A := A), norm_eq_sqrt_norm_hinner (A := A) x,
    GradedHilbertModule.hinner_gradingOp, norm_grading]

lemma continuous_gradingOp : Continuous (gradingOp (A := A) : E →ₗ[ℂ] E) :=
  AddMonoidHomClass.continuous_of_bound (gradingOp (A := A) : E →ₗ[ℂ] E) 1 fun x => by
    rw [one_mul, norm_gradingOp]

end IndexTheory.HilbertModules

end
