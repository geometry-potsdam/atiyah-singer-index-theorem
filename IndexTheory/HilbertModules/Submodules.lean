/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Basic

@[expose] public section

/-!
# Closed graded submodules of Hilbert modules

Vault: `proofs/evaluation_of_interval_submodules_proof.md` (first paragraph).

A norm-closed complex subspace `S` of a graded Hilbert `B`-module `G` which is invariant under the
right action and the grading is itself a graded Hilbert `B`-module, with the inherited action,
inner product, norm and grading.
-/

open scoped RightActions

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

/-- A closed graded submodule of a graded Hilbert `B`-module `G`. -/
structure HilbertSubmodule (B G : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G]
    [CStarModule Bᵐᵒᵖ G] [GradedHilbertModule B G] where
  /-- The underlying complex subspace. -/
  toSubmodule : Submodule ℂ G
  isClosed : IsClosed (toSubmodule : Set G)
  smul_op_mem : ∀ x ∈ toSubmodule, ∀ b : B, x <• b ∈ toSubmodule
  gradingOp_mem : ∀ x ∈ toSubmodule, gradingOp (A := B) x ∈ toSubmodule

namespace HilbertSubmodule

variable {B G : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
  [GradedHilbertModule B G]

variable (S : HilbertSubmodule B G)

instance : SMul Bᵐᵒᵖ S.toSubmodule where
  smul b x := ⟨(x : G) <• b.unop, S.smul_op_mem x x.2 b.unop⟩

@[simp] lemma coe_smul_op (x : S.toSubmodule) (b : B) : ((x <• b : S.toSubmodule) : G) = x <• b :=
  rfl

instance : Inner Bᵐᵒᵖ S.toSubmodule where
  inner x y := inner Bᵐᵒᵖ (x : G) (y : G)

@[simp] lemma hinner_coe (x y : S.toSubmodule) : ⟪x, y⟫_[B] = ⟪(x : G), (y : G)⟫_[B] := rfl

instance instCStarModule : CStarModule Bᵐᵒᵖ S.toSubmodule where
  inner_add_right := CStarModule.inner_add_right (E := G)
  inner_self_nonneg := CStarModule.inner_self_nonneg (E := G)
  inner_self {x} := by
    change inner Bᵐᵒᵖ (x : G) (x : G) = 0 ↔ x = 0
    rw [CStarModule.inner_self, Submodule.coe_eq_zero]
  inner_op_smul_right := CStarModule.inner_op_smul_right (E := G)
  inner_smul_right_complex := CStarModule.inner_smul_right_complex (E := G)
  star_inner x y := CStarModule.star_inner (x : G) (y : G)
  norm_eq_sqrt_norm_inner_self x := CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ) (x : G)

instance [CompleteSpace G] : CompleteSpace S.toSubmodule := S.isClosed.completeSpace_coe

instance instGradedHilbertModule : GradedHilbertModule B S.toSubmodule where
  gradingOp :=
    { toFun := fun x => ⟨gradingOp (A := B) (x : G), S.gradingOp_mem x x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  gradingOp_gradingOp x := Subtype.ext (GradedHilbertModule.gradingOp_gradingOp (x : G))
  gradingOp_smul_op x b := Subtype.ext (GradedHilbertModule.gradingOp_smul_op (x : G) b)
  hinner_gradingOp x y := GradedHilbertModule.hinner_gradingOp (x : G) (y : G)

@[simp] lemma coe_gradingOp (x : S.toSubmodule) :
    ((gradingOp (A := B) x : S.toSubmodule) : G) = gradingOp (A := B) (x : G) := rfl

end HilbertSubmodule

end IndexTheory.HilbertModules

end
