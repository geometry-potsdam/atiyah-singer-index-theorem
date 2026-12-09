/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Basic
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

/-!
# Gram matrices in Hilbert modules

Lance, Lemma 4.2: for `x₁, …, xₙ` in a Hilbert `A`-module, the matrix `(⟨xᵢ, xⱼ⟩)` is positive in
`Mₙ(A)` (Mathlib's `CStarMatrix n n A`).

The proof avoids the identification `Mₙ(A) ≅ 𝒦(Aⁿ)`. Write `G = G⁺ - G⁻` and `N = G⁻`. Then
`N G N = -N³`, and `N G N = N⋆ G N` is again a Gram matrix (of the vectors `uⱼ = Σₖ xₖ Nₖⱼ`), so its
diagonal entries are positive in `A`. On the other hand `N³ = Y⋆ Y` with `Y = N^{1/2} N`, whose
diagonal entries `Σₖ Yₖᵢ⋆ Yₖᵢ` are positive as well. Hence all `Yₖᵢ` vanish, `N³ = 0` and `N = 0`.

The functional calculus part is stated for an arbitrary C⋆-algebra
(`nonneg_of_forall_star_mul_self`, `exists_eq_star_mul_self_of_nonneg`) and then applied to
`CStarMatrix n n A`. Applying the `CFC` lemmas to `CStarMatrix` directly fails: instance search
picks the entrywise `ℝ`-action, for which `SMulCommClass ℝ` and `IsScalarTower ℝ` are not found.

* `hinner_self_nonneg`, `hinner_sum_left`, `hinner_sum_right`: basic facts about `⟪·, ·⟫_[A]`.
* `gram x`: the Gram matrix; `gram_nonneg`: it is positive.
* `exists_gram_eq_star_mul_self`: `⟨xᵢ, xⱼ⟩ = Σₖ wₖᵢ⋆ wₖⱼ` for a matrix `w` over `A`.
-/

open scoped RightActions

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

section Abstract

variable {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

lemma exists_eq_star_mul_self_of_nonneg {a : C} (h : 0 ≤ a) : ∃ b, a = star b * b :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h

/-- A self-adjoint `G` is positive as soon as `Y⋆ Y = -(N⋆ G N)` forces `Y = 0`. Indeed for
`N = G⁻` we have `N G N = -N³` and `N³ = Y⋆ Y` with `Y = N^{1/2} N`. -/
lemma nonneg_of_forall_star_mul_self {G : C} (hG : IsSelfAdjoint G)
    (h : ∀ N Y : C, star Y * Y = -(star N * G * N) → Y = 0) : 0 ≤ G := by
  rw [← CFC.negPart_eq_zero_iff G hG]
  obtain ⟨N, hN⟩ : ∃ N, N = G⁻ := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : 0 ≤ N := hN ▸ CFC.negPart_nonneg G
  have hNsa : IsSelfAdjoint N := IsSelfAdjoint.of_nonneg hN0
  have h1 : N * G * N = -(N * N * N) := by
    have hd : G = G⁺ - N := by rw [hN, CFC.posPart_sub_negPart G hG]
    calc N * G * N = N * (G⁺ - N) * N := by rw [← hd]
      _ = -(N * N * N) := by rw [mul_sub, hN, CFC.negPart_mul_posPart, zero_sub, neg_mul]
  have h2 : star (CFC.sqrt N * N) * (CFC.sqrt N * N) = N * N * N := by
    rw [star_mul, hNsa.star_eq, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg N)).star_eq,
      mul_assoc, ← mul_assoc (CFC.sqrt N), CFC.sqrt_mul_sqrt_self N hN0, mul_assoc]
  have hY0 : CFC.sqrt N * N = 0 := h N _ (by rw [h2, hNsa.star_eq, h1, neg_neg])
  have h4 : N * N * N = 0 := by rw [← h2, hY0, mul_zero]
  have h5 : N * N = 0 := by
    refine star_mul_self_eq_zero.mp ?_
    rw [star_mul, hNsa.star_eq, ← mul_assoc, h4, zero_mul]
  exact star_mul_self_eq_zero.mp (by rw [hNsa.star_eq, h5])

end Abstract

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- Lance (1.1)(iv): `⟨x, x⟩ ≥ 0`. -/
lemma hinner_self_nonneg (x : E) : 0 ≤ ⟪x, x⟫_[A] :=
  MulOpposite.op_nonneg.mp (CStarModule.inner_self_nonneg (A := Aᵐᵒᵖ) (x := x))

lemma hinner_sum_right {κ : Type*} (s : Finset κ) (x : E) (f : κ → E) :
    ⟪x, ∑ k ∈ s, f k⟫_[A] = ∑ k ∈ s, ⟪x, f k⟫_[A] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hinner_add_right, ih]

lemma hinner_sum_left {κ : Type*} (s : Finset κ) (f : κ → E) (y : E) :
    ⟪∑ k ∈ s, f k, y⟫_[A] = ∑ k ∈ s, ⟪f k, y⟫_[A] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hinner_add_left, ih]

variable {n : Type*}

variable (A) in
/-- The **Gram matrix** `(⟨xᵢ, xⱼ⟩)` of a finite family in a Hilbert `A`-module. -/
def gram (x : n → E) : CStarMatrix n n A := CStarMatrix.ofMatrix fun i j => ⟪x i, x j⟫_[A]

@[simp] lemma gram_apply (x : n → E) (i j : n) : gram A x i j = ⟪x i, x j⟫_[A] := rfl

lemma isSelfAdjoint_gram (x : n → E) : IsSelfAdjoint (gram A x) :=
  CStarMatrix.ext fun i j => by rw [CStarMatrix.star_apply, gram_apply, gram_apply, star_hinner]

variable [Fintype n]

/-- `M⋆ G(x) M = G(u)` with `uⱼ = Σₖ xₖ Mₖⱼ`. -/
lemma star_mul_gram_mul (x : n → E) (M : CStarMatrix n n A) :
    star M * gram A x * M = gram A fun j => ∑ k, x k <• M k j := by
  ext i j
  rw [gram_apply, hinner_sum_left, CStarMatrix.mul_apply]
  simp_rw [hinner_sum_right, CStarMatrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hinner_smul_op_left, hinner_smul_op_right, CStarMatrix.star_apply, gram_apply, mul_assoc]

/-- Lance, Lemma 4.2: the Gram matrix `(⟨xᵢ, xⱼ⟩)` is positive in `Mₙ(A)`. -/
theorem gram_nonneg (x : n → E) : 0 ≤ gram A x := by
  refine nonneg_of_forall_star_mul_self (isSelfAdjoint_gram x) fun N Y hY => ?_
  rw [star_mul_gram_mul] at hY
  have hnn : ∀ i k, 0 ≤ star (Y k i) * Y k i := fun i k => star_mul_self_nonneg _
  have h3 : ∀ i, ∑ k, star (Y k i) * Y k i = 0 := by
    intro i
    refine le_antisymm ?_ (Finset.sum_nonneg fun k _ => hnn i k)
    have h := congrFun (congrFun hY i) i
    rw [CStarMatrix.mul_apply] at h
    simp_rw [CStarMatrix.star_apply] at h
    rw [h, CStarMatrix.neg_apply, gram_apply, neg_nonpos]
    exact hinner_self_nonneg _
  ext k i
  exact star_mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn i k).mp (h3 i) k (Finset.mem_univ k))

/-- The Gram matrix factors: `⟨xᵢ, xⱼ⟩ = Σₖ wₖᵢ⋆ wₖⱼ` for some matrix `w` over `A`. -/
lemma exists_gram_eq_star_mul_self (x : n → E) :
    ∃ w : n → n → A, ∀ i j, ⟪x i, x j⟫_[A] = ∑ k, star (w k i) * w k j := by
  obtain ⟨W, hW⟩ := exists_eq_star_mul_self_of_nonneg (gram_nonneg (A := A) x)
  refine ⟨fun k i => W k i, fun i j => ?_⟩
  rw [← gram_apply, hW, CStarMatrix.mul_apply]
  rfl

end IndexTheory.HilbertModules

end
