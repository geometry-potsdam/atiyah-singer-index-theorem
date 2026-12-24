/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.DirectSum
public import IndexTheory.HilbertModules.GramMatrix
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

/-!
# The (graded) interior tensor product and the pushforward of cycles

Vault: `definitions/lance_interior_tensor_product.md`,
`propositions/lance_interior_tensor_inner_product.md` (Lance, Prop. 4.5),
`propositions/lance_completion_of_inner_product_modules.md`,
`propositions/lance_tensor_one_homomorphism.md` (Lance, (4.6)),
`definitions/graded_interior_tensor_product.md`,
`propositions/graded_interior_tensor_product_structure.md`,
`definitions/pushforward_of_cycles.md`, `propositions/pushforward_lands_in_compacts.md`.

Let `E` be a Hilbert `A`-module, `F` a Hilbert `B`-module and `ι : A → 𝓛_B(F)` a ⋆-homomorphism.
Following Lance:

1. `E ⊗[ℂ] F` carries the `B`-valued sesquilinear form
   `⟨x₁ ⊗ y₁, x₂ ⊗ y₂⟩ = ⟨y₁, ι(⟨x₁, x₂⟩) y₂⟩` (`tinner`).
2. `N` is its null space `{z | ⟨z, z⟩ = 0}` (`nullSpace`); `E ⊗_A F = (E ⊗[ℂ] F) / N` (`Alg`) is
   an inner-product `B`-module with right action `(x ⊗ y) b = x ⊗ (y b)`.
3. `E ⊗_ι F` (`InteriorTensor`) is its completion, a Hilbert `B`-module.

The inner product on the completion is Mathlib's `Completion.toInner` (the extension of `inner`
along the dense embedding of `E ⊗_A F × E ⊗_A F`), which agrees with the algebraic inner product
(`inner_toCompl`) and is jointly continuous (`continuous_inner`). The Hilbert-module axioms of the
completion (`instCStarModule`) are derived from those of `E ⊗_A F` by density.

The analytic facts that Lance proves are separate lemmas: positivity of the form
(`tinner_self_nonneg`, from positivity of Gram matrices, `HilbertModules/GramMatrix.lean`), the
Cauchy–Schwarz consequence `tinner_eq_zero_of_null` (Prop. 4.5) and the estimate (4.6) for `T ⊗ 1`
(`exists_tinner_map_add`). The graded structure and `T ↦ T ⊗ 1` are checked on the image of
`E ⊗[ℂ] F` and extended by continuity. Compactness of `T ⊗ 1` (Lance, Prop. 4.7) and
`pushforwardHom` are in `HilbertModules/InteriorTensorMaps.lean`.
-/

open scoped RightActions CStarAlgebra TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite UniformSpace TensorProduct

namespace InteriorTensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

/-! ### Step 1: the `B`-valued form on `E ⊗[ℂ] F` -/

/-- For fixed `x₁, y₁`: the linear map `x₂ ⊗ y₂ ↦ ⟨y₁, ι(⟨x₁, x₂⟩) y₂⟩`. -/
def innerRight (x₁ : E) (y₁ : F) : E ⊗[ℂ] F →ₗ[ℂ] B :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x₂ y₂ => ⟪y₁, ι ⟪x₁, x₂⟫_[A] y₂⟫_[B])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [Adjointable.map_add]) (fun _ _ _ => by simp [Adjointable.map_smul])

@[simp] lemma innerRight_tmul (x₁ x₂ : E) (y₁ y₂ : F) :
    innerRight ι x₁ y₁ (x₂ ⊗ₜ y₂) = ⟪y₁, ι ⟪x₁, x₂⟫_[A] y₂⟫_[B] := rfl

/-- `(x₁, y₁) ↦ innerRight x₁ y₁`, biadditive. -/
def innerAux : E →+ F →+ (E ⊗[ℂ] F →ₗ[ℂ] B) :=
  AddMonoidHom.mk' (fun x₁ => AddMonoidHom.mk' (fun y₁ => innerRight ι x₁ y₁)
      (fun y y' => TensorProduct.ext' fun _ _ => by simp))
    (fun x x' => by ext y : 1; exact TensorProduct.ext' fun _ _ => by simp)

lemma innerAux_smul (c : ℂ) (x : E) (y : F) :
    innerAux ι (c • x) y = star c • innerAux ι x y :=
  TensorProduct.ext' fun _ _ => by simp [innerAux]

lemma innerAux_smul' (c : ℂ) (x : E) (y : F) :
    innerAux ι x (c • y) = star c • innerAux ι x y :=
  TensorProduct.ext' fun _ _ => by simp [innerAux]

/-- The first variable of the form (conjugate-linear, here only recorded as additive). -/
def innerLeft : E ⊗[ℂ] F →+ (E ⊗[ℂ] F →ₗ[ℂ] B) :=
  TensorProduct.liftAddHom (innerAux ι) fun c x y => by
    rw [innerAux_smul, innerAux_smul']

/-- Lance's `B`-valued form on `E ⊗[ℂ] F`:
`⟨x₁ ⊗ y₁, x₂ ⊗ y₂⟩ = ⟨y₁, ι(⟨x₁, x₂⟩) y₂⟩`. -/
def tinner (z w : E ⊗[ℂ] F) : B := innerLeft ι z w

@[simp] lemma tinner_tmul (x₁ x₂ : E) (y₁ y₂ : F) :
    tinner ι (x₁ ⊗ₜ y₁) (x₂ ⊗ₜ y₂) = ⟪y₁, ι ⟪x₁, x₂⟫_[A] y₂⟫_[B] := by
  simp [tinner, innerLeft, innerAux]

@[simp] lemma tinner_add_right (z w w' : E ⊗[ℂ] F) :
    tinner ι z (w + w') = tinner ι z w + tinner ι z w' := map_add _ _ _

@[simp] lemma tinner_add_left (z z' w : E ⊗[ℂ] F) :
    tinner ι (z + z') w = tinner ι z w + tinner ι z' w := by simp [tinner]

lemma tinner_sub_right (z w w' : E ⊗[ℂ] F) :
    tinner ι z (w - w') = tinner ι z w - tinner ι z w' := map_sub _ _ _

lemma tinner_sub_left (z z' w : E ⊗[ℂ] F) :
    tinner ι (z - z') w = tinner ι z w - tinner ι z' w := by simp [tinner]

@[simp] lemma tinner_zero_left (w : E ⊗[ℂ] F) : tinner ι 0 w = 0 := by simp [tinner]

@[simp] lemma tinner_smul_right (z w : E ⊗[ℂ] F) (c : ℂ) :
    tinner ι z (c • w) = c • tinner ι z w := map_smul _ _ _

lemma tinner_smul_left (z w : E ⊗[ℂ] F) (c : ℂ) :
    tinner ι (c • z) w = star c • tinner ι z w := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.smul_tmul']
    simp [tinner, innerLeft, innerAux_smul]
  | add z z' hz hz' => simp [smul_add, hz, hz']

/-- Hermitian symmetry of the form. -/
lemma star_tinner (z w : E ⊗[ℂ] F) : star (tinner ι z w) = tinner ι w z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp [hz, hz']
  | tmul x₁ y₁ =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp [hw, hw']
    | tmul x₂ y₂ =>
      rw [tinner_tmul, tinner_tmul, star_hinner, Adjointable.hinner_adjoint, ← star_hinner x₁ x₂,
        map_star]
      rfl

/-- The right action of `b ∈ B` on `E ⊗[ℂ] F`: `(x ⊗ y) b = x ⊗ (y b)`. -/
def rightAct (b : B) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F := TensorProduct.map LinearMap.id (rightMul B F b)

@[simp] lemma rightAct_tmul (b : B) (x : E) (y : F) : rightAct b (x ⊗ₜ y) = x ⊗ₜ (y <• b) := rfl

lemma tinner_rightAct (z w : E ⊗[ℂ] F) (b : B) :
    tinner ι z (rightAct b w) = tinner ι z w * b := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp [hw, hw', add_mul]
  | tmul x₂ y₂ =>
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [tinner_add_left, tinner_add_left, hz, hz', add_mul]
    | tmul x₁ y₁ => simp [Adjointable.map_smul_op]

lemma tinner_rightAct_left (z w : E ⊗[ℂ] F) (b : B) :
    tinner ι (rightAct b z) w = star b * tinner ι z w := by
  rw [← star_tinner, tinner_rightAct, star_mul, star_tinner]

lemma tinner_sum_left {κ : Type*} (s : Finset κ) (f : κ → E ⊗[ℂ] F) (w : E ⊗[ℂ] F) :
    tinner ι (∑ k ∈ s, f k) w = ∑ k ∈ s, tinner ι (f k) w := by
  simp [tinner, map_sum, LinearMap.sum_apply]

lemma tinner_sum_right {κ : Type*} (s : Finset κ) (z : E ⊗[ℂ] F) (f : κ → E ⊗[ℂ] F) :
    tinner ι z (∑ k ∈ s, f k) = ∑ k ∈ s, tinner ι z (f k) := map_sum _ _ _

/-- Every element of `E ⊗[ℂ] F` is a finite sum of simple tensors. -/
lemma exists_sum_tmul (z : E ⊗[ℂ] F) :
    ∃ (κ : Type) (_ : Fintype κ) (x : κ → E) (y : κ → F), z = ∑ k, x k ⊗ₜ[ℂ] y k := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact ⟨Unit, inferInstance, fun _ => x, fun _ => y, by simp⟩
  | add z w hz hw =>
    obtain ⟨κ, _, x, y, rfl⟩ := hz
    obtain ⟨κ', _, x', y', rfl⟩ := hw
    exact ⟨κ ⊕ κ', inferInstance, Sum.elim x x', Sum.elim y y', by simp [Fintype.sum_sum_type]⟩

lemma hinner_map_sum {κ : Type*} (s : Finset κ) (c : κ → A) (y₁ y₂ : F) :
    ⟪y₁, ι (∑ k ∈ s, c k) y₂⟫_[B] = ∑ k ∈ s, ⟪y₁, ι (c k) y₂⟫_[B] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, map_add, ← ih]; simp

/-- Lance, Prop. 4.5 (vault `lance_interior_tensor_inner_product`): the form is positive
semidefinite. By Lance's Lemma 4.2 (`exists_gram_eq_star_mul_self`) the Gram matrix factors as
`⟨xᵢ, xⱼ⟩ = Σₖ wₖᵢ⋆ wₖⱼ`, so `⟨z, z⟩ = Σₖ ⟨vₖ, vₖ⟩` with `vₖ = Σᵢ ι(wₖᵢ) yᵢ`. -/
lemma tinner_self_nonneg (z : E ⊗[ℂ] F) : 0 ≤ tinner ι z z := by
  classical
  obtain ⟨κ, _, x, y, rfl⟩ := exists_sum_tmul z
  obtain ⟨w, hw⟩ := exists_gram_eq_star_mul_self (A := A) x
  have key : tinner ι (∑ i, x i ⊗ₜ[ℂ] y i) (∑ j, x j ⊗ₜ[ℂ] y j) =
      ∑ k, ⟪∑ i, ι (w k i) (y i), ∑ j, ι (w k j) (y j)⟫_[B] := by
    have L : tinner ι (∑ i, x i ⊗ₜ[ℂ] y i) (∑ j, x j ⊗ₜ[ℂ] y j) =
        ∑ i, ∑ j, ∑ k, ⟪ι (w k i) (y i), ι (w k j) (y j)⟫_[B] := by
      simp_rw [tinner_sum_left, tinner_sum_right, tinner_tmul, hw, hinner_map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_star, Adjointable.hinner_adjoint]
      rfl
    rw [L]
    simp_rw [hinner_sum_left, hinner_sum_right]
    calc ∑ i, ∑ j, ∑ k, ⟪ι (w k i) (y i), ι (w k j) (y j)⟫_[B]
        = ∑ i, ∑ k, ∑ j, ⟪ι (w k i) (y i), ι (w k j) (y j)⟫_[B] :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ⟪ι (w k i) (y i), ι (w k j) (y j)⟫_[B] := Finset.sum_comm
  rw [key]
  exact Finset.sum_nonneg fun k _ => hinner_self_nonneg _

/-- Lance, Prop. 4.5 / Cauchy–Schwarz: a null vector is orthogonal to everything. With
`c = ⟨z, w⟩` and `b = -t c`, positivity of `⟨z b + w, z b + w⟩` gives
`2t c⋆c ≤ t² c⋆ ⟨z, z⟩ c` for all real `t`, hence `c⋆ c = 0`. -/
lemma tinner_eq_zero_of_null {z w : E ⊗[ℂ] F} (hw : tinner ι w w = 0) : tinner ι z w = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = tinner ι z w := ⟨_, rfl⟩
  have hc' : tinner ι w z = star c := by rw [hc, star_tinner]
  rw [← hc]
  obtain ⟨P, hP⟩ : ∃ P, P = star c * (tinner ι z z * c) := ⟨_, rfl⟩
  have key : ∀ t : ℝ, (2 * t) • (star c * c) ≤ t ^ 2 • P := by
    intro t
    have h := tinner_self_nonneg ι (rightAct (-(t • c)) z + w)
    rw [tinner_add_left, tinner_add_right, tinner_add_right, hw, add_zero, tinner_rightAct,
      tinner_rightAct_left, tinner_rightAct, tinner_rightAct_left, ← hc, hc'] at h
    rw [← sub_nonneg]
    have e : t ^ 2 • P - (2 * t) • (star c * c) =
        star (-(t • c)) * tinner ι z z * -(t • c) + star (-(t • c)) * c + star c * -(t • c) := by
      rw [hP, star_neg, star_smul, star_trivial t]
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
    rw [e]
    exact h
  have hnn : 0 ≤ star c * c := star_mul_self_nonneg c
  have hle : ∀ ε : ℝ, 0 < ε → ‖star c * c‖ ≤ ε := by
    intro ε hε
    have ht : 0 < ε / (‖P‖ + 1) := by positivity
    have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg (key (ε / (‖P‖ + 1)))
      (smul_nonneg (by positivity) hnn)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at h1
    have h2 : 2 * ‖star c * c‖ ≤ ε / (‖P‖ + 1) * ‖P‖ := by
      have h3 : ε / (‖P‖ + 1) * (2 * ‖star c * c‖) ≤ ε / (‖P‖ + 1) * (ε / (‖P‖ + 1) * ‖P‖) := by
        nlinarith [h1]
      exact le_of_mul_le_mul_left h3 ht
    have h4 : ε / (‖P‖ + 1) * ‖P‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg P]
    nlinarith [norm_nonneg (star c * c)]
  have h0 : ‖star c * c‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hle ε hε) (norm_nonneg _)
  exact star_mul_self_eq_zero.mp (norm_eq_zero.mp h0)

/-! ### Step 2: the null space and the algebraic interior tensor product `E ⊗_A F` -/

variable (E) in
/-- The null space `N = {z | ⟨z, z⟩ = 0}` of the form. -/
def nullSpace : Submodule ℂ (E ⊗[ℂ] F) where
  carrier := {z | tinner ι z z = 0}
  zero_mem' := by simp
  add_mem' {z w} hz hw := by
    simp only [Set.mem_ofPred_eq] at *
    simp only [tinner_add_left, tinner_add_right, hz, hw, tinner_eq_zero_of_null ι hz,
      tinner_eq_zero_of_null ι hw, add_zero]
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq] at *
    rw [tinner_smul_left, tinner_smul_right, hz]; simp

lemma mem_nullSpace {z : E ⊗[ℂ] F} : z ∈ nullSpace E ι ↔ tinner ι z z = 0 := Iff.rfl

/-- The form descends to the quotient by `N`. -/
lemma tinner_congr {z z' w w' : E ⊗[ℂ] F} (hz : z - z' ∈ nullSpace E ι)
    (hw : w - w' ∈ nullSpace E ι) : tinner ι z w = tinner ι z' w' := by
  have h1 : tinner ι z w - tinner ι z w' = 0 := by
    rw [← tinner_sub_right]; exact tinner_eq_zero_of_null ι hw
  have h2 : tinner ι z w' - tinner ι z' w' = 0 := by
    rw [← tinner_sub_left, ← star_tinner, tinner_eq_zero_of_null ι hz, star_zero]
  calc tinner ι z w = tinner ι z w' := sub_eq_zero.mp h1
    _ = tinner ι z' w' := sub_eq_zero.mp h2

lemma nullSpace_le_comap_rightAct (b : B) :
    nullSpace E ι ≤ (nullSpace E ι).comap (rightAct (E := E) b) := by
  intro z hz
  simp only [Submodule.mem_comap, mem_nullSpace] at *
  rw [tinner_rightAct, tinner_rightAct_left, hz]; simp

variable (E) in
/-- Lance's algebraic interior tensor product `E ⊗_A F = (E ⊗[ℂ] F) / N`. -/
def Alg : Type _ := (E ⊗[ℂ] F) ⧸ nullSpace E ι

instance : AddCommGroup (Alg E ι) := inferInstanceAs (AddCommGroup ((E ⊗[ℂ] F) ⧸ nullSpace E ι))
instance : Module ℂ (Alg E ι) := inferInstanceAs (Module ℂ ((E ⊗[ℂ] F) ⧸ nullSpace E ι))

variable (E) in
/-- The class of `z ∈ E ⊗[ℂ] F` in `E ⊗_A F`. -/
def Alg.mk : E ⊗[ℂ] F →ₗ[ℂ] Alg E ι := (nullSpace E ι).mkQ

lemma Alg.induction_on {P : Alg E ι → Prop} (q : Alg E ι) (h : ∀ z, P (Alg.mk E ι z)) : P q :=
  Submodule.Quotient.induction_on _ q h

variable (E) in
/-- An operator on `E ⊗[ℂ] F` preserving `N`, as an operator on `E ⊗_A F`. -/
def Alg.map (T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) (hN : nullSpace E ι ≤ (nullSpace E ι).comap T) :
    Alg E ι →ₗ[ℂ] Alg E ι :=
  (nullSpace E ι).mapQ (nullSpace E ι) T hN

@[simp] lemma Alg.map_mk (T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
    (hN : nullSpace E ι ≤ (nullSpace E ι).comap T) (z : E ⊗[ℂ] F) :
    Alg.map E ι T hN (Alg.mk E ι z) = Alg.mk E ι (T z) := rfl

/-- The right `B`-action on `E ⊗_A F`. -/
instance : SMul Bᵐᵒᵖ (Alg E ι) where
  smul b := (nullSpace E ι).mapQ (nullSpace E ι) (rightAct b.unop) (nullSpace_le_comap_rightAct ι _)

lemma Alg.smul_mk (b : B) (z : E ⊗[ℂ] F) : Alg.mk E ι z <• b = Alg.mk E ι (rightAct b z) := rfl

/-- The `B`-valued inner product on `E ⊗_A F` (Lance, Prop. 4.5). -/
def Alg.innerB (p q : Alg E ι) : B :=
  Quotient.lift₂ (s₁ := (nullSpace E ι).quotientRel) (s₂ := (nullSpace E ι).quotientRel)
    (tinner ι) (fun _ _ _ _ hz hw => tinner_congr ι
      ((Submodule.quotientRel_def _).mp hz) ((Submodule.quotientRel_def _).mp hw)) p q

@[simp] lemma Alg.innerB_mk (z w : E ⊗[ℂ] F) :
    Alg.innerB ι (Alg.mk E ι z) (Alg.mk E ι w) = tinner ι z w := rfl

instance : Inner Bᵐᵒᵖ (Alg E ι) := ⟨fun p q => op (Alg.innerB ι p q)⟩

instance : Norm (Alg E ι) := ⟨fun q => √‖inner Bᵐᵒᵖ q q‖⟩

lemma Alg.inner_mk (z w : E ⊗[ℂ] F) :
    inner Bᵐᵒᵖ (Alg.mk E ι z) (Alg.mk E ι w) = op (tinner ι z w) := rfl

/-- `E ⊗_A F` is an inner-product `B`-module (Lance, Prop. 4.5). -/
instance instCStarModuleAlg : CStarModule Bᵐᵒᵖ (Alg E ι) where
  inner_add_right {p q r} := by
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    induction r using Alg.induction_on with | _ v => ?_
    rw [← map_add, Alg.inner_mk, Alg.inner_mk, Alg.inner_mk, tinner_add_right, op_add]
  inner_self_nonneg {p} := by
    induction p using Alg.induction_on with | _ z => ?_
    rw [Alg.inner_mk, MulOpposite.op_nonneg]; exact tinner_self_nonneg ι z
  inner_self {p} := by
    induction p using Alg.induction_on with | _ z => ?_
    rw [Alg.inner_mk, op_eq_zero_iff, ← mem_nullSpace]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  inner_op_smul_right {b p q} := by
    induction b using MulOpposite.rec' with | _ b => ?_
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    change inner Bᵐᵒᵖ (Alg.mk E ι z) (Alg.mk E ι w <• b) = _
    rw [Alg.smul_mk, Alg.inner_mk, Alg.inner_mk, tinner_rightAct, op_mul]
  inner_smul_right_complex {c p q} := by
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    rw [← map_smul, Alg.inner_mk, Alg.inner_mk, tinner_smul_right, op_smul]
  star_inner p q := by
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    rw [Alg.inner_mk, Alg.inner_mk, ← op_star, star_tinner]
  norm_eq_sqrt_norm_inner_self _ := rfl

instance : NormedAddCommGroup (Alg E ι) :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore Bᵐᵒᵖ)

instance : NormedSpace ℂ (Alg E ι) := .ofCore (CStarModule.normedSpaceCore Bᵐᵒᵖ)

lemma Alg.norm_mk (z : E ⊗[ℂ] F) : ‖Alg.mk E ι z‖ = √‖tinner ι z z‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ), Alg.inner_mk, norm_op]

/-! ### Step 3: the completion `E ⊗_ι F` -/

end InteriorTensor

open InteriorTensor in
/-- Lance's **interior tensor product** `E ⊗_ι F`: the completion of `E ⊗_A F`. -/
def InteriorTensor {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Grading A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
    (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
    [GradedHilbertModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
    [GradedHilbertModule B F] (ι : A →⋆ᵍ 𝓛[B](F)) : Type _ :=
  Completion (Alg E ι)

/-- `E ⊗_[ι] F`: the interior tensor product `E ⊗_ι F` (vault notation). The vault's `E ⊗_ψ B`
for a graded ⋆-homomorphism `ψ : A → B` is `E ⊗_[leftMulHom.comp ψ] B`. -/
scoped notation:100 E:100 " ⊗_[" ι "] " F:101 => InteriorTensor E F ι

namespace InteriorTensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

instance : NormedAddCommGroup (E ⊗_[ι] F) :=
  inferInstanceAs (NormedAddCommGroup (Completion (Alg E ι)))
instance : NormedSpace ℂ (E ⊗_[ι] F) :=
  inferInstanceAs (NormedSpace ℂ (Completion (Alg E ι)))
instance : CompleteSpace (E ⊗_[ι] F) :=
  inferInstanceAs (CompleteSpace (Completion (Alg E ι)))

/-- The right action on `E ⊗_A F` is bounded, `‖q b‖ ≤ ‖q‖ ‖b‖`, hence uniformly continuous. -/
instance : UniformContinuousConstSMul Bᵐᵒᵖ (Alg E ι) where
  uniformContinuous_const_smul b := by
    induction b using MulOpposite.rec' with | _ b => ?_
    let f : Alg E ι →+ Alg E ι :=
      { toFun := fun q => q <• b
        map_zero' := zero_smul_op (A := B) b
        map_add' := fun q q' => smul_op_add q q' b }
    exact AddMonoidHomClass.uniformContinuous_of_bound f ‖b‖ fun q => by
      rw [mul_comm]; exact norm_smul_op_le (A := B) q b

/-- The right `B`-action, extended by continuity (`Completion.map`). -/
instance : SMul Bᵐᵒᵖ (E ⊗_[ι] F) :=
  inferInstanceAs (SMul Bᵐᵒᵖ (Completion (Alg E ι)))

/-- The `B`-valued inner product, extended by continuity: Mathlib's `Completion.toInner`, the
extension of `inner` along the dense embedding `Alg × Alg → Completion × Completion`. -/
instance : Inner Bᵐᵒᵖ (E ⊗_[ι] F) :=
  inferInstanceAs (Inner Bᵐᵒᵖ (Completion (Alg E ι)))

instance : UniformContinuousConstSMul Bᵐᵒᵖ (E ⊗_[ι] F) :=
  inferInstanceAs (UniformContinuousConstSMul Bᵐᵒᵖ (Completion (Alg E ι)))

/-- The inclusion `E ⊗_A F → E ⊗_ι F`. -/
def toCompl : Alg E ι →L[ℂ] E ⊗_[ι] F := Completion.toComplL

@[simp] lemma toCompl_apply (q : Alg E ι) : toCompl ι q = (q : Completion (Alg E ι)) := rfl

lemma denseRange_toCompl : DenseRange (toCompl ι : Alg E ι →L[ℂ] E ⊗_[ι] F) :=
  Completion.denseRange_coe

lemma isUniformInducing_toCompl : IsUniformInducing (toCompl ι : Alg E ι →L[ℂ] E ⊗_[ι] F) :=
  Completion.isUniformInducing_coe _

@[simp] lemma norm_toCompl (q : Alg E ι) : ‖toCompl ι q‖ = ‖q‖ := Completion.norm_coe q

lemma toCompl_smul_op (q : Alg E ι) (b : B) : toCompl ι (q <• b) = toCompl ι q <• b :=
  Completion.coe_smul (MulOpposite.op b) q

lemma inner_toCompl (p q : Alg E ι) :
    inner Bᵐᵒᵖ (toCompl ι p) (toCompl ι q) = inner Bᵐᵒᵖ p q :=
  (Completion.isDenseInducing_coe.prodMap Completion.isDenseInducing_coe).extend_eq
    (CStarModule.continuous_inner : Continuous fun x : Alg E ι × Alg E ι => inner Bᵐᵒᵖ x.1 x.2)
    (p, q)

/-- The extended inner product is jointly continuous. -/
lemma continuous_inner : Continuous fun x : (E ⊗_[ι] F) × (E ⊗_[ι] F) => inner Bᵐᵒᵖ x.1 x.2 := by
  let inner' : Alg E ι →+ Alg E ι →+ Bᵐᵒᵖ :=
    { toFun := fun x =>
        { toFun := fun y => inner Bᵐᵒᵖ x y
          map_zero' := CStarModule.inner_zero_right (A := Bᵐᵒᵖ) (E := Alg E ι)
          map_add' := fun _ _ => CStarModule.inner_add_right (A := Bᵐᵒᵖ) (E := Alg E ι) }
      map_zero' := by ext y; exact CStarModule.inner_zero_left (A := Bᵐᵒᵖ) (E := Alg E ι)
      map_add' := fun x y => by
        ext z
        change inner Bᵐᵒᵖ (x + y) z = inner Bᵐᵒᵖ x z + inner Bᵐᵒᵖ y z
        exact CStarModule.inner_add_left (A := Bᵐᵒᵖ) (E := Alg E ι) }
  have : Continuous fun p : Alg E ι × Alg E ι => inner' p.1 p.2 := CStarModule.continuous_inner
  change Continuous (Function.uncurry (inner Bᵐᵒᵖ : Completion (Alg E ι) → _ → Bᵐᵒᵖ))
  rw [Completion.toInner, Inner.inner, Function.uncurry_curry _]
  change Continuous (((Completion.isDenseInducing_toCompl (Alg E ι)).prodMap
    (Completion.isDenseInducing_toCompl (Alg E ι))).extend fun p : Alg E ι × Alg E ι =>
      inner' p.1 p.2)
  exact (Completion.isDenseInducing_toCompl _).extend_Z_bilin
    (Completion.isDenseInducing_toCompl _) this

lemma continuous_inner' {α : Type*} [TopologicalSpace α] {f g : α → E ⊗_[ι] F}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => inner Bᵐᵒᵖ (f a) (g a) :=
  (continuous_inner ι).comp (hf.prodMk hg)

lemma continuous_smul_op (b : B) : Continuous fun u : E ⊗_[ι] F => u <• b :=
  continuous_const_smul (MulOpposite.op b)

/-- Induction principle for the completion: a closed property holding on `E ⊗_A F` holds
everywhere. -/
lemma induction_on {P : E ⊗_[ι] F → Prop} (u : E ⊗_[ι] F) (hP : IsClosed {u | P u})
    (h : ∀ q, P (toCompl ι q)) : P u :=
  Completion.induction_on u hP h

lemma induction_on₂ {P : E ⊗_[ι] F → E ⊗_[ι] F → Prop} (u v : E ⊗_[ι] F)
    (hP : IsClosed {x : (E ⊗_[ι] F) × (E ⊗_[ι] F) | P x.1 x.2})
    (h : ∀ p q, P (toCompl ι p) (toCompl ι q)) : P u v :=
  Completion.induction_on₂ u v hP h

/-- The class of `x ⊗ y` in `E ⊗_ι F`, written `x ⊗ y` in the vault. -/
def tmul (x : E) (y : F) : E ⊗_[ι] F :=
  ((Alg.mk E ι (x ⊗ₜ y) : Alg E ι) : Completion (Alg E ι))

lemma tmul_def (x : E) (y : F) : tmul ι x y = toCompl ι (Alg.mk E ι (x ⊗ₜ y)) := rfl

lemma norm_eq_sqrt_norm_inner (u : E ⊗_[ι] F) : ‖u‖ = √‖inner Bᵐᵒᵖ u u‖ := by
  induction u using induction_on ι with
  | hP =>
      exact isClosed_eq continuous_norm
          (continuous_inner' ι continuous_id continuous_id).norm.sqrt
  | h q => rw [norm_toCompl, inner_toCompl, CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ)]

/-- Lance (vault `lance_completion_of_inner_product_modules`): the completion of an
inner-product module is a Hilbert module, with the action and inner product extended by
continuity. Every axiom is reduced, by density and continuity, to the corresponding axiom on
`E ⊗_A F` (`instCStarModuleAlg`, which rests on Lance's Prop. 4.5). -/
instance instCStarModule : CStarModule Bᵐᵒᵖ (E ⊗_[ι] F) where
  inner_add_right {u v w} := by
    induction u, v using induction_on₂ ι with
    | hP =>
      exact isClosed_eq (continuous_inner' ι continuous_fst
            (continuous_snd.add continuous_const)) ((continuous_inner' ι continuous_fst
              continuous_snd).add (continuous_inner' ι continuous_fst continuous_const))
    | h p q => ?_
    induction w using induction_on ι with
    | hP =>
      exact isClosed_eq (continuous_inner' ι continuous_const
            (continuous_const.add continuous_id)) ((continuous_inner' ι continuous_const
              continuous_const).add (continuous_inner' ι continuous_const continuous_id))
    | h r => ?_
    rw [← map_add, inner_toCompl, inner_toCompl, inner_toCompl, CStarModule.inner_add_right]
  inner_self_nonneg {u} := by
    induction u using induction_on ι with
    | hP =>
      exact isClosed_le continuous_const (continuous_inner' ι continuous_id continuous_id)
    | h q => rw [inner_toCompl]; exact CStarModule.inner_self_nonneg
  inner_self {u} := by
    constructor
    · intro h
      have := norm_eq_sqrt_norm_inner ι u
      rw [h, norm_zero, Real.sqrt_zero] at this
      exact norm_eq_zero.mp this
    · rintro rfl
      rw [← map_zero (toCompl ι), inner_toCompl, CStarModule.inner_zero_left]
  inner_op_smul_right {b u v} := by
    induction b using MulOpposite.rec' with | _ b => ?_
    induction u, v using induction_on₂ ι with
    | hP =>
      exact isClosed_eq (continuous_inner' ι continuous_fst
            ((continuous_smul_op ι b).comp continuous_snd))
            ((continuous_inner' ι continuous_fst continuous_snd).const_mul _)
    | h p q => ?_
    rw [← toCompl_smul_op, inner_toCompl, inner_toCompl]
    exact CStarModule.inner_op_smul_right
  inner_smul_right_complex {c u v} := by
    induction u, v using induction_on₂ ι with
    | hP =>
      exact isClosed_eq (continuous_inner' ι continuous_fst
            (continuous_snd.const_smul c)) ((continuous_inner' ι continuous_fst
              continuous_snd).const_smul c)
    | h p q => ?_
    rw [← map_smul, inner_toCompl, inner_toCompl, CStarModule.inner_smul_right_complex]
  star_inner u v := by
    induction u, v using induction_on₂ ι with
    | hP =>
      exact isClosed_eq (continuous_inner' ι continuous_fst continuous_snd).star
            (continuous_inner' ι continuous_snd continuous_fst)
    | h p q => rw [inner_toCompl, inner_toCompl, CStarModule.star_inner]
  norm_eq_sqrt_norm_inner_self := norm_eq_sqrt_norm_inner ι

/-! ### Extending bounded operators from `E ⊗_A F` to the completion -/

/-- Extension of a bounded operator on `E ⊗_A F` to the completion `E ⊗_ι F`. -/
def extendCLM (T : Alg E ι →L[ℂ] Alg E ι) :
    E ⊗_[ι] F →L[ℂ] E ⊗_[ι] F :=
  ((Completion.toComplL : Alg E ι →L[ℂ] Completion _).comp T).extend Completion.toComplL

/-- An operator on `E ⊗[ℂ] F` preserving `N` and bounded for the seminorm `√‖⟨z, z⟩‖` (with the
bound passed as a proof), as an operator on `E ⊗_ι F`. -/
def descend (T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) (hN : nullSpace E ι ≤ (nullSpace E ι).comap T)
    (hbound : ∃ C, ∀ q : Alg E ι, ‖Alg.map E ι T hN q‖ ≤ C * ‖q‖) :
    E ⊗_[ι] F →L[ℂ] E ⊗_[ι] F :=
  extendCLM ι (LinearMap.mkContinuousOfExistsBound (Alg.map E ι T hN) hbound)

lemma extendCLM_toCompl (T : Alg E ι →L[ℂ] Alg E ι) (q : Alg E ι) :
    extendCLM ι T (toCompl ι q) = toCompl ι (T q) := by
  change ContinuousLinearMap.extend ((Completion.toComplL : Alg E ι →L[ℂ] Completion _).comp T)
    Completion.toComplL (Completion.toComplL q) = Completion.toComplL (T q)
  exact ContinuousLinearMap.extend_eq _ Completion.denseRange_coe
    (Completion.isUniformInducing_coe _) q

lemma descend_toCompl_mk (T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
    (hN : nullSpace E ι ≤ (nullSpace E ι).comap T)
    (hbound : ∃ C, ∀ q : Alg E ι, ‖Alg.map E ι T hN q‖ ≤ C * ‖q‖) (z : E ⊗[ℂ] F) :
    descend ι T hN hbound (toCompl ι (Alg.mk E ι z)) = toCompl ι (Alg.mk E ι (T z)) :=
  extendCLM_toCompl ι _ _

lemma hinner_toCompl_mk (z w : E ⊗[ℂ] F) :
    ⟪toCompl ι (Alg.mk E ι z), toCompl ι (Alg.mk E ι w)⟫_[B] = tinner ι z w := by
  rw [hinner, inner_toCompl]; rfl

lemma toCompl_mk_smul_op (z : E ⊗[ℂ] F) (b : B) :
    toCompl ι (Alg.mk E ι z) <• b = toCompl ι (Alg.mk E ι (rightAct b z)) := by
  rw [← toCompl_smul_op]; rfl

lemma continuous_hinner' {α : Type*} [TopologicalSpace α] {f g : α → E ⊗_[ι] F}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => ⟪f a, g a⟫_[B] :=
  continuous_unop.comp (continuous_inner' ι hf hg)

/-! ### The grading `γ(x ⊗ y) = γ_E x ⊗ γ_F y` -/

variable (A B) in
/-- `γ_E ⊗ γ_F` on `E ⊗[ℂ] F`. -/
def gradingTensor : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F :=
  TensorProduct.map (gradingOp A : E →ₗ[ℂ] E) (gradingOp B : F →ₗ[ℂ] F)

@[simp] lemma gradingTensor_tmul (x : E) (y : F) :
    gradingTensor A B (x ⊗ₜ[ℂ] y) = gradingOp A x ⊗ₜ[ℂ] gradingOp B y := rfl

/-- `⟨γ z, γ w⟩ = ε_B ⟨z, w⟩` for `γ = γ_E ⊗ γ_F`. -/
lemma tinner_gradingTensor (z w : E ⊗[ℂ] F) :
    tinner ι (gradingTensor A B z) (gradingTensor A B w) = grading (tinner ι z w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, tinner_add_left, hz, hz']
  | tmul x₁ y₁ =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, tinner_add_right, hw, hw']
    | tmul x₂ y₂ =>
      rw [gradingTensor_tmul, gradingTensor_tmul, tinner_tmul, tinner_tmul,
        GradedHilbertModule.hinner_gradingOp, GradedHom.map_grading, grading_adjointable_apply,
        GradedHilbertModule.gradingOp_gradingOp, GradedHilbertModule.hinner_gradingOp]

lemma gradingTensor_gradingTensor (z : E ⊗[ℂ] F) :
    gradingTensor A B (gradingTensor A B z) = z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  | tmul x y => simp

lemma gradingTensor_rightAct (b : B) (z : E ⊗[ℂ] F) :
    gradingTensor A B (rightAct b z) = rightAct (grading b) (gradingTensor A B z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, map_add, map_add, hz, hz']
  | tmul x y => simp [GradedHilbertModule.gradingOp_smul_op]

/-- Vault `graded_interior_tensor_product_structure` (1): `γ_E ⊗ γ_F` preserves `N`. -/
lemma nullSpace_le_comap_gradingTensor :
    nullSpace E ι ≤ (nullSpace E ι).comap (gradingTensor A B (E := E) (F := F)) := by
  intro z hz
  rw [Submodule.mem_comap, mem_nullSpace, tinner_gradingTensor, (mem_nullSpace ι).mp hz, map_zero]

/-- Vault `graded_interior_tensor_product_structure` (1): `γ_E ⊗ γ_F` is isometric. -/
lemma gradingTensor_bounded : ∃ C, ∀ q : Alg E ι,
    ‖Alg.map E ι (gradingTensor A B) (nullSpace_le_comap_gradingTensor ι) q‖ ≤
      C * ‖q‖ := by
  refine ⟨1, fun q => ?_⟩
  induction q using Alg.induction_on with | _ z => ?_
  rw [Alg.map_mk, Alg.norm_mk, Alg.norm_mk, tinner_gradingTensor, norm_grading, one_mul]

/-- The grading operator `γ_E ⊗ γ_F` of `E ⊗_ι F` as a bounded operator. -/
def gradingCLM : E ⊗_[ι] F →L[ℂ] E ⊗_[ι] F :=
  descend ι (gradingTensor A B (E := E)) (nullSpace_le_comap_gradingTensor ι)
    (gradingTensor_bounded ι)

lemma gradingCLM_toCompl_mk (z : E ⊗[ℂ] F) :
    gradingCLM ι (toCompl ι (Alg.mk E ι z)) = toCompl ι (Alg.mk E ι (gradingTensor A B z)) :=
  descend_toCompl_mk ι _ _ _ z

/-- The graded Hilbert `B`-module `E ⊗_ι F`, with `γ(x ⊗ y) = γ_E x ⊗ γ_F y` (vault
`graded_interior_tensor_product`; that this is a grading is
`graded_interior_tensor_product_structure` (1)). The three axioms hold on the image of
`E ⊗[ℂ] F` and extend by continuity. -/
instance instGradedHilbertModule : GradedHilbertModule B (E ⊗_[ι] F) where
  gradingOp := (gradingCLM ι).toLinearMap
  gradingOp_gradingOp e := by
    change gradingCLM ι (gradingCLM ι e) = e
    induction e using induction_on ι with
    | hP =>
      exact isClosed_eq ((gradingCLM ι).continuous.comp (gradingCLM ι).continuous) continuous_id
    | h q =>
      induction q using Alg.induction_on with | _ z => ?_
      rw [gradingCLM_toCompl_mk, gradingCLM_toCompl_mk, gradingTensor_gradingTensor]
  gradingOp_smul_op e b := by
    change gradingCLM ι (e <• b) = gradingCLM ι e <• grading b
    induction e using induction_on ι with
    | hP =>
      exact isClosed_eq ((gradingCLM ι).continuous.comp (continuous_smul_op ι b))
        ((continuous_smul_op ι _).comp (gradingCLM ι).continuous)
    | h q =>
      induction q using Alg.induction_on with | _ z => ?_
      rw [toCompl_mk_smul_op, gradingCLM_toCompl_mk, gradingCLM_toCompl_mk, toCompl_mk_smul_op,
        gradingTensor_rightAct]
  hinner_gradingOp e f := by
    change ⟪gradingCLM ι e, gradingCLM ι f⟫_[B] = grading ⟪e, f⟫_[B]
    induction e, f using induction_on₂ ι with
    | hP =>
      exact isClosed_eq
        (continuous_hinner' ι ((gradingCLM ι).continuous.comp continuous_fst)
          ((gradingCLM ι).continuous.comp continuous_snd))
        (continuous_grading.comp (continuous_hinner' ι continuous_fst continuous_snd))
    | h p q =>
      induction p using Alg.induction_on with | _ z => ?_
      induction q using Alg.induction_on with | _ w => ?_
      rw [gradingCLM_toCompl_mk, gradingCLM_toCompl_mk, hinner_toCompl_mk, hinner_toCompl_mk,
        tinner_gradingTensor]

lemma gradingOp_eq_gradingCLM (u : E ⊗_[ι] F) : gradingOp B u = gradingCLM ι u := rfl

/-! ### `T ⊗ 1` -/

/-- `T ⊗ id` on `E ⊗[ℂ] F`. -/
local notation "τ[" T "]" =>
  TensorProduct.map (Adjointable.toLinearMap T) (LinearMap.id : F →ₗ[ℂ] F)

omit [CompleteSpace E] [CompleteSpace F] in
lemma tmap_tmul (T : 𝓛[A](E)) (x : E) (y : F) : τ[T] (x ⊗ₜ[ℂ] y) = T x ⊗ₜ[ℂ] y := rfl

/-- `⟨(T ⊗ 1) z, w⟩ = ⟨z, (T⋆ ⊗ 1) w⟩` on `E ⊗[ℂ] F`. -/
lemma tinner_map_left (T : 𝓛[A](E)) (z w : E ⊗[ℂ] F) :
    tinner ι (τ[T] z) w = tinner ι z (τ[star T] w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, tinner_add_left, hz, hz']
  | tmul x₁ y₁ =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, tinner_add_right, hw, hw']
    | tmul x₂ y₂ =>
      rw [tmap_tmul, tmap_tmul, tinner_tmul, tinner_tmul, Adjointable.hinner_adjoint]
      rfl

lemma tmap_smul (c : ℂ) (T : 𝓛[A](E)) (z : E ⊗[ℂ] F) : τ[c • T] z = c • τ[T] z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
  | tmul x y => exact (TensorProduct.smul_tmul' c (T x) y).symm

lemma tmap_zero (z : E ⊗[ℂ] F) : τ[(0 : 𝓛[A](E))] z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hz, hz', add_zero]
  | tmul x y => exact TensorProduct.zero_tmul _ _

lemma tmap_add (S T : 𝓛[A](E)) (z : E ⊗[ℂ] F) : τ[S + T] z = τ[S] z + τ[T] z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']; abel
  | tmul x y => exact TensorProduct.add_tmul (S x) (T x) y

lemma tmap_mul (S T : 𝓛[A](E)) (z : E ⊗[ℂ] F) : τ[S * T] z = τ[S] (τ[T] z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y => rfl

lemma tmap_grading (T : 𝓛[A](E)) (z : E ⊗[ℂ] F) :
    τ[grading T] z = gradingTensor A B (τ[T] (gradingTensor A B z)) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [gradingTensor_tmul, tmap_tmul, tmap_tmul, gradingTensor_tmul,
      GradedHilbertModule.gradingOp_gradingOp, grading_adjointable_apply]

/-- Lance (4.6), in the form `⟨(T ⊗ 1) z, (T ⊗ 1) z⟩ + ⟨(S ⊗ 1) z, (S ⊗ 1) z⟩ = ‖T‖² ⟨z, z⟩`
with `S⋆ S = ‖T‖² - T⋆ T` in the C⋆-algebra `𝓛_A(E)`. -/
lemma exists_tinner_map_add (T : 𝓛[A](E)) : ∃ S : 𝓛[A](E), ∀ z : E ⊗[ℂ] F,
    tinner ι (τ[T] z) (τ[T] z) + tinner ι (τ[S] z) (τ[S] z) =
      ((‖T‖ ^ 2 : ℝ) : ℂ) • tinner ι z z := by
  let _ := CStarAlgebra.spectralOrder 𝓛[A](E)
  let _ := CStarAlgebra.spectralOrderedRing 𝓛[A](E)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq T))
  refine ⟨S, fun z => ?_⟩
  have hop : star T * T + star S * S = ((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : 𝓛[A](E)) := by
    rw [← hS, add_sub_cancel, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have hz : τ[star T * T + star S * S] z = ((‖T‖ ^ 2 : ℝ) : ℂ) • z := by
    rw [hop]
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, hz, hz', smul_add]
    | tmul x y => exact (TensorProduct.smul_tmul' _ x y).symm
  rw [tinner_map_left, tinner_map_left, ← tinner_add_right, ← tmap_mul, ← tmap_mul, ← tmap_add,
    hz, tinner_smul_right]

/-- Lance (4.6) (vault `lance_tensor_one_homomorphism`): `T ⊗ id` preserves `N`. -/
lemma nullSpace_le_comap_map (T : 𝓛[A](E)) :
    nullSpace E ι ≤ (nullSpace E ι).comap (TensorProduct.map T.toLinearMap (LinearMap.id : F →ₗ[ℂ] F)) := by
  intro z hz
  obtain ⟨S, hS⟩ := exists_tinner_map_add ι T
  have h := hS z
  rw [(mem_nullSpace ι).mp hz, smul_zero] at h
  rw [Submodule.mem_comap, mem_nullSpace]
  refine le_antisymm ?_ (tinner_self_nonneg ι _)
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_nonpos.mpr (tinner_self_nonneg ι _)

/-- Lance (4.6): `‖Σ T xᵢ ⊗ yᵢ‖ ≤ ‖T‖ ‖Σ xᵢ ⊗ yᵢ‖`. -/
lemma map_bounded (T : 𝓛[A](E)) : ∃ C, ∀ q : Alg E ι,
    ‖Alg.map E ι _ (nullSpace_le_comap_map ι T) q‖ ≤ C * ‖q‖ := by
  obtain ⟨S, hS⟩ := exists_tinner_map_add ι T
  refine ⟨‖T‖, fun q => ?_⟩
  induction q using Alg.induction_on with | _ z => ?_
  rw [Alg.map_mk, Alg.norm_mk, Alg.norm_mk]
  have h1 : ‖tinner ι (τ[T] z) (τ[T] z)‖ ≤ ‖T‖ ^ 2 * ‖tinner ι z z‖ := by
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (le_add_of_nonneg_right (a := tinner ι (τ[T] z) (τ[T] z)) (tinner_self_nonneg ι (τ[S] z)))
      (tinner_self_nonneg ι _)
    rwa [hS z, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
  calc √‖tinner ι (τ[T] z) (τ[T] z)‖ ≤ √(‖T‖ ^ 2 * ‖tinner ι z z‖) := Real.sqrt_le_sqrt h1
    _ = ‖T‖ * √‖tinner ι z z‖ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `T ⊗ 1` on `E ⊗_ι F` as a bounded operator, `x ⊗ y ↦ T x ⊗ y`. -/
def tensorOneCLM (T : 𝓛[A](E)) : E ⊗_[ι] F →L[ℂ] E ⊗_[ι] F :=
  descend ι _ (nullSpace_le_comap_map ι T) (map_bounded ι T)

lemma tensorOneCLM_toCompl_mk (T : 𝓛[A](E)) (z : E ⊗[ℂ] F) :
    tensorOneCLM ι T (toCompl ι (Alg.mk E ι z)) = toCompl ι (Alg.mk E ι (τ[T] z)) :=
  descend_toCompl_mk ι _ _ _ z

/-- Lance: `T ⊗ 1` is adjointable, with adjoint `T⋆ ⊗ 1`. -/
lemma tensorOneCLM_adjoint (T : 𝓛[A](E)) (u v : E ⊗_[ι] F) :
    ⟪tensorOneCLM ι T u, v⟫_[B] = ⟪u, tensorOneCLM ι (star T) v⟫_[B] := by
  induction u, v using induction_on₂ ι with
  | hP =>
    exact isClosed_eq
      (continuous_hinner' ι ((tensorOneCLM ι T).continuous.comp continuous_fst) continuous_snd)
      (continuous_hinner' ι continuous_fst
        ((tensorOneCLM ι (star T)).continuous.comp continuous_snd))
  | h p q =>
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    rw [tensorOneCLM_toCompl_mk, tensorOneCLM_toCompl_mk, hinner_toCompl_mk, hinner_toCompl_mk,
      tinner_map_left]

/-- `T ⊗ 1 ∈ 𝓛_B(E ⊗_ι F)` (Lance's `ι_*(T)`, vault `T ⊗ 1`). -/
def tensorOne (T : 𝓛[A](E)) : 𝓛[B](E ⊗_[ι] F) :=
  ⟨tensorOneCLM ι T, tensorOneCLM ι (star T), tensorOneCLM_adjoint ι T⟩

lemma tensorOne_toCompl_mk (T : 𝓛[A](E)) (z : E ⊗[ℂ] F) :
    tensorOne ι T (toCompl ι (Alg.mk E ι z)) =
      toCompl ι (Alg.mk E ι (TensorProduct.map T.toLinearMap LinearMap.id z)) :=
  descend_toCompl_mk ι _ _ _ z

/-- Adjointable operators on `E ⊗_ι F` that agree on the image of `E ⊗[ℂ] F` are equal. -/
lemma adjointable_ext {S T : 𝓛[B](E ⊗_[ι] F)}
    (h : ∀ z, S (toCompl ι (Alg.mk E ι z)) = T (toCompl ι (Alg.mk E ι z))) : S = T :=
  Adjointable.ext fun u => by
    induction u using induction_on ι with
    | hP => exact isClosed_eq S.continuous T.continuous
    | h q => induction q using Alg.induction_on with | _ z => exact h z

/-- Vault `graded_interior_tensor_product_structure` (2) / Lance: `T ↦ T ⊗ 1` is a graded
⋆-homomorphism `𝓛_A(E) → 𝓛_B(E ⊗_ι F)`. -/
def tensorOneHom : 𝓛[A](E) →⋆ᵍ 𝓛[B](E ⊗_[ι] F) where
  toFun := tensorOne ι
  map_smul' c T := adjointable_ext ι fun z => by
    change tensorOne ι (c • T) _ = c • tensorOne ι T _
    rw [tensorOne_toCompl_mk, tensorOne_toCompl_mk, tmap_smul, map_smul, map_smul]
  map_zero' := adjointable_ext ι fun z => by
    change tensorOne ι 0 _ = 0
    rw [tensorOne_toCompl_mk, tmap_zero, map_zero, map_zero]
  map_add' S T := adjointable_ext ι fun z => by
    change tensorOne ι (S + T) _ = tensorOne ι S _ + tensorOne ι T _
    rw [tensorOne_toCompl_mk, tensorOne_toCompl_mk, tensorOne_toCompl_mk, tmap_add, map_add,
      map_add]
  map_mul' S T := adjointable_ext ι fun z => by
    change tensorOne ι (S * T) _ = tensorOne ι S (tensorOne ι T _)
    rw [tensorOne_toCompl_mk, tensorOne_toCompl_mk, tensorOne_toCompl_mk, tmap_mul]
  map_star' T := Adjointable.ext fun _ => rfl
  map_grading' T := adjointable_ext ι fun z => by
    change tensorOne ι (grading T) _ = gradingCLM ι (tensorOne ι T (gradingCLM ι _))
    rw [tensorOne_toCompl_mk ι, gradingCLM_toCompl_mk ι, tensorOne_toCompl_mk ι,
      gradingCLM_toCompl_mk ι, tmap_grading (B := B)]

@[simp] lemma tensorOneHom_apply (T : 𝓛[A](E)) : tensorOneHom ι T = tensorOne ι T := rfl

/-- `1 ⊗ 1 = 1`: the homomorphism `T ↦ T ⊗ 1` is unital (vault `lance_tensor_one_homomorphism`
and `graded_interior_tensor_product_structure`, item 2). -/
theorem tensorOne_one : tensorOne ι (1 : 𝓛[A](E)) = 1 :=
  adjointable_ext ι fun z => by
    rw [tensorOne_toCompl_mk]
    exact congrArg _ (congrArg _ (LinearMap.congr_fun TensorProduct.map_id z))

end InteriorTensor

/-! ### `E ⊗_ψ B`: left multiplication -/

section Pushforward

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- Left multiplication `L_b : z ↦ b z` on the Hilbert `B`-module `B`, with `L_b⋆ = L_{b⋆}`. -/
def leftMul (b : B) : 𝓛[B](B) :=
  ⟨fun z => b * z, fun w => star b * w, fun z w => by simp [star_mul, mul_assoc]⟩

@[simp] lemma leftMul_apply (b z : B) : leftMul b z = b * z := rfl

/-- `b ↦ L_b` as a graded ⋆-homomorphism `B → 𝓛_B(B)`. -/
def leftMulHom : B →⋆ᵍ 𝓛[B](B) where
  toFun := leftMul
  map_smul' c b := by ext z; simp [smul_mul_assoc]
  map_zero' := by ext z; simp
  map_add' b b' := by ext z; simp [add_mul]
  map_mul' b b' := by ext z; simp [mul_assoc]
  map_star' b := by ext z; rfl
  map_grading' b := by
    ext z
    change grading b * z = grading (b * grading z)
    simp [map_mul]

end Pushforward

end IndexTheory.HilbertModules

end
