/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordAlgebra

@[expose] public section

/-!
# The unitary `𝗃 : Λ_k ⊗ Λ_l ≅ Λ_{k+l}`

Vault: `exterior_algebra_of_a_sum`, for the graded Hilbert spaces `ExtH m = Λ_m` (the coordinate
model is `Analysis.Exterior.sumMap`).

* `extSumUnitary k l : ExtH k ⊗ᴴ[ℂ] ExtH l ≅ ExtH (k + l)`, the even unitary
  `e_I ⊗ e_J ↦ e_I ∧ e_{k+J}` (`extSumUnitary_tmul`).
* `extSumUnitary_conj_cPlus`, `extSumUnitary_conj_cliffOp`:
  `𝗃 (c±(x) ⊗ 1 + 1 ⊗̂ c±(y)) 𝗃⁻¹ = c±(x, y)`; the one-sided versions are
  `extSumUnitary_conj_tensorOne(_stdVec)` and `extSumUnitary_conj_oneTensor(_stdVec)`.
-/

open scoped RightActions ComplexOrder TensorProduct InnerProductSpace

noncomputable section

namespace IndexTheory.Bott

open HilbertModules HilbTensor
open Analysis.Exterior (V stdVec appendVec)

/-! ### The unitary `𝗃 : Λ_k ⊗ Λ_l ≅ Λ_{k+l}` -/

section ExtSum

variable (k l : ℕ)

/-- `(a, b) ↦ a ⊗ b ∈ Λ_k ⊗ Λ_l` (the concrete model `ΛTensor`), bilinear. -/
def extTmulBilin : Analysis.Exterior.Λ k →ₗ[ℂ] Analysis.Exterior.Λ l →ₗ[ℂ]
    Analysis.Exterior.ΛTensor k l :=
  LinearMap.mk₂ ℂ (fun a b => Analysis.Exterior.tmul a b)
    (fun a a' b => PiLp.ext fun p => show (a + a') p.1 * b p.2 = a p.1 * b p.2 + a' p.1 * b p.2
      by rw [PiLp.add_apply, add_mul])
    (fun c a b => PiLp.ext fun p => show (c • a) p.1 * b p.2 = c * (a p.1 * b p.2)
      by rw [PiLp.smul_apply, smul_eq_mul, mul_assoc])
    (fun a b b' => PiLp.ext fun p => show a p.1 * (b + b') p.2 = a p.1 * b p.2 + a p.1 * b' p.2
      by rw [PiLp.add_apply, mul_add])
    (fun c a b => PiLp.ext fun p => show a p.1 * (c • b) p.2 = c * (a p.1 * b p.2)
      by rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm])

/-- `(a, b) ↦ 𝗃(a ⊗ b)`, bilinear. -/
def extSumBilin : ExtH k →ₗ[ℂ] ExtH l →ₗ[ℂ] ExtH (k + l) :=
  (extTmulBilin k l).compr₂ (Analysis.Exterior.sumMap k l).toLinearEquiv.toLinearMap

lemma extSumBilin_apply (a : ExtH k) (b : ExtH l) :
    extSumBilin k l a b = Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b) := rfl

/-- `a ⊗ b ↦ 𝗃(a ⊗ b)` on the algebraic tensor product. -/
def extSumLinear : ExtH k ⊗[ℂ] ExtH l →ₗ[ℂ] ExtH (k + l) := TensorProduct.lift (extSumBilin k l)

variable {k l}

@[simp] lemma extSumLinear_tmul (a : ExtH k) (b : ExtH l) :
    extSumLinear k l (a ⊗ₜ b) = Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b) := rfl

/-- `⟨a ⊗ b, a' ⊗ b'⟩ = ⟨a, a'⟩ ⟨b, b'⟩` in `Λ_k ⊗ Λ_l`. -/
lemma inner_exteriorTmul (a a' : Analysis.Exterior.Λ k) (b b' : Analysis.Exterior.Λ l) :
    inner ℂ (Analysis.Exterior.tmul a b) (Analysis.Exterior.tmul a' b') =
      inner ℂ a a' * inner ℂ b b' := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [show (Analysis.Exterior.tmul a b) (I, J) = a I * b J from rfl,
    show (Analysis.Exterior.tmul a' b') (I, J) = a' I * b' J from rfl]
  simp only [RCLike.inner_apply, map_mul]
  ring

lemma extSumLinear_hinner (z w : ExtH k ⊗[ℂ] ExtH l) :
    ⟪extSumLinear k l z, extSumLinear k l w⟫_[ℂ] =
      InteriorTensor.tinner (scalarHom ℂ (ExtH l)) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul a' b' =>
      rw [tinner_tmul_tmul, smul_eq_mul]
      exact ((Analysis.Exterior.sumMap k l).inner_map_map _ _).trans (inner_exteriorTmul _ _ _ _)

lemma extSumLinear_rightAct (c : ℂ) (z : ExtH k ⊗[ℂ] ExtH l) :
    extSumLinear k l (InteriorTensor.rightAct c z) = extSumLinear k l z <• c := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul a b =>
    change extSumBilin k l a (b <• c) = extSumBilin k l a b <• c
    rw [ScalarHilb.smul_op_def, ScalarHilb.smul_op_def, map_smul]

lemma dcExterior_gradingOp {m : ℕ} (x : ExtH m) :
    gradingOp (A := ℂ) x = Analysis.Exterior.grading m x := by
  rw [ScalarHilb.gradingOp_eq, ← HilbGrading.toCLM_apply, exterior_toCLM]

/-- `T 𝗃 = 𝗃 S` from `𝗃⁻¹ T 𝗃 = S` (concrete model). -/
lemma sumMap_conj_apply {T : Analysis.Exterior.Λ (k + l) →L[ℂ] Analysis.Exterior.Λ (k + l)}
    {S : Analysis.Exterior.ΛTensor k l →L[ℂ] Analysis.Exterior.ΛTensor k l}
    (h : Analysis.Exterior.sumOpInv k l ∘L T ∘L Analysis.Exterior.sumOp k l = S)
    (z : Analysis.Exterior.ΛTensor k l) :
    T (Analysis.Exterior.sumMap k l z) = Analysis.Exterior.sumMap k l (S z) := by
  have h' := congrArg (Analysis.Exterior.sumMap k l) (DFunLike.congr_fun h z)
  exact ((Analysis.Exterior.sumMap k l).apply_symm_apply _).symm.trans h'

lemma extSumLinear_gradingTensor (z : ExtH k ⊗[ℂ] ExtH l) :
    extSumLinear k l (InteriorTensor.gradingTensor ℂ ℂ z) =
      gradingOp (A := ℂ) (extSumLinear k l z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := ℂ) (E := ExtH (k + l))).map_add _ _).symm
  | tmul a b =>
    rw [InteriorTensor.gradingTensor_tmul, dcExterior_gradingOp, dcExterior_gradingOp,
      dcExterior_gradingOp]
    change Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul
        (Analysis.Exterior.grading k a) (Analysis.Exterior.grading l b)) =
      Analysis.Exterior.grading (k + l) (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b))
    rw [sumMap_conj_apply Analysis.Exterior.sumOp_conj_grading, mul_apply_eq_comp]
    exact ((congrArg (fun w => Analysis.Exterior.sumMap k l
      (Analysis.Exterior.opTensorOne (Analysis.Exterior.grading k) w))
        (Analysis.Exterior.oneTensorOp_tmul (Analysis.Exterior.grading l)
          (show Analysis.Exterior.Λ k from a) (show Analysis.Exterior.Λ l from b))).trans
      (congrArg (Analysis.Exterior.sumMap k l) (Analysis.Exterior.opTensorOne_tmul _ _ _))).symm

/-- `∑_{I,J} z(I,J) e_I ⊗ e_J = z`. -/
lemma exteriorTmul_sum_basisVec (z : Analysis.Exterior.ΛTensor k l) :
    ∑ p : Finset (Fin k) × Finset (Fin l),
      z p • Analysis.Exterior.tmul (Analysis.Exterior.basisVec p.1)
        (Analysis.Exterior.basisVec p.2) = z := by
  ext q
  simp only [Analysis.Exterior.tmul_basisVec, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma sumMap_eq_sum_single (z : Analysis.Exterior.ΛTensor k l) :
    ∑ p, z p • Analysis.Exterior.sumMap k l (EuclideanSpace.single p 1) =
      Analysis.Exterior.sumMap k l z := by
  simp only [← map_smul, ← map_sum]
  congr 1
  have h := (EuclideanSpace.basisFun (Finset (Fin k) × Finset (Fin l)) ℂ).sum_repr z
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  exact h

lemma extSumLinear_surjective : Function.Surjective (extSumLinear k l) := by
  intro x
  obtain ⟨z, rfl⟩ := (Analysis.Exterior.sumMap k l).surjective x
  have key : ∀ p : Finset (Fin k) × Finset (Fin l),
      extSumLinear k l (TensorProduct.tmul ℂ (M := ExtH k) (N := ExtH l)
        (Analysis.Exterior.basisVec p.1) (Analysis.Exterior.basisVec p.2)) =
      Analysis.Exterior.sumMap k l (EuclideanSpace.single p 1) :=
    fun p => congrArg (Analysis.Exterior.sumMap k l) (Analysis.Exterior.tmul_basisVec p.1 p.2)
  refine ⟨∑ p : Finset (Fin k) × Finset (Fin l), z p • TensorProduct.tmul ℂ (M := ExtH k)
    (N := ExtH l) (Analysis.Exterior.basisVec p.1) (Analysis.Exterior.basisVec p.2), ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun p _ => (map_smul (extSumLinear k l) _ _).trans
    (congrArg (z p • ·) (key p))).trans ?_
  exact sumMap_eq_sum_single z

variable (k l) in
/-- The even unitary `𝗃 : Λ_k ⊗ Λ_l → Λ_{k+l}`, `e_I ⊗ e_J ↦ e_{I ∪ (k + J)}` (vault
`exterior_algebra_of_a_sum`), as an even unitary of graded Hilbert spaces
(`ExtH k ⊗ᴴ[ℂ] ExtH l ≅ ExtH (k + l)`); it is `Analysis.Exterior.sumMap` on simple tensors
(`extSumUnitary_tmul`). -/
def extSumUnitary : EvenUnitary ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) (ExtH (k + l)) :=
  InteriorTensor.unitary (scalarHom ℂ (ExtH l)) (extSumLinear k l) extSumLinear_hinner
    extSumLinear_rightAct extSumLinear_gradingTensor extSumLinear_surjective.denseRange

@[simp] lemma extSumUnitary_tmul (a : ExtH k) (b : ExtH l) :
    extSumUnitary k l (HilbTensor.tmul ℂ a b) =
      Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b) :=
  InteriorTensor.lift_tmul _ _ _ a b

variable (k) in
/-- The identification `Λ_k = ExtH k` (the identity of the underlying spaces). -/
abbrev cliffBottExtEquiv : Analysis.Exterior.Λ k ≃ₗᵢ[ℂ] ExtH k :=
  ScalarHilb.equiv (HilbGrading.exterior k)

/-- The grading of `ExtH n` is `γ_Λ`. -/
lemma cliffBottGradingOp_eq (n : ℕ) (x : ExtH n) : gradingOp (A := ℂ) x =
    cliffBottExtEquiv n (Analysis.Exterior.grading n ((cliffBottExtEquiv n).symm x)) := by
  rw [← exterior_toCLM n]; rfl

lemma extSumUnitary_tmul' (a : ExtH k) (b : ExtH l) :
    extSumUnitary k l (HilbTensor.tmul ℂ a b) =
      cliffBottExtEquiv (k + l) (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul
        ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv l).symm b))) :=
  extSumUnitary_tmul a b

lemma exteriorTmul_zero_right (a : Analysis.Exterior.Λ k) :
    Analysis.Exterior.tmul a (0 : Analysis.Exterior.Λ l) = 0 :=
  PiLp.ext fun _ => mul_zero _

lemma exteriorTmul_zero_left (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.tmul (0 : Analysis.Exterior.Λ k) b = 0 :=
  PiLp.ext fun _ => zero_mul _

/-- `𝗃 (c₊(x) ⊗ 1 + 1 ⊗̂ c₊(y)) = c₊(x, y) 𝗃` on simple tensors (concrete model). -/
lemma sumMap_tmul_cPlus (x : V k) (y : V l) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.cPlus k x a) b) +
      Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.grading k a)
        (Analysis.Exterior.cPlus l y b)) =
      Analysis.Exterior.cPlus (k + l) (appendVec x y)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  rw [sumMap_conj_apply (Analysis.Exterior.sumOp_conj_cPlus x y), _root_.add_apply,
    Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.gradedOneTensorOp_tmul, map_add]

/-- `𝗃 (c₋(x) ⊗ 1 + 1 ⊗̂ c₋(y)) = c₋(x, y) 𝗃` on simple tensors (concrete model). -/
lemma sumMap_tmul_cMinus (x : V k) (y : V l) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.cMinus k x a) b) +
      Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.grading k a)
        (Analysis.Exterior.cMinus l y b)) =
      Analysis.Exterior.cMinus (k + l) (appendVec x y)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  rw [sumMap_conj_apply (Analysis.Exterior.sumOp_conj_cMinus x y), _root_.add_apply,
    Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.gradedOneTensorOp_tmul, map_add]

lemma sumMap_tmul_cMinus_left (x : V k) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.cMinus k x a) b) =
      Analysis.Exterior.cMinus (k + l) (appendVec x 0)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  rw [← sumMap_tmul_cMinus x 0, map_zero, _root_.zero_apply, exteriorTmul_zero_right, map_zero,
    add_zero]

lemma sumMap_tmul_cMinus_right (y : V l) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.grading k a)
        (Analysis.Exterior.cMinus l y b)) =
      Analysis.Exterior.cMinus (k + l) (appendVec 0 y)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  rw [← sumMap_tmul_cMinus 0 y, map_zero, _root_.zero_apply, exteriorTmul_zero_left, map_zero,
    zero_add]

/-- Vault `exterior_algebra_of_a_sum`: `𝗃 (ĉ(x) ⊗ 1) 𝗃⁻¹ = ĉ(x, 0)`. -/
theorem extSumUnitary_conj_tensorOne (x : V k) :
    (extSumUnitary k l).conj (tensorOne ℂ (ExtH k) (ExtH l) (cliffOp k x)) =
      cliffOp (k + l) (appendVec x 0) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun a b => by
    rw [tensorOne_tmul, extSumUnitary_tmul, extSumUnitary_tmul]
    exact sumMap_tmul_cMinus_left x a b

/-- Vault `exterior_algebra_of_a_sum`: `𝗃 (1 ⊗̂ ĉ(y)) 𝗃⁻¹ = ĉ(0, y)`. -/
theorem extSumUnitary_conj_oneTensor (y : V l) :
    (extSumUnitary k l).conj (oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l y)) =
      cliffOp (k + l) (appendVec 0 y) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun a b => by
    rw [oneTensor_tmul_of_isOdd ℂ (isOdd_cliffOp y), extSumUnitary_tmul, extSumUnitary_tmul,
      dcExterior_gradingOp]
    exact sumMap_tmul_cMinus_right y a b

lemma dcAppendVec_stdVec_zero (j : Fin k) :
    appendVec (stdVec j) (0 : V l) = stdVec (Fin.castAdd l j) := by
  refine PiLp.ext fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Analysis.Exterior.stdVec, PiLp.single_apply]
  · simp [Analysis.Exterior.stdVec]

lemma dcAppendVec_zero_stdVec (j : Fin l) :
    appendVec (0 : V k) (stdVec j) = stdVec (Fin.natAdd k j) := by
  refine PiLp.ext fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Analysis.Exterior.stdVec]
  · simp [Analysis.Exterior.stdVec, PiLp.single_apply]

/-- `𝗃 (ĉ(e_j) ⊗ 1) 𝗃⁻¹ = ĉ(e_j)` for `j ≤ k`. -/
theorem extSumUnitary_conj_tensorOne_stdVec (j : Fin k) :
    (extSumUnitary k l).conj (tensorOne ℂ (ExtH k) (ExtH l) (cliffOp k (stdVec j))) =
      cliffOp (k + l) (stdVec (Fin.castAdd l j)) := by
  rw [extSumUnitary_conj_tensorOne, dcAppendVec_stdVec_zero]

/-- `𝗃 (1 ⊗̂ ĉ(e_j)) 𝗃⁻¹ = ĉ(e_{k+j})`. -/
theorem extSumUnitary_conj_oneTensor_stdVec (j : Fin l) :
    (extSumUnitary k l).conj (oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l (stdVec j))) =
      cliffOp (k + l) (stdVec (Fin.natAdd k j)) := by
  rw [extSumUnitary_conj_oneTensor, dcAppendVec_zero_stdVec]

lemma isOdd_toAdjointable_cPlus (n : ℕ) (v : V n) :
    IsOdd (ScalarHilb.toAdjointable (HilbGrading.exterior n) (Analysis.Exterior.cPlus n v)) := by
  rw [IsOdd, ScalarHilb.grading_toAdjointable, exterior_toCLM,
    Analysis.Exterior.grading_mul_cPlus, neg_mul, mul_assoc, Analysis.Exterior.grading_mul_self,
    mul_one, map_neg]

/-- Vault `exterior_algebra_of_a_sum`: `𝗃 (c₊(x) ⊗ 1 + 1 ⊗̂ c₊(y)) 𝗃⁻¹ = c₊(x, y)`. -/
theorem extSumUnitary_conj_cPlus (x : V k) (y : V l) :
    (extSumUnitary k l).conj
        (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l)
            (ScalarHilb.toAdjointable _ (Analysis.Exterior.cPlus k x)) +
          HilbTensor.oneTensor ℂ (ExtH k) (ExtH l)
            (ScalarHilb.toAdjointable _ (Analysis.Exterior.cPlus l y))) =
      ScalarHilb.toAdjointable _ (Analysis.Exterior.cPlus (k + l)
        (Analysis.Exterior.appendVec x y)) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun a b => by
    rw [Adjointable.add_apply, HilbTensor.tensorOne_tmul,
      HilbTensor.oneTensor_tmul_of_isOdd ℂ (isOdd_toAdjointable_cPlus l y),
      EvenUnitary.map_add,
      extSumUnitary_tmul', extSumUnitary_tmul', extSumUnitary_tmul',
      cliffBottGradingOp_eq]
    exact congrArg (cliffBottExtEquiv (k + l))
      (sumMap_tmul_cPlus x y ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv l).symm b))

/-- Vault `exterior_algebra_of_a_sum`: `𝗃 (c₋(x) ⊗ 1 + 1 ⊗̂ c₋(y)) 𝗃⁻¹ = c₋(x, y)`, i.e.
`𝗃 (ĉ(x) ⊗ 1 + 1 ⊗̂ ĉ(y)) 𝗃⁻¹ = ĉ(x, y)`. -/
theorem extSumUnitary_conj_cliffOp (x : V k) (y : V l) :
    (extSumUnitary k l).conj
        (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l) (cliffOp k x) +
          HilbTensor.oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l y)) =
      cliffOp (k + l) (Analysis.Exterior.appendVec x y) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun a b => by
    rw [Adjointable.add_apply, HilbTensor.tensorOne_tmul,
      HilbTensor.oneTensor_tmul_of_isOdd ℂ (isOdd_cliffOp y), EvenUnitary.map_add,
      extSumUnitary_tmul', extSumUnitary_tmul', extSumUnitary_tmul',
      cliffBottGradingOp_eq]
    exact congrArg (cliffBottExtEquiv (k + l))
      (sumMap_tmul_cMinus x y ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv l).symm b))

end ExtSum

end IndexTheory.Bott

end
