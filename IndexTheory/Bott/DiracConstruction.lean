/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordFamilies
public import IndexTheory.Bott.DiracClass

@[expose] public section

/-!
# The parametrized Dirac construction for Clifford families

Vault: `definitions/clifford_dirac_construction.md` (items 1–3),
`statements/clifford_dirac_construction_properties.md` (items 1–4), with the proof
`proofs/clifford_dirac_construction_properties_proof.md`. Plain (complex) versions only. Also
`exterior_algebra_of_a_sum` (the unitary `𝗃` as an even unitary of graded Hilbert spaces).

Setting: `k l : ℕ`, `A` a graded C⋆-algebra (`Type u`), `H : GHilb ℂ`, `Y : Type` locally compact
Hausdorff, `C_Y = C₀(Y, A)`, `E = Λ_{k+l} ⊗ H` (`dcE`), `F = E ⊗ C_Y` (`dcF`),
`E' = L²(ℝᵏ) ⊗ E` (`dcE'`), `H' = L²(ℝᵏ) ⊗ (Λ_k ⊗ H)` (`dcH'`).

## Main definitions

* `extSumUnitary k l : ExtH k ⊗ᴴ[ℂ] ExtH l ≃ ExtH (k + l)` (vault `𝗃`), with
  `extSumUnitary_conj_tensorOne(_stdVec)` (`ĉ(e_j) ⊗ 1 ↦ ĉ(e_j)`) and
  `extSumUnitary_conj_oneTensor(_stdVec)` (`1 ⊗̂ ĉ(e_j) ↦ ĉ(e_{k+j})`).
* `C0curry : C₀(X × Y, D) →⋆ᵍ C₀(X, C₀(Y, D))` (proof of item 1).
* `piFam K = Π_K : 𝒦_{C_Y}(K ⊗ C_Y) → C₀(Y, 𝒦_A(K ⊗ A))` and its inverse `piFamInv K`.
* Item 1: `CliffDatum k l A H Y = (𝒮 →⋆ᵍ C₀(ℝᵏ × Y, 𝒦^H_{k+l,A}))`.
* Item 2: `coeffForm Ψ = Ψ^♮` (via `coeffFormHom`), `diracSystem k l A H Y = δ`
  (`δ_j = (iĉ(e_j) ⊗ 1) ⊗ 1`, built with `cliffSystemOfHom`), `cliffG k l A H Y = G`.
* Item 3: `dcKG k l A H Y = K^G`, `dcAssocL = 𝖺'`, `dcShuffle` (the Hilbert-space part of `𝗏`:
  `1 ⊗ (𝗃⁻¹ ⊗ 1)`, associativity and two flips), `dcV = 𝗏`, `alphaHatK` (on all compacts),
  `alphaHatHom : K^G →⋆ᵍ C₀(Y, 𝒦^{H'}_{l,A})` and `alphaHat χ = α̂(χ)`.
* For `Y = ℝˡ`: `appendHomeo : ℝᵏ × ℝˡ ≃ₜ ℝ^{k+l}`, `famDatum Ψ` (a `(k+l)`-family as a datum),
  `diracSumKG Ψ` (`σ^{Ψ^♮}` with values in `𝔄(K^G)`), `alphaBridge = Θ_{H'}⁻¹ ∘ α̂`,
  `alphaClass Ψ` (the class `[α̂(χ_t)]_l`, as a Cayley class), `familyAlphaClass Ψ = J(Ψ)`.
* Item 4: `dcSliceMap`, `sliceDatum Ψ s = Ψ_s`.

## Main statements

* Item 1: `coeffForm_mem_compacts`, `coeffForm_mem_commutant`, `cliffG_hom`, `cliffG_star`,
  `cliffG_mem_commutant`, `gradedCommutesWith_coeffForm_cliffG`, `exists_isLift_dcKG`.
  The multiplier remark of the proof is `gradedCommutesWith_tensorOne_iff`.
* Item 2: `alphaHatK_mem` (values of `α̂` graded-commute with `ĉ(e_j) ⊗ 1`), hence `alphaHatHom`;
  `incl_alphaHat_apply` (value formula `α̂(χ)(f)(y) = 𝗏 Π_{E'}(𝖺' χ(f) 𝖺'⁻¹)(y) 𝗏⁻¹`).
* Item 3: `cliffFamilyClass_alphaHat` (`[α̂(χ_t)]_l = alphaClass Ψ` for every lift and every `t`)
  and `cliffFamilyClass_alphaHat_eq` (any two lifts, any two times).
* Homotopy and zero (descent hypotheses `h2`, `h0` for the Dirac map):
  `alphaClass_eq_of_homotopy`, `familyAlphaClass_eq_of_homotopy`, `alphaClass_zero`,
  `familyAlphaClass_zero`.
* Item 4: `alphaHatHom_injective`, `alphaHat_injective` (uniqueness), `continuous_alphaHat_slice`,
  `continuous_alphaHat_of_slice` (continuity in `s`); the existence part is omitted, see below.

## Deviations

* Clifford data take values in `𝒦^H_{k+l,A}` (`cliffCompacts`), i.e. compact operators
  graded-commuting with all `ĉ(v) ⊗ 1`, which is the vault's condition.
* `Ψ^♮` is `𝓛`-valued with membership lemmas for the compacts and the commutant (convention of
  `Bott/ModuleDirac.lean`, `Bott/DiracClass.lean`). `G` contains both signs `±(ĉ(e_{k+j}) ⊗ 1) ⊗ 1`.
* `𝗏` is realised as `𝖺 ∘ (u ⊗ 1)` with a Hilbert-space unitary
  `u : L² ⊗ (Λ_{k+l} ⊗ H) → Λ_l ⊗ (L² ⊗ (Λ_k ⊗ H))` (`dcShuffle`): `1 ⊗ (𝗃⁻¹ ⊗ 1)`, the
  associativity `(Λ_k ⊗ Λ_l) ⊗ H ≅ Λ_k ⊗ (Λ_l ⊗ H)`, the flip `Λ_k ⊗ (Λ_l ⊗ H) ≅ Λ_l ⊗ (Λ_k ⊗ H)`
  and the flip moving `Λ_l` in front of `L²`. This is the vault's composite up to the order of the
  (Koszul-signed) flips; the property used (`dcShuffle_conj`: `1 ⊗ (ĉ(e_{k+j}) ⊗ 1) ↦ ĉ(e_j) ⊗ 1`)
  is the one of the vault proof, item 2.
* The class `[α̂(χ_t)]_l` is defined lift-independently as the Cayley class `alphaClass Ψ` of
  `Θ_{H'}⁻¹ ∘ α̂ ∘ σ^{Ψ^♮} : 𝒮 → 𝔄 𝒦(H' ⊗ (𝒞_l ⊗̂ A))`; item 3 then follows from `cayleyClass_eq`
  (instead of the vault's fixed-carrier homotopies). Homotopy invariance of `J` is proved directly
  (`alphaClass_eq_of_homotopy`, via `cayleyClass_eq_of_homotopy`), without item 4.
* Lifts are parametrized by `T = [1, ∞)` (project convention); "every `t ≥ t₀`" is "every
  `t : Ray`".
* Item 4 is formalized only partly: uniqueness (`alphaHat_injective`) and continuity
  (`continuous_alphaHat_of_slice`). The existence of the slice lifts `(χ^{(s)}_t)` with the lift
  property is omitted: in the vault it serves only the homotopy invariance of `J`, which is proved
  here directly (`alphaClass_eq_of_homotopy`). (A proof would need the coefficient change along
  `r_s : C₀([0,1] × ℝˡ, A) → C₀(ℝˡ, A)`, the unitary `(E ⊗ C_Y) ⊗_{r_s} C₀(ℝˡ, A) ≅ E ⊗ C₀(ℝˡ, A)`
  and the surjectivity of `α̂` onto `C₀(ℝˡ, 𝒦^{H'}_{l,A})`.)
* Unitary invariance and additivity of `J` (descent hypotheses `h1`, `h3`) are not part of the
  vault proof of this note and are left to `Bott/DiracMap.lean`.
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra HilbTensor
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

lemma exteriorTmul_zero_right (a : Analysis.Exterior.Λ k) :
    Analysis.Exterior.tmul a (0 : Analysis.Exterior.Λ l) = 0 :=
  PiLp.ext fun _ => mul_zero _

lemma exteriorTmul_zero_left (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.tmul (0 : Analysis.Exterior.Λ k) b = 0 :=
  PiLp.ext fun _ => zero_mul _

lemma sumMap_tmul_cMinus_left (x : V k) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.cMinus k x a) b) =
      Analysis.Exterior.cMinus (k + l) (appendVec x 0)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  rw [sumMap_conj_apply (Analysis.Exterior.sumOp_conj_cMinus x 0),
    _root_.add_apply, Analysis.Exterior.opTensorOne_tmul,
    Analysis.Exterior.gradedOneTensorOp_tmul, map_zero, _root_.zero_apply,
    exteriorTmul_zero_right, add_zero]

lemma sumMap_tmul_cMinus_right (y : V l) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.grading k a)
        (Analysis.Exterior.cMinus l y b)) =
      Analysis.Exterior.cMinus (k + l) (appendVec 0 y)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  rw [sumMap_conj_apply (Analysis.Exterior.sumOp_conj_cMinus 0 y),
    _root_.add_apply, Analysis.Exterior.opTensorOne_tmul,
    Analysis.Exterior.gradedOneTensorOp_tmul, map_zero, _root_.zero_apply,
    exteriorTmul_zero_left, zero_add]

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

end ExtSum

/-! ### Currying `C₀(X × Y, D) → C₀(X, C₀(Y, D))` -/

section Curry

open Filter Topology

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup D]

/-- For `f ∈ C₀(X × Y, D)` and `ε > 0` there is a compact `Q` outside which `‖f‖ < ε`. -/
lemma C0_exists_compact_norm_lt (f : C₀(X × Y, D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Set (X × Y), IsCompact Q ∧ ∀ p ∉ Q, ‖f p‖ < ε := by
  obtain ⟨Q, hQ, hQf⟩ := (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).1
    (zero_at_infty f) ε hε
  exact ⟨Q, hQ, fun p hp => by simpa [dist_zero_right] using hQf p hp⟩

/-- The slice `y ↦ f(x, y)` of `f ∈ C₀(X × Y, D)`, in `C₀(Y, D)`. -/
def C0slice (f : C₀(X × Y, D)) (x : X) : C₀(Y, D) where
  toFun y := f (x, y)
  continuous_toFun := f.continuous.comp (Continuous.prodMk_right x)
  zero_at_infty' := by
    refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
    obtain ⟨Q, hQ, hQf⟩ := C0_exists_compact_norm_lt f hε
    refine ⟨Prod.snd '' Q, hQ.image continuous_snd, fun y hy => ?_⟩
    have : (x, y) ∉ Q := fun h => hy ⟨_, h, rfl⟩
    simpa using hQf _ this

@[simp] lemma C0slice_apply (f : C₀(X × Y, D)) (x : X) (y : Y) : C0slice f x y = f (x, y) := rfl

/-- `x ↦ f(x, ·)` is continuous for the supremum norm (vault
`clifford_dirac_construction_properties_proof`, item 1). -/
lemma continuous_C0slice (f : C₀(X × Y, D)) : Continuous (C0slice f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨Q, hQ, hQf⟩ := C0_exists_compact_norm_lt f (show 0 < ε / 4 by positivity)
  have hL : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ Prod.snd '' Q, dist (f (x, y)) (f (x₀, y)) < ε / 2 := by
    refine hL.eventually_forall_of_forall_eventually fun y _ => ?_
    have h1 : ∀ᶠ z : X × Y in 𝓝 (x₀, y), dist (f z) (f (x₀, y)) < ε / 4 :=
      Metric.tendsto_nhds.1 (f.continuous.tendsto (x₀, y)) _ (by positivity)
    have h2 : ∀ᶠ z : X × Y in 𝓝 (x₀, y), dist (f (x₀, z.2)) (f (x₀, y)) < ε / 4 :=
      Metric.tendsto_nhds.1 (((f.continuous.comp (Continuous.prodMk_right x₀)).comp
        continuous_snd).tendsto (x₀, y)) _ (by positivity)
    filter_upwards [h1, h2] with z hz1 hz2
    calc dist (f (z.1, z.2)) (f (x₀, z.2))
        ≤ dist (f z) (f (x₀, y)) + dist (f (x₀, z.2)) (f (x₀, y)) := dist_triangle_right _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hz1 hz2
      _ = ε / 2 := by ring
  filter_upwards [hev] with x hx
  refine lt_of_le_of_lt (?_ : _ ≤ ε / 2) (by linarith)
  rw [dist_eq_norm]
  refine KTheory.C0.norm_le_of_forall (by positivity) fun y => ?_
  change ‖f (x, y) - f (x₀, y)‖ ≤ ε / 2
  rw [← dist_eq_norm]
  by_cases hy : y ∈ Prod.snd '' Q
  · exact (hx y hy).le
  · have hx1 : (x, y) ∉ Q := fun h => hy ⟨_, h, rfl⟩
    have hx2 : (x₀, y) ∉ Q := fun h => hy ⟨_, h, rfl⟩
    calc dist (f (x, y)) (f (x₀, y)) ≤ ‖f (x, y)‖ + ‖f (x₀, y)‖ := dist_le_norm_add_norm _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hQf _ hx1).le (hQf _ hx2).le
      _ = ε / 2 := by ring

/-- `x ↦ f(x, ·)` vanishes at infinity. -/
lemma tendsto_C0slice (f : C₀(X × Y, D)) : Tendsto (C0slice f) (cocompact X) (𝓝 0) := by
  refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
  obtain ⟨Q, hQ, hQf⟩ := C0_exists_compact_norm_lt f (show 0 < ε / 2 by positivity)
  refine ⟨Prod.fst '' Q, hQ.image continuous_fst, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt (KTheory.C0.norm_le_of_forall (by positivity) fun y => ?_)
    (by linarith : ε / 2 < ε)
  have : (x, y) ∉ Q := fun h => hx ⟨_, h, rfl⟩
  exact (hQf _ this).le

/-- `f ↦ (x ↦ f(x, ·))` as a function `C₀(X × Y, D) → C₀(X, C₀(Y, D))`. -/
def C0curryFun (f : C₀(X × Y, D)) : C₀(X, C₀(Y, D)) where
  toFun := C0slice f
  continuous_toFun := continuous_C0slice f
  zero_at_infty' := tendsto_C0slice f

end Curry

section CurryHom

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalCStarAlgebra D]
  [Grading D]

/-- Vault `clifford_dirac_construction_properties_proof`, item 1: currying
`C₀(X × Y, D) → C₀(X, C₀(Y, D))`, `f ↦ (x ↦ f(x, ·))`, a graded ⋆-homomorphism. -/
def C0curry : C₀(X × Y, D) →⋆ᵍ C₀(X, C₀(Y, D)) where
  toFun := C0curryFun
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma C0curry_apply_apply (f : C₀(X × Y, D)) (x : X) (y : Y) :
    C0curry f x y = f (x, y) := rfl

end CurryHom

/-! ### The isomorphism `Π_K : 𝒦_{C_Y}(K ⊗ C_Y) ≅ C₀(Y, 𝒦_D(K ⊗ D))` and multipliers -/

section PiFam

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
  (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- Vault `clifford_dirac_construction`, item 2: the isomorphism
`Π_K : 𝒦_{C_Y}(K ⊗ C_Y) → C₀(Y, 𝒦_D(K ⊗ D))`, `T ↦ (y ↦ T_y)`, `C_Y = C₀(Y, D)`, of vault
`standard_module_over_function_algebra` (item 1, `Y_K`) and `continuous_families_of_compacts`
(item 2, `M`): `Π_K(T) = M⁻¹(Y_K T Y_K⁻¹)`. -/
def piFam : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) →⋆ᵍ C₀(Y, 𝒦[D](K ⊗ᴴ[D] D)) :=
  C0.famInv.comp (C0.stdUnitary (Y := Y) (A := D) K).toIsometry.embCompacts

/-- The inverse `Π_K⁻¹(T) = Y_K⁻¹ M_T Y_K`. -/
def piFamInv : C₀(Y, 𝒦[D](K ⊗ᴴ[D] D)) →⋆ᵍ 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) :=
  (C0.stdUnitary (Y := Y) (A := D) K).symm.toIsometry.embCompacts.comp C0.famHom

variable {K}

@[simp] lemma piFam_piFamInv (F : C₀(Y, 𝒦[D](K ⊗ᴴ[D] D))) : piFam K (piFamInv K F) = F :=
  (congrArg C0.famInv (evenUnitary_embCompacts_symm _ _)).trans (C0.famInv_famHom F)

lemma piFam_injective : Function.Injective (piFam (Y := Y) (D := D) K) := fun _ _ h =>
  (evenUnitary_embCompacts_bijective _).1 ((C0.famHom_famInv _).symm.trans
    ((congrArg C0.famHom h).trans (C0.famHom_famInv _)))

@[simp] lemma piFamInv_piFam (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) :
    piFamInv K (piFam K T) = T :=
  piFam_injective (piFam_piFamInv _)

lemma piFamInv_injective : Function.Injective (piFamInv (Y := Y) (D := D) K) :=
  Function.LeftInverse.injective piFam_piFamInv

lemma piFam_bijective : Function.Bijective (piFam (Y := Y) (D := D) K) :=
  ⟨piFam_injective, Function.RightInverse.surjective piFam_piFamInv⟩

/-- Multipliers (vault `clifford_dirac_construction_properties_proof`, first paragraph):
`Π((X ⊗ 1) T)(y) = (X ⊗ 1) Π(T)(y)`. -/
lemma piFam_tensorOne_mul_apply (X : 𝓛[ℂ](K))
    (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    (piFam K ⟨tensorOne C₀(Y, D) K C₀(Y, D) X *
        (T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))), ClosedStarIdeal.mul_mem_left _ T.2⟩ y :
          𝓛[D](K ⊗ᴴ[D] D)) =
      tensorOne D K D X * (piFam K T y : 𝓛[D](K ⊗ᴴ[D] D)) :=
  famInv_stdUnitary_tensorOne_mul X T y

/-- Multipliers: `Π(T (X ⊗ 1))(y) = Π(T)(y) (X ⊗ 1)`. -/
lemma piFam_mul_tensorOne_apply (X : 𝓛[ℂ](K))
    (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    (piFam K ⟨(T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) *
        tensorOne C₀(Y, D) K C₀(Y, D) X, ClosedStarIdeal.mul_mem_right T.2 _⟩ y :
          𝓛[D](K ⊗ᴴ[D] D)) =
      (piFam K T y : 𝓛[D](K ⊗ᴴ[D] D)) * tensorOne D K D X :=
  famInv_stdUnitary_mul_tensorOne X T y

/-- Two compact operators agree iff their families agree pointwise. -/
lemma coe_eq_iff_piFam (S T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) :
    (S : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) = T ↔
      ∀ y, (piFam K S y : 𝓛[D](K ⊗ᴴ[D] D)) = piFam K T y :=
  ⟨fun h y => by rw [Subtype.ext h], fun h => congrArg Subtype.val (piFam_injective
    (ZeroAtInftyContinuousMap.ext fun y => Subtype.ext (h y)))⟩

lemma piFam_grading_apply (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    (piFam K (grading T) y : 𝓛[D](K ⊗ᴴ[D] D)) = grading (piFam K T y : 𝓛[D](K ⊗ᴴ[D] D)) := by
  rw [GradedHom.map_grading (piFam (Y := Y) (D := D) K) T]
  rfl

set_option maxHeartbeats 800000 in
-- unification through the `C₀(Y, D)`-module structures is slow
/-- Vault `clifford_dirac_construction_properties_proof` (multiplier remark): a compact `T` on
`K ⊗ C_Y` graded-commutes with `X ⊗ 1` (`X` homogeneous) iff every `Π(T)(y)` graded-commutes
with `X ⊗ 1` on `K ⊗ D`. -/
theorem gradedCommutesWith_tensorOne_iff (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))
    {X : 𝓛[ℂ](K)} (hX : IsEven X ∨ IsOdd X) :
    GradedCommutesWith (T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))
        (tensorOne C₀(Y, D) K C₀(Y, D) X) ↔
      ∀ y, GradedCommutesWith (piFam K T y : 𝓛[D](K ⊗ᴴ[D] D)) (tensorOne D K D X) := by
  rcases hX with he | ho
  · rw [GradedCommutesWith.iff_of_isEven (he.map (tensorOne C₀(Y, D) K C₀(Y, D)))]
    refine (coe_eq_iff_piFam (K := K) ⟨_, ClosedStarIdeal.mul_mem_right T.2
      (tensorOne C₀(Y, D) K C₀(Y, D) X)⟩ ⟨_, ClosedStarIdeal.mul_mem_left
        (tensorOne C₀(Y, D) K C₀(Y, D) X) T.2⟩).trans (forall_congr' fun y => ?_)
    rw [piFam_tensorOne_mul_apply, piFam_mul_tensorOne_apply]
    exact (GradedCommutesWith.iff_of_isEven (he.map (tensorOne D K D))).symm
  · have h1 : ∀ y, (piFam K ⟨(T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) *
        tensorOne C₀(Y, D) K C₀(Y, D) X, ClosedStarIdeal.mul_mem_right T.2 _⟩ y :
          𝓛[D](K ⊗ᴴ[D] D)) = (piFam K T y : 𝓛[D](K ⊗ᴴ[D] D)) * tensorOne D K D X :=
      piFam_mul_tensorOne_apply X T
    have h2 : ∀ y, (piFam K ⟨tensorOne C₀(Y, D) K C₀(Y, D) X *
        ((grading T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) :
          𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))), ClosedStarIdeal.mul_mem_left _ (grading T).2⟩ y :
          𝓛[D](K ⊗ᴴ[D] D)) = tensorOne D K D X * grading (piFam K T y : 𝓛[D](K ⊗ᴴ[D] D)) :=
      fun y => (piFam_tensorOne_mul_apply X (grading T) y).trans
        (congrArg (tensorOne D K D X * ·) (piFam_grading_apply T y))
    refine (GradedCommutesWith.iff_of_isOdd (ho.map (tensorOne C₀(Y, D) K C₀(Y, D)))).trans
      ((coe_eq_iff_piFam (K := K) ⟨(T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) *
        tensorOne C₀(Y, D) K C₀(Y, D) X, ClosedStarIdeal.mul_mem_right T.2 _⟩
        ⟨tensorOne C₀(Y, D) K C₀(Y, D) X *
        ((grading T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) :
          𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))), ClosedStarIdeal.mul_mem_left _ (grading T).2⟩
          ).trans (forall_congr' fun y => ?_))
    exact (Eq.congr (h1 y) (h2 y)).trans
      (GradedCommutesWith.iff_of_isOdd (ho.map (tensorOne D K D))).symm

end PiFam

/-! ### Clifford relations and Clifford systems from operators on a graded Hilbert space -/

section CliffordRel

variable {m : ℕ}

/-- Vault `exterior_algebra_relations`, item 3: `ĉ(v)ĉ(w) + ĉ(w)ĉ(v) = -2⟨v, w⟩`. -/
theorem dcCliffOp_anticomm (v w : V m) :
    cliffOp m v * cliffOp m w + cliffOp m w * cliffOp m v =
      ((-2 * inner ℝ v w : ℝ) : ℂ) • (1 : 𝓛[ℂ](ExtH m)) := by
  rw [cliffOp, cliffOp, ← map_mul (ScalarHilb.toAdjointable (HilbGrading.exterior m)),
    ← map_mul (ScalarHilb.toAdjointable (HilbGrading.exterior m)),
    ← map_add (ScalarHilb.toAdjointable (HilbGrading.exterior m)),
    Analysis.Exterior.cMinus_anticomm, map_smul, map_one]

/-- `ĉ(e_i)ĉ(e_j) + ĉ(e_j)ĉ(e_i) = -2δ_{ij}`. -/
theorem dcCliffOp_anticomm_stdVec (i j : Fin m) :
    cliffOp m (stdVec i) * cliffOp m (stdVec j) + cliffOp m (stdVec j) * cliffOp m (stdVec i) =
      if i = j then -2 else 0 := by
  rw [dcCliffOp_anticomm, Analysis.Exterior.real_inner_stdVec]
  split_ifs
  · rw [mul_one, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_smul, two_smul,
      one_add_one_eq_two]
  · simp

/-- `ĉ(e_i)ĉ(e_j) = -ĉ(e_j)ĉ(e_i)` for `i ≠ j`. -/
theorem dcCliffOp_anticomm_of_ne {i j : Fin m} (h : i ≠ j) :
    cliffOp m (stdVec i) * cliffOp m (stdVec j) = -(cliffOp m (stdVec j) * cliffOp m (stdVec i)) :=
  eq_neg_of_add_eq_zero_left ((dcCliffOp_anticomm_stdVec i j).trans (ite_eq_right h))

end CliffordRel

section SystemOfHom

variable {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- A Clifford system `δ_j = ρ(c_j)` from odd self-adjoint operators `c_j` on a graded Hilbert
space satisfying the Clifford relations and a unital graded ⋆-homomorphism `ρ`. -/
def cliffSystemOfHom (ρ : 𝓛[ℂ](K) →⋆ᵍ 𝓛[C](F)) (h1 : ρ 1 = 1) (c : Fin k → 𝓛[ℂ](K))
    (hodd : ∀ j, IsOdd (c j)) (hsa : ∀ j, IsSelfAdjoint (c j))
    (hanti : ∀ i j, c i * c j + c j * c i = if i = j then 2 else 0) : CliffordSystem k C F where
  δ j := ρ (c j)
  isOdd j := (hodd j).map ρ
  isSelfAdjoint j := by rw [IsSelfAdjoint, ← map_star, (hsa j).star_eq]
  anticomm i j := by
    rw [← map_mul, ← map_mul, ← map_add, hanti]
    split_ifs
    · rw [show (2 : 𝓛[ℂ](K)) = 1 + 1 from one_add_one_eq_two.symm, map_add, h1,
        one_add_one_eq_two]
    · exact map_zero ρ

end SystemOfHom

/-- `1 ⊗ 1 = 1` on `K ⊗ F`. -/
lemma dcTensorOne_one (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Grading B] (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K]
    [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    [CompleteSpace F] [GradedHilbertModule B F] :
    tensorOne B K F 1 = 1 :=
  HilbTensor.adjointable_ext_tmul B fun ξ x => by
    rw [HilbTensor.tensorOne_tmul, Adjointable.one_apply, Adjointable.one_apply]

/-! ### Clifford data, the coefficient form `Ψ^♮`, the Clifford system `δ` and the set `G` -/

section Datum

variable (k l : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] (H : GHilb ℂ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- Vault `clifford_dirac_construction`, item 1: a **Clifford datum of type `(k, l; Y)`** on `H`
is a graded ⋆-homomorphism `Ψ : 𝒮 → C₀(ℝᵏ × Y, 𝒦_A(Λ_{k+l} ⊗ (H ⊗ A)))` whose values
graded-commute with all `ĉ(e_i) ⊗ 1`, i.e. a graded ⋆-homomorphism into
`C₀(ℝᵏ × Y, 𝒦^H_{k+l,A})`. -/
abbrev CliffDatum := 𝒮 →⋆ᵍ C₀(V k × Y, (cliffCompacts H A (k + l)).Carrier)

/-- The graded Hilbert space `E = Λ_{k+l} ⊗ H`. -/
abbrev dcE : Type := ExtH (k + l) ⊗ᴴ[ℂ] H

/-- The graded Hilbert `C_Y`-module `F = E ⊗ C_Y`, `C_Y = C₀(Y, A)`. -/
abbrev dcF : Type u := dcE k l H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)

/-- The associativity unitary `𝖺 : E ⊗ A → Λ_{k+l} ⊗ (H ⊗ A)`. -/
abbrev dcAssoc : EvenUnitary A (dcE k l H ⊗ᴴ[A] A) (ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  HilbTensor.assoc A (ExtH (k + l)) H A

/-- `T ↦ 𝖺⁻¹ T 𝖺`, `𝒦^H_{k+l,A} → 𝒦_A(E ⊗ A)`. -/
def coeffVal : (cliffCompacts H A (k + l)).Carrier →⋆ᵍ 𝒦[A](dcE k l H ⊗ᴴ[A] A) :=
  (dcAssoc k l A H).symm.toIsometry.embCompacts.comp
    (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) (k + l))
      𝒦[A](ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)))

/-- The coefficient form as a graded ⋆-homomorphism
`C₀(ℝᵏ × Y, 𝒦^H_{k+l,A}) → C₀(ℝᵏ, 𝓛_{C_Y}(F))`,
`h ↦ (x ↦ Π_E⁻¹(y ↦ 𝖺⁻¹ h(x, y) 𝖺))`. -/
def coeffFormHom :
    C₀(V k × Y, (cliffCompacts H A (k + l)).Carrier) →⋆ᵍ C₀(Rk k, 𝓛[C₀(Y, A)](dcF k l A H Y)) :=
  (C0.map ((𝒦[C₀(Y, A)](dcF k l A H Y)).incl.comp
    ((piFamInv (dcE k l H)).comp (C0.map (coeffVal k l A H))))).comp C0curry

variable {k l A H Y}

/-- Vault `clifford_dirac_construction`, item 2: the **coefficient form**
`Ψ^♮(f)(x) = Π_E⁻¹(y ↦ 𝖺⁻¹ Ψ(f)(x, y) 𝖺) ∈ 𝒦_{C_Y}(F)`. -/
def coeffForm (Ψ : CliffDatum k l A H Y) : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C₀(Y, A)](dcF k l A H Y)) :=
  (coeffFormHom k l A H Y).comp Ψ

lemma coeffForm_apply (Ψ : CliffDatum k l A H Y) (f : 𝒮) (x : Rk k) :
    coeffForm Ψ f x = (piFamInv (dcE k l H)
      (C0.map (coeffVal k l A H) (C0curry (Ψ f) x)) : 𝓛[C₀(Y, A)](dcF k l A H Y)) := rfl

lemma piFam_coeffForm_apply (Ψ : CliffDatum k l A H Y) (f : 𝒮) (x : Rk k) (y : Y) :
    piFam (dcE k l H) (piFamInv (dcE k l H)
      (C0.map (coeffVal k l A H) (C0curry (Ψ f) x))) y = coeffVal k l A H (Ψ f (x, y)) :=
  DFunLike.congr_fun (piFam_piFamInv (Y := Y) (D := A) (K := dcE k l H)
    (C0.map (coeffVal k l A H) (C0curry (Ψ f) x))) y

lemma coe_coeffVal (Z : (cliffCompacts H A (k + l)).Carrier) :
    (coeffVal k l A H Z : 𝓛[A](dcE k l H ⊗ᴴ[A] A)) =
      (dcAssoc k l A H).symm.conj ((cliffCompacts H A (k + l)).incl Z) :=
  EvenUnitary.embCompacts_toIsometry _ _

/-- `𝖺⁻¹ (ĉ(v) ⊗ 1) 𝖺 = (ĉ(v) ⊗ 1) ⊗ 1`. -/
lemma dcAssoc_symm_conj_cliffTensor (v : V (k + l)) :
    (dcAssoc k l A H).symm.conj (cliffTensor A (H ⊗ᴴ[A] A) (k + l) v) =
      tensorOne A (dcE k l H) A (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) v)) :=
  EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_tensorOne_tensorOne A _)

/-- Values of `𝖺⁻¹ Ψ 𝖺` graded-commute with `(ĉ(v) ⊗ 1) ⊗ 1`. -/
lemma gradedCommutesWith_coeffVal (Z : (cliffCompacts H A (k + l)).Carrier) (v : V (k + l)) :
    GradedCommutesWith (coeffVal k l A H Z : 𝓛[A](dcE k l H ⊗ᴴ[A] A))
      (tensorOne A (dcE k l H) A (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) v))) := by
  rw [coe_coeffVal, ← dcAssoc_symm_conj_cliffTensor]
  exact GradedCommutesWith.map _ (mem_cliffCommutant_iff_gradedCommutesWith.1 Z.2.1 v)

variable (k l A H Y)

/-- `X ↦ (X ⊗ 1) ⊗ 1`, `𝓛(Λ_{k+l}) → 𝓛_{C_Y}(F)`. -/
abbrev dcRho : 𝓛[ℂ](ExtH (k + l)) →⋆ᵍ 𝓛[C₀(Y, A)](dcF k l A H Y) :=
  (tensorOne C₀(Y, A) (dcE k l H) C₀(Y, A)).comp (tensorOne ℂ (ExtH (k + l)) H)

lemma dcRho_one : dcRho k l A H Y 1 = 1 := by
  change tensorOne C₀(Y, A) (dcE k l H) C₀(Y, A) (tensorOne ℂ (ExtH (k + l)) H 1) = 1
  rw [dcTensorOne_one, dcTensorOne_one]

variable {k l A H Y}

/-- The values of `Ψ^♮` graded-commute with all `(ĉ(v) ⊗ 1) ⊗ 1`, `v ∈ ℝ^{k+l}` (vault
`clifford_dirac_construction_properties_proof`, item 1, multiplier remark). -/
theorem gradedCommutesWith_coeffForm (Ψ : CliffDatum k l A H Y) (f : 𝒮) (x : Rk k)
    (v : V (k + l)) :
    GradedCommutesWith (coeffForm Ψ f x) (dcRho k l A H Y (cliffOp (k + l) v)) :=
  (gradedCommutesWith_tensorOne_iff (piFamInv (dcE k l H)
      (C0.map (coeffVal k l A H) (C0curry (Ψ f) x)))
    (Or.inr ((isOdd_cliffOp v).map (tensorOne ℂ (ExtH (k + l)) H)))).2 fun y => by
    rw [piFam_coeffForm_apply]
    exact gradedCommutesWith_coeffVal _ v

variable (k l)

/-- `iĉ(e_j)` on `Λ_{k+l}`, `j ≤ k`. -/
def dcCliff (j : Fin k) : 𝓛[ℂ](ExtH (k + l)) :=
  Complex.I • cliffOp (k + l) (stdVec (Fin.castAdd l j))

variable {k l}

lemma isOdd_dcCliff (j : Fin k) : IsOdd (dcCliff k l j) := (isOdd_cliffOp _).smul _

lemma isSelfAdjoint_dcCliff (j : Fin k) : IsSelfAdjoint (dcCliff k l j) := by
  rw [IsSelfAdjoint, dcCliff, star_smul, star_cliffOp, Complex.star_def, Complex.conj_I,
    neg_smul_neg]

lemma dcCliff_anticomm (i j : Fin k) :
    dcCliff k l i * dcCliff k l j + dcCliff k l j * dcCliff k l i = if i = j then 2 else 0 := by
  rw [dcCliff, dcCliff, smul_mul_smul, smul_mul_smul, ← smul_add, Complex.I_mul_I,
    dcCliffOp_anticomm_stdVec]
  simp only [Fin.castAdd_inj]
  split_ifs
  · rw [neg_one_smul, neg_neg]
  · rw [smul_zero]

variable (k l A H Y)

/-- Vault `clifford_dirac_construction`, item 2: the Clifford system
`δ_j = (iĉ(e_j) ⊗ 1) ⊗ 1` (`j ≤ k`) on `F = E ⊗ C_Y`. -/
def diracSystem : CliffordSystem k C₀(Y, A) (dcF k l A H Y) :=
  cliffSystemOfHom (dcRho k l A H Y) (dcRho_one k l A H Y) (dcCliff k l) isOdd_dcCliff
    isSelfAdjoint_dcCliff dcCliff_anticomm

/-- `(ĉ(e_{k+j}) ⊗ 1) ⊗ 1` on `F`, `j ≤ l`. -/
abbrev gOp (j : Fin l) : 𝓛[C₀(Y, A)](dcF k l A H Y) :=
  dcRho k l A H Y (cliffOp (k + l) (stdVec (Fin.natAdd k j)))

/-- Vault `clifford_dirac_construction`, item 2: the set
`G = {±(ĉ(e_{k+j}) ⊗ 1) ⊗ 1 : 1 ≤ j ≤ l}` of operators on `F`. -/
def cliffG : Set 𝓛[C₀(Y, A)](dcF k l A H Y) := {S | ∃ j, S = gOp k l A H Y j ∨ S = -gOp k l A H Y j}

variable {k l A H Y}

lemma diracSystem_δ (j : Fin k) : (diracSystem k l A H Y).δ j = dcRho k l A H Y (dcCliff k l j) :=
  rfl

lemma isOdd_gOp (j : Fin l) : IsOdd (gOp k l A H Y j) := (isOdd_cliffOp _).map _

lemma cliffG_hom : ∀ S ∈ cliffG k l A H Y, IsEven S ∨ IsOdd S := by
  rintro S ⟨j, rfl | rfl⟩
  · exact Or.inr (isOdd_gOp j)
  · exact Or.inr (isOdd_gOp j).neg

lemma cliffG_star : ∀ S ∈ cliffG k l A H Y, star S ∈ cliffG k l A H Y := by
  have h : ∀ j, star (gOp k l A H Y j) = -gOp k l A H Y j := fun j => by
    rw [← map_star, star_cliffOp, map_neg]
  rintro S ⟨j, rfl | rfl⟩
  · exact ⟨j, Or.inr (h j)⟩
  · exact ⟨j, Or.inl (by rw [star_neg, h, neg_neg])⟩

variable (k l A H Y)

/-- Vault `clifford_dirac_construction`, item 3 (and `dirac_class_well_defined`, item 2): the
C⋆-algebra `K^G` of compact operators on `L²(ℝᵏ) ⊗ F` graded-commuting with `1 ⊗ S`, `S ∈ G`. It
depends only on `k, l, A, H, Y` (not on the datum `Ψ`). -/
abbrev dcKG : GradedSubalgebra 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k) :=
  compactCommutant k (cliffG k l A H Y) cliffG_hom cliffG_star

variable {k l A H Y}

/-- `Ψ^♮` has compact values. -/
theorem coeffForm_mem_compacts (Ψ : CliffDatum k l A H Y) (f : 𝒮) (x : Rk k) :
    coeffForm Ψ f x ∈ 𝒦[C₀(Y, A)](dcF k l A H Y) :=
  (piFamInv (dcE k l H) (C0.map (coeffVal k l A H) (C0curry (Ψ f) x))).2

/-- Vault `clifford_dirac_construction_properties`, item 1: the values of `Ψ^♮` lie in the graded
commutant of `δ`. -/
theorem coeffForm_mem_commutant (Ψ : CliffDatum k l A H Y) (f : 𝒮) (x : Rk k) :
    coeffForm Ψ f x ∈ (diracSystem k l A H Y).commutant := fun j => by
  have h := (gradedCommutesWith_coeffForm Ψ f x (stdVec (Fin.castAdd l j))).smul_right
    Complex.I
  rw [← map_smul] at h
  exact (GradedCommutesWith.iff_of_isOdd ((diracSystem k l A H Y).isOdd j)).1 h

lemma dcNatAdd_ne_castAdd (j : Fin l) (i : Fin k) : Fin.natAdd k j ≠ Fin.castAdd l i := by
  rw [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
  omega

/-- Vault `clifford_dirac_construction_properties`, item 1: the elements of `G` graded-commute
with the `δ_j`. -/
theorem cliffG_mem_commutant : ∀ S ∈ cliffG k l A H Y, S ∈ (diracSystem k l A H Y).commutant := by
  have hg : ∀ j, gOp k l A H Y j ∈ (diracSystem k l A H Y).commutant := fun j i => by
    have e : cliffOp (k + l) (stdVec (Fin.natAdd k j)) * dcCliff k l i =
        dcCliff k l i * -cliffOp (k + l) (stdVec (Fin.natAdd k j)) := by
      rw [dcCliff, mul_smul_comm, smul_mul_assoc, mul_neg,
        dcCliffOp_anticomm_of_ne (dcNatAdd_ne_castAdd j i), smul_neg]
    change gOp k l A H Y j * dcRho k l A H Y (dcCliff k l i) =
      dcRho k l A H Y (dcCliff k l i) * grading (gOp k l A H Y j)
    rw [(isOdd_gOp (k := k) (A := A) (H := H) (Y := Y) j).grading_eq, ← map_neg, ← map_mul,
      ← map_mul, e]
  rintro S ⟨j, rfl | rfl⟩
  · exact hg j
  · exact (diracSystem k l A H Y).commutant.neg_mem (hg j)

/-- Vault `clifford_dirac_construction_properties`, item 1: the elements of `G` graded-commute
with all values `Ψ^♮(f)(x)`. -/
theorem gradedCommutesWith_coeffForm_cliffG (Ψ : CliffDatum k l A H Y) :
    ∀ S ∈ cliffG k l A H Y, ∀ f x, GradedCommutesWith (coeffForm Ψ f x) S := by
  rintro S ⟨j, rfl | rfl⟩ f x
  · exact gradedCommutesWith_coeffForm Ψ f x _
  · exact (gradedCommutesWith_coeffForm Ψ f x _).neg_right

/-- Vault `clifford_dirac_construction_properties`, item 1: the asymptotic graded sum
`σ^{Ψ^♮}` has lifts `(χ_t)` with values in `K^G`. -/
theorem exists_isLift_dcKG (Ψ : CliffDatum k l A H Y) :
    ∃ χt : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG k l A H Y).Carrier),
      IsLift ((BoundedPath.map (dcKG k l A H Y).incl).comp χt)
        ((diracSystem k l A H Y).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ)) :=
  (diracSystem k l A H Y).exists_isLift_compactCommutant _ (coeffForm_mem_commutant Ψ)
    (coeffForm_mem_compacts Ψ) cliffG_mem_commutant (gradedCommutesWith_coeffForm_cliffG Ψ)

end Datum

/-! ### The reshuffling unitary `E' ≅ Λ_l ⊗ H'` (the Hilbert-space part of `𝗏`) -/

section Reshuffle

/-- `(1 ⊗ W)(1 ⊗̂ T)(1 ⊗ W)⁻¹ = 1 ⊗̂ W T W⁻¹`. -/
lemma dcModuleUnitary_conj_oneTensor {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]
    {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    [CompleteSpace F] [GradedHilbertModule B F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [SMul Bᵐᵒᵖ F'] [CStarModule Bᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule B F']
    (W : EvenUnitary B F F') (T : 𝓛[B](F)) :
    (moduleUnitary B K W).conj (oneTensor B K F T) = oneTensor B K F' (W.conj T) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    rw [oneTensor_tmul', EvenUnitary.map_add, moduleUnitary_tmul, moduleUnitary_tmul,
      moduleUnitary_tmul, oneTensor_tmul', ← GradedHom.map_grading W.conj T,
      EvenUnitary.conj_apply_apply, EvenUnitary.conj_apply_apply]

variable (k l : ℕ) (H : GHilb ℂ)

/-- `E' = L²(ℝᵏ) ⊗ E = L²(ℝᵏ) ⊗ (Λ_{k+l} ⊗ H)`. -/
abbrev dcE' : Type := L2H k ⊗ᴴ[ℂ] dcE k l H

/-- `H' = L²(ℝᵏ) ⊗ (Λ_k ⊗ H)`. -/
abbrev dcH' : GHilb ℂ := GHilb.of (L2H k ⊗ᴴ[ℂ] (ExtH k ⊗ᴴ[ℂ] H))

/-- The even unitary `E' → Λ_l ⊗ H'`,
`ξ ⊗ (λ ⊗ h) ↦ (1 ⊗ 𝗃⁻¹ ⊗ 1)`, followed by associativity and the flips moving `Λ_l` to the front
(vault `clifford_dirac_construction`, item 3: the Hilbert-space part of `𝗏`). -/
def dcShuffle : EvenUnitary ℂ (dcE' k l H) (ExtH l ⊗ᴴ[ℂ] dcH' k H) :=
  (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
    (extSumUnitary k l).symm)).trans
  ((moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)).trans
  ((moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H)).trans
    (flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H))))

variable {k l H}

/-- `𝗃⁻¹ ĉ(e_{k+j}) 𝗃 = 1 ⊗̂ ĉ(e_j)`. -/
lemma extSumUnitary_symm_conj_natAdd (j : Fin l) :
    (extSumUnitary k l).symm.conj (cliffOp (k + l) (stdVec (Fin.natAdd k j))) =
      oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l (stdVec j)) :=
  EvenUnitary.symm_conj_eq_of_conj_eq _ (extSumUnitary_conj_oneTensor_stdVec j)

/-- The reshuffling unitary turns `1 ⊗ (ĉ(e_{k+j}) ⊗ 1)` on `E'` into `ĉ(e_j) ⊗ 1` on
`Λ_l ⊗ H'` (vault `clifford_dirac_construction_properties_proof`, item 2). -/
theorem dcShuffle_conj (j : Fin l) :
    (dcShuffle k l H).conj (oneTensor ℂ (L2H k) (dcE k l H)
        (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j))))) =
      tensorOne ℂ (ExtH l) (dcH' k H) (cliffOp l (stdVec j)) := by
  have h1 : (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
      (extSumUnitary k l).symm)).conj (oneTensor ℂ (L2H k) (dcE k l H)
        (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j))))) =
      oneTensor ℂ (L2H k) ((ExtH k ⊗ᴴ[ℂ] ExtH l) ⊗ᴴ[ℂ] H)
        (tensorOne ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) H (oneTensor ℂ (ExtH k) (ExtH l)
          (cliffOp l (stdVec j)))) :=
    (dcModuleUnitary_conj_oneTensor _ _).trans (congrArg _
      ((unitaryTensor_conj_tensorOne ℂ _ _).trans
        (congrArg _ (extSumUnitary_symm_conj_natAdd j))))
  have h2 : (moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)).conj
      (oneTensor ℂ (L2H k) ((ExtH k ⊗ᴴ[ℂ] ExtH l) ⊗ᴴ[ℂ] H)
        (tensorOne ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) H (oneTensor ℂ (ExtH k) (ExtH l)
          (cliffOp l (stdVec j))))) =
      oneTensor ℂ (L2H k) (ExtH k ⊗ᴴ[ℂ] (ExtH l ⊗ᴴ[ℂ] H))
        (oneTensor ℂ (ExtH k) (ExtH l ⊗ᴴ[ℂ] H) (tensorOne ℂ (ExtH l) H (cliffOp l (stdVec j)))) :=
    (dcModuleUnitary_conj_oneTensor _ _).trans (congrArg _ (assoc_conj_tensorOne_oneTensor ℂ _))
  have h3 : (moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H)).conj
      (oneTensor ℂ (L2H k) (ExtH k ⊗ᴴ[ℂ] (ExtH l ⊗ᴴ[ℂ] H))
        (oneTensor ℂ (ExtH k) (ExtH l ⊗ᴴ[ℂ] H) (tensorOne ℂ (ExtH l) H (cliffOp l (stdVec j))))) =
      oneTensor ℂ (L2H k) (ExtH l ⊗ᴴ[ℂ] (ExtH k ⊗ᴴ[ℂ] H))
        (tensorOne ℂ (ExtH l) (ExtH k ⊗ᴴ[ℂ] H) (cliffOp l (stdVec j))) :=
    (dcModuleUnitary_conj_oneTensor _ _).trans (congrArg _ (flip_conj_oneTensor_tensorOne ℂ _))
  have h4 : (flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H)).conj
      (oneTensor ℂ (L2H k) (ExtH l ⊗ᴴ[ℂ] (ExtH k ⊗ᴴ[ℂ] H))
        (tensorOne ℂ (ExtH l) (ExtH k ⊗ᴴ[ℂ] H) (cliffOp l (stdVec j)))) =
      tensorOne ℂ (ExtH l) (L2H k ⊗ᴴ[ℂ] (ExtH k ⊗ᴴ[ℂ] H)) (cliffOp l (stdVec j)) :=
    flip_conj_oneTensor_tensorOne ℂ _
  exact (EvenUnitary.conj_trans _ _ _).trans ((congrArg _ h1).trans
    ((EvenUnitary.conj_trans _ _ _).trans ((congrArg _ h2).trans
      ((EvenUnitary.conj_trans _ _ _).trans ((congrArg _ h3).trans h4)))))

end Reshuffle

/-! ### The transport of lifts `α̂` -/

section AlphaHat

variable (k l : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] (H : GHilb ℂ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- The inverse associativity unitary `𝖺' : L²(ℝᵏ) ⊗ F → E' ⊗ C_Y`. -/
abbrev dcAssocL :
    EvenUnitary C₀(Y, A) (L2F C₀(Y, A) (dcF k l A H Y) k) (dcE' k l H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) :=
  (HilbTensor.assoc C₀(Y, A) (L2H k) (dcE k l H) C₀(Y, A)).symm

/-- The even unitary `𝗏 : E' ⊗ A → Λ_l ⊗ (H' ⊗ A)`: the reshuffling `E' ≅ Λ_l ⊗ H'` tensored with
`A`, followed by associativity. -/
abbrev dcV : EvenUnitary A (dcE' k l H ⊗ᴴ[A] A) (ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)) :=
  (InteriorTensor.unitaryTensor (scalarHom A A) (dcShuffle k l H)).trans
    (HilbTensor.assoc A (ExtH l) (dcH' k H) A)

/-- `X ↦ (y ↦ 𝗏 Π_{E'}(𝖺' X 𝖺'⁻¹)(y) 𝗏⁻¹)` on all compact operators of `L²(ℝᵏ) ⊗ F`. -/
def alphaHatK : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k) →⋆ᵍ
    C₀(Y, 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) :=
  (C0.map (dcV k l A H).toIsometry.embCompacts).comp
    ((piFam (dcE' k l H)).comp (dcAssocL k l A H Y).toIsometry.embCompacts)

/-- The inclusion `K^G → 𝒦_{C_Y}(L²(ℝᵏ) ⊗ F)`. -/
abbrev dcKGToCompacts :
    (dcKG k l A H Y).Carrier →⋆ᵍ 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k) :=
  (𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)).codRestrict (dcKG k l A H Y).incl
    fun T => T.2.2

variable {k l A H Y}

lemma dcAssocL_conj_idT (j : Fin l) :
    (dcAssocL k l A H Y).conj (idT (k := k) (gOp k l A H Y j)) =
      tensorOne C₀(Y, A) (dcE' k l H) C₀(Y, A) (oneTensor ℂ (L2H k) (dcE k l H)
        (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j))))) :=
  EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_tensorOne_oneTensor C₀(Y, A) _)

lemma dcV_conj (j : Fin l) :
    (dcV k l A H).conj (tensorOne A (dcE' k l H) A (oneTensor ℂ (L2H k) (dcE k l H)
        (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j)))))) =
      cliffTensor A (dcH' k H ⊗ᴴ[A] A) l (stdVec j) :=
  (EvenUnitary.conj_trans _ _ _).trans ((congrArg _ ((unitaryTensor_conj_tensorOne A _ _).trans
    (congrArg _ (dcShuffle_conj j)))).trans (assoc_conj_tensorOne_tensorOne A _))

lemma coe_alphaHatK_apply (X : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) (y : Y) :
    (alphaHatK k l A H Y X y : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) =
      (dcV k l A H).conj (piFam (dcE' k l H)
        ((dcAssocL k l A H Y).toIsometry.embCompacts X) y : 𝓛[A](dcE' k l H ⊗ᴴ[A] A)) :=
  EvenUnitary.embCompacts_toIsometry _ _

/-- Vault `clifford_dirac_construction_properties`, item 2: for `X ∈ K^G` the values of
`α̂(X)` graded-commute with all `ĉ(e_j) ⊗ 1`, `j ≤ l`, i.e. lie in `𝒦^{H'}_{l,A}`. -/
theorem alphaHatK_mem (X : (dcKG k l A H Y).Carrier) (y : Y) :
    (alphaHatK k l A H Y (dcKGToCompacts k l A H Y X) y :
      𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) ∈ cliffCompacts (dcH' k H) A l := by
  refine mem_cliffCompactsGen_iff_basis.2 ⟨(alphaHatK k l A H Y _ y).2, fun j => ?_⟩
  refine (GradedCommutesWith.iff_of_isOdd (isOdd_cliffTensor A _ _)).1 ?_
  have h1 : GradedCommutesWith ((dcKG k l A H Y).incl X) (idT (k := k) (gOp k l A H Y j)) :=
    (mem_compactCommutant.1 X.2).1 _ ⟨j, Or.inl rfl⟩
  have h2 : GradedCommutesWith (((dcAssocL k l A H Y).toIsometry.embCompacts
      (dcKGToCompacts k l A H Y X) : 𝒦[C₀(Y, A)](dcE' k l H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
        𝓛[C₀(Y, A)](dcE' k l H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)))
      (tensorOne C₀(Y, A) (dcE' k l H) C₀(Y, A) (oneTensor ℂ (L2H k) (dcE k l H)
        (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j)))))) :=
    (congrArg₂ GradedCommutesWith (EvenUnitary.embCompacts_toIsometry _ _).symm
      (dcAssocL_conj_idT j)).mp (h1.map (dcAssocL k l A H Y).conj)
  have h3 := (gradedCommutesWith_tensorOne_iff _
    (Or.inr (((isOdd_cliffOp _).map (tensorOne ℂ (ExtH (k + l)) H)).map
      (oneTensor ℂ (L2H k) (dcE k l H))))).1 h2 y
  exact (congrArg₂ GradedCommutesWith (coe_alphaHatK_apply _ y).symm (dcV_conj j)).mp
    (h3.map (dcV k l A H).conj)

variable (k l A H Y)

/-- Vault `clifford_dirac_construction`, item 3: `X ↦ α̂(X)`, `K^G → C₀(Y, 𝒦^{H'}_{l,A})`,
`α̂(X)(y) = 𝗏 Π_{E'}(𝖺' X 𝖺'⁻¹)(y) 𝗏⁻¹`, a graded ⋆-homomorphism. -/
def alphaHatHom : (dcKG k l A H Y).Carrier →⋆ᵍ C₀(Y, (cliffCompacts (dcH' k H) A l).Carrier) :=
  C0.liftSub (cliffCompacts (dcH' k H) A l)
    ((C0.map (𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))).incl).comp
      ((alphaHatK k l A H Y).comp (dcKGToCompacts k l A H Y)))
    alphaHatK_mem

variable {k l A H Y}

/-- Vault `clifford_dirac_construction`, item 3: for a graded ⋆-homomorphism `χ : 𝒮 → K^G`,
`α̂(χ)(f)(y) = 𝗏 Π_{E'}(𝖺' χ(f) 𝖺'⁻¹)(y) 𝗏⁻¹`; by `clifford_dirac_construction_properties`,
item 2, a graded ⋆-homomorphism `𝒮 → C₀(Y, 𝒦^{H'}_{l,A})` (for `Y = ℝˡ` an `l`-family on `H'`). -/
def alphaHat (χ : 𝒮 →⋆ᵍ (dcKG k l A H Y).Carrier) :
    𝒮 →⋆ᵍ C₀(Y, (cliffCompacts (dcH' k H) A l).Carrier) :=
  (alphaHatHom k l A H Y).comp χ

/-- The value formula of `α̂`. -/
theorem incl_alphaHat_apply (χ : 𝒮 →⋆ᵍ (dcKG k l A H Y).Carrier) (f : 𝒮) (y : Y) :
    (cliffCompacts (dcH' k H) A l).incl (alphaHat χ f y) =
      (dcV k l A H).conj (piFam (dcE' k l H) ((dcAssocL k l A H Y).toIsometry.embCompacts
        (dcKGToCompacts k l A H Y (χ f))) y : 𝓛[A](dcE' k l H ⊗ᴴ[A] A)) :=
  coe_alphaHatK_apply _ y

end AlphaHat

/-! ### Lifts in `K^G`, the class `[α̂(χ_t)]_l` and its independence of lift and time -/

section Lifts

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- `σ^{Ψ^♮}` factors through `𝔄(K^G)` (vault `asymptotic_algebra_of_subalgebras`, item 3). -/
theorem exists_diracSumKG (Ψ : CliffDatum k l A H Y) :
    ∃ σ : 𝒮 →⋆ᵍ 𝔄 (dcKG k l A H Y).Carrier,
      (AsymptoticAlgebra.map (dcKG k l A H Y).incl).comp σ =
        (diracSystem k l A H Y).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ) :=
  AsymptoticAlgebra.exists_map_comp_eq _ GradedSubalgebra.incl_injective _
    ((diracSystem k l A H Y).diracSum_mem_range_compactCommutant _ (coeffForm_mem_commutant Ψ)
      (coeffForm_mem_compacts Ψ) cliffG_mem_commutant (gradedCommutesWith_coeffForm_cliffG Ψ))

/-- `σ^{Ψ^♮}` as a graded ⋆-homomorphism `𝒮 → 𝔄(K^G)`. -/
def diracSumKG (Ψ : CliffDatum k l A H Y) : 𝒮 →⋆ᵍ 𝔄 (dcKG k l A H Y).Carrier :=
  (exists_diracSumKG Ψ).choose

theorem map_incl_comp_diracSumKG (Ψ : CliffDatum k l A H Y) :
    (AsymptoticAlgebra.map (dcKG k l A H Y).incl).comp (diracSumKG Ψ) =
      (diracSystem k l A H Y).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ) :=
  (exists_diracSumKG Ψ).choose_spec

/-- A lift of `σ^{Ψ^♮}` with values in `K^G` is a lift of `σ^{Ψ^♮} : 𝒮 → 𝔄(K^G)`. -/
theorem isLift_dcKG_iff (Ψ : CliffDatum k l A H Y)
    (χt : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG k l A H Y).Carrier)) :
    IsLift ((BoundedPath.map (dcKG k l A H Y).incl).comp χt)
        ((diracSystem k l A H Y).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ)) ↔
      IsLift χt (diracSumKG Ψ) := by
  rw [← map_incl_comp_diracSumKG Ψ]
  exact isLift_map_iff _ GradedSubalgebra.incl_injective χt _

end Lifts

section Families

variable (k l : ℕ)

/-- The homeomorphism `ℝᵏ × ℝˡ ≅ ℝ^{k+l}`, `(x, y) ↦ (x, y)` (`appendVec`). -/
def appendHomeo : V k × V l ≃ₜ V (k + l) where
  toFun p := appendVec p.1 p.2
  invFun v :=
    (WithLp.toLp 2 fun i => v (Fin.castAdd l i), WithLp.toLp 2 fun j => v (Fin.natAdd k j))
  left_inv p := by
    obtain ⟨x, y⟩ := p
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun j => ?_)
    · exact Analysis.Exterior.appendVec_castAdd x y i
    · exact Analysis.Exterior.appendVec_natAdd x y j
  right_inv v := PiLp.ext fun i => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact Analysis.Exterior.appendVec_castAdd _ _ a
    · exact Analysis.Exterior.appendVec_natAdd _ _ b
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.append_left]
      exact (PiLp.continuous_apply 2 _ a).comp continuous_fst
    · simp only [Fin.append_right]
      exact (PiLp.continuous_apply 2 _ b).comp continuous_snd
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      PiLp.continuous_apply 2 _ (Fin.castAdd l i))).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      PiLp.continuous_apply 2 _ (Fin.natAdd k j)))

@[simp] lemma appendHomeo_apply (x : V k) (y : V l) : appendHomeo k l (x, y) = appendVec x y :=
  rfl

variable {k l} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H : GHilb ℂ}

/-- Vault `clifford_dirac_construction`, item 1: a `(k+l)`-family `Ψ` on `H` as a Clifford datum
of type `(k, l; ℝˡ)`, `Ψ(f)(x, y) = Ψ(f)((x, y))` (via `ℝᵏ × ℝˡ ≅ ℝ^{k+l}`). -/
def famDatum (Ψ : CliffFamily H A (k + l)) : CliffDatum k l A H (V l) :=
  (C0.pullbackHomeomorph _ (appendHomeo k l)).comp Ψ

@[simp] lemma famDatum_apply (Ψ : CliffFamily H A (k + l)) (f : 𝒮) (x : V k) (y : V l) :
    famDatum Ψ f (x, y) = Ψ f (appendVec x y) := rfl

variable (k l A H)

/-- The carrier `H' ⊗ (𝒞_l ⊗̂ A)` of the classes `[α̂(χ_t)]_l`. -/
abbrev dcG : GHilb (cliffCoeffAlg A l) :=
  GHilb.of (dcH' k H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)

/-- The graded ⋆-homomorphism `Θ_{H'}⁻¹ ∘ α̂ : K^G → 𝒦_B(H' ⊗ B)`, `B = 𝒞_l ⊗̂ A`, for `Y = ℝˡ`. -/
def alphaBridge : (dcKG k l A H (V l)).Carrier →⋆ᵍ 𝒦[cliffCoeffAlg A l](dcG k l A H) :=
  (cliffBridgeInv (dcH' k H) A l).comp (alphaHatHom k l A H (V l))

variable {k l A H}

/-- The class `[α̂(χ_t)]_l ∈ K_l(A)` of a Clifford datum of type `(k, l; ℝˡ)`, defined as the
Cayley class of `Θ_{H'}⁻¹ ∘ α̂ ∘ σ^{Ψ^♮}` (it is computed by every lift at every time:
`cliffFamilyClass_alphaHat`). -/
def alphaClass (Ψ : CliffDatum k l A H (V l)) : K (cliffCoeffAlg A l) :=
  cayleyClass (dcG k l A H) ((AsymptoticAlgebra.map (alphaBridge k l A H)).comp (diracSumKG Ψ))

/-- `[α̂(χ_t)]_l` is the class `alphaClass Ψ`, for every lift `(χ_t)` of `σ^{Ψ^♮}` with values
in `K^G` and every time `t`. -/
theorem cliffFamilyClass_alphaHat (Ψ : CliffDatum k l A H (V l))
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG k l A H (V l)).Carrier)}
    (h : IsLift ((BoundedPath.map (dcKG k l A H (V l)).incl).comp χt)
      ((diracSystem k l A H (V l)).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ)))
    (t : Ray) :
    cliffFamilyClass (alphaHat ((BoundedPath.eval t).comp χt)) = alphaClass Ψ := by
  have e : cliffFamilyCycleHom (dcH' k H) A l (alphaHat ((BoundedPath.eval t).comp χt)) =
      (BoundedPath.eval t).comp ((BoundedPath.map (alphaBridge k l A H)).comp χt) :=
    GradedHom.ext fun _ => rfl
  exact (congrArg (fun φ => K.mk (⟨dcG k l A H, φ⟩ : KTheory.Cycle (cliffCoeffAlg A l))) e).trans
    (cayleyClass_eq (F := dcG k l A H)
      (((isLift_dcKG_iff Ψ χt).1 h).map (alphaBridge k l A H)) t).symm

/-- Vault `clifford_dirac_construction_properties`, item 3: for `Y = ℝˡ`, any two lifts
`(χ_t)`, `(χ'_t)` of `σ^{Ψ^♮}` with values in `K^G` and all times `t`, `t'`,
`[α̂(χ_t)]_l = [α̂(χ'_{t'})]_l` in `K_l(A) = K(𝒞_l ⊗̂ A)`. -/
theorem cliffFamilyClass_alphaHat_eq (Ψ : CliffDatum k l A H (V l))
    {χt χt' : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG k l A H (V l)).Carrier)}
    (h : IsLift ((BoundedPath.map (dcKG k l A H (V l)).incl).comp χt)
      ((diracSystem k l A H (V l)).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ)))
    (h' : IsLift ((BoundedPath.map (dcKG k l A H (V l)).incl).comp χt')
      ((diracSystem k l A H (V l)).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ)))
    (t t' : Ray) :
    cliffFamilyClass (alphaHat ((BoundedPath.eval t).comp χt)) =
      cliffFamilyClass (alphaHat ((BoundedPath.eval t').comp χt')) :=
  (cliffFamilyClass_alphaHat Ψ h t).trans (cliffFamilyClass_alphaHat Ψ h' t').symm

/-- `s ↦ σ^{Ψ_s^♮}(f) ∈ 𝔄(K^G)` is continuous if `s ↦ Ψ_s(f)` is. -/
theorem continuous_diracSumKG {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {Z : Type*} [TopologicalSpace Z] (Ψ : Z → CliffDatum k l A H Y)
    (hΨ : ∀ f, Continuous fun s => Ψ s f) (f : 𝒮) : Continuous fun s => diracSumKG (Ψ s) f :=
  continuous_of_continuous_map _ GradedSubalgebra.incl_injective <|
    (continuous_congr fun s => (DFunLike.congr_fun (map_incl_comp_diracSumKG (Ψ s)) f).symm).1
      ((diracSystem k l A H Y).continuous_diracSum (fun s => coeffForm (Ψ s))
        (fun b => (gradedHom_continuous (coeffFormHom k l A H Y)).comp (hΨ b))
        (fun s => coeffForm_mem_commutant (Ψ s)) f)

/-- Homotopy invariance (descent hypothesis for the Dirac map): if `s ↦ Ψ_s(f)` is continuous for
the supremum norm, then `alphaClass Ψ_0 = alphaClass Ψ_1`. -/
theorem alphaClass_eq_of_homotopy (Ψ : unitInterval → CliffDatum k l A H (V l))
    (hΨ : ∀ f, Continuous fun s => Ψ s f) : alphaClass (Ψ 0) = alphaClass (Ψ 1) :=
  cayleyClass_eq_of_homotopy (dcG k l A H)
    (fun s => (AsymptoticAlgebra.map (alphaBridge k l A H)).comp (diracSumKG (Ψ s))) fun f =>
    (gradedHom_continuous (AsymptoticAlgebra.map (alphaBridge k l A H))).comp
      (continuous_diracSumKG Ψ hΨ f)

/-- The class `J(Ψ) = [α̂(χ_t)]_l` of a `(k+l)`-family (vault `clifford_dirac_map_well_defined`). -/
def familyAlphaClass (Ψ : CliffFamily H A (k + l)) : K (cliffCoeffAlg A l) :=
  alphaClass (famDatum Ψ)

/-- Homotopy invariance of `J` (descent hypothesis `h2` of `cliffFamilyClass_descent`). -/
theorem familyAlphaClass_eq_of_homotopy (Ψ : unitInterval → CliffFamily H A (k + l))
    (hΨ : ∀ f, Continuous fun s => Ψ s f) :
    familyAlphaClass (Ψ 0) = familyAlphaClass (Ψ 1) :=
  alphaClass_eq_of_homotopy (fun s => famDatum (Ψ s)) fun f =>
    (gradedHom_continuous (C0.pullbackHomeomorph _ (appendHomeo k l))).comp (hΨ f)

/-- `g ∘ 0 = 0`. -/
lemma dcComp_zero {X Y Z : Type*} [NonUnitalCStarAlgebra X] [Grading X] [NonUnitalCStarAlgebra Y]
    [Grading Y] [NonUnitalCStarAlgebra Z] [Grading Z] (g : Y →⋆ᵍ Z) :
    g.comp (0 : X →⋆ᵍ Y) = 0 :=
  GradedHom.ext fun _ => map_zero g

/-- The graded sum with the zero homomorphism vanishes (vault `graded_sum_properties`,
item 4). -/
lemma dcGradedSum_eq_zero_of_right {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]
    (φ ψ : 𝒮 →⋆ᵍ C) (h : GradedHom.GradedCommute φ ψ) (hψ : ψ = 0) : gradedSum φ ψ h = 0 := by
  subst hψ
  exact gradedHom_ext_of_u_v ((gradedSum_u φ 0 h).trans (mul_zero (φ u)))
    ((gradedSum_v φ 0 h).trans (by
      change φ v * 0 + φ u * 0 = 0
      rw [mul_zero, mul_zero, add_zero]))

/-- `σ^0 = 0`. -/
lemma dcDiracSum_eq_zero {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    (δ : CliffordSystem k C F) {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hΨ : Ψ = 0) : δ.diracSum Ψ hc = 0 := by
  subst hΨ
  exact dcGradedSum_eq_zero_of_right _ _ _ (dcComp_zero _)

/-- `σ^{0^♮} = 0` in `𝔄(K^G)`. -/
theorem diracSumKG_zero {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] :
    diracSumKG (0 : CliffDatum k l A H Y) = 0 :=
  map_comp_injective _ GradedSubalgebra.incl_injective ((map_incl_comp_diracSumKG 0).trans
    ((dcDiracSum_eq_zero _ _ (dcComp_zero (coeffFormHom k l A H Y))).trans (dcComp_zero _).symm))

/-- `J(0) = 0` (descent hypothesis `h0` of `cliffFamilyClass_descent`). -/
theorem alphaClass_zero : alphaClass (0 : CliffDatum k l A H (V l)) = 0 :=
  (congrArg (fun σ => cayleyClass (dcG k l A H) ((AsymptoticAlgebra.map (alphaBridge k l A H)).comp
    σ)) diracSumKG_zero).trans ((congrArg (cayleyClass _) (dcComp_zero _)).trans
      (cayleyClass_zero _))

/-- `J(0) = 0` for families. -/
theorem familyAlphaClass_zero : familyAlphaClass (0 : CliffFamily H A (k + l)) = 0 := by
  have h : famDatum (0 : CliffFamily H A (k + l)) = 0 := dcComp_zero _
  change alphaClass (famDatum 0) = 0
  rw [h]
  exact alphaClass_zero

end Families

/-! ### Slices (properties, item 4) -/

section Slices

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- `α̂ : K^G → C₀(Y, 𝒦^{H'}_{l,A})` is injective (it is assembled from ⋆-isomorphisms and
conjugations by unitaries). -/
theorem alphaHatHom_injective : Function.Injective (alphaHatHom k l A H Y) := by
  intro X X' h
  have h2 : dcKGToCompacts k l A H Y X = dcKGToCompacts k l A H Y X' :=
    EvenIsometry.embCompacts_injective (dcAssocL k l A H Y).toIsometry
      (piFam_injective (K := dcE' k l H) (ZeroAtInftyContinuousMap.ext fun y =>
        EvenIsometry.embCompacts_injective (dcV k l A H).toIsometry (Subtype.ext
          (congrArg (fun F : C₀(Y, (cliffCompacts (dcH' k H) A l).Carrier) =>
            (cliffCompacts (dcH' k H) A l).incl (F y)) h))))
  exact Subtype.ext (show X.1 = X'.1 from
    congrArg (fun T : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k) =>
      (T : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k))) h2)

/-- Uniqueness in vault `clifford_dirac_construction_properties`, item 4: a graded
⋆-homomorphism `χ : 𝒮 → K^G` is determined by `α̂(χ)`. -/
theorem alphaHat_injective {χ χ' : 𝒮 →⋆ᵍ (dcKG k l A H Y).Carrier}
    (h : ∀ f y, alphaHat χ f y = alphaHat χ' f y) : χ = χ' :=
  GradedHom.ext fun f => alphaHatHom_injective (ZeroAtInftyContinuousMap.ext (h f))

variable (k) in
/-- The proper map `ℝᵏ × ℝˡ → ℝᵏ × ([0, 1] × ℝˡ)`, `(x, y) ↦ (x, (s, y))`. -/
def dcSliceMap (s : unitInterval) : CocompactMap (V k × V l) (V k × (unitInterval × V l)) :=
  C0.properMap (fun p => (p.1, (s, p.2)))
    (Topology.IsClosedEmbedding.isProperMap
      ((Topology.IsClosedEmbedding.of_isEmbedding_isClosedMap Topology.IsEmbedding.id
        IsClosedMap.id).prodMap
        (Topology.IsClosedEmbedding.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight s)
          (isClosedMap_prodMk_left s))))

/-- Vault `clifford_dirac_construction_properties`, item 4: the slice `Ψ_s(f)(x, y) =
Ψ(f)(x, (s, y))` of a Clifford datum of type `(k, l; [0, 1] × ℝˡ)`, a datum of type
`(k, l; ℝˡ)` (equivalently a `(k+l)`-family on `H`). -/
def sliceDatum (Ψ : CliffDatum k l A H (unitInterval × V l)) (s : unitInterval) :
    CliffDatum k l A H (V l) :=
  (C0.pullback _ (dcSliceMap k s)).comp Ψ

@[simp] lemma sliceDatum_apply (Ψ : CliffDatum k l A H (unitInterval × V l)) (s : unitInterval)
    (f : 𝒮) (x : V k) (y : V l) : sliceDatum Ψ s f (x, y) = Ψ f (x, (s, y)) := rfl

/-- Vault `clifford_dirac_construction_properties`, item 4 (continuity): for
`χ : 𝒮 → K^G` over `Y = [0, 1] × ℝˡ`, `s ↦ (y ↦ α̂(χ)(f)(s, y))` is continuous for the supremum
norm. -/
theorem continuous_alphaHat_slice (χ : 𝒮 →⋆ᵍ (dcKG k l A H (unitInterval × V l)).Carrier)
    (f : 𝒮) : Continuous fun s => C0curry (alphaHat χ f) s :=
  (C0curry (alphaHat χ f)).continuous

/-- Vault `clifford_dirac_construction_properties`, item 4 (continuity of the slices): if
`α̂(χ^{(s)})(f)(y) = α̂(χ)(f)(s, y)` for all `s`, then `s ↦ α̂(χ^{(s)})(f)` is continuous. -/
theorem continuous_alphaHat_of_slice (χ : 𝒮 →⋆ᵍ (dcKG k l A H (unitInterval × V l)).Carrier)
    (χs : unitInterval → 𝒮 →⋆ᵍ (dcKG k l A H (V l)).Carrier)
    (hχs : ∀ s f y, alphaHat (χs s) f y = alphaHat χ f (s, y)) (f : 𝒮) :
    Continuous fun s => alphaHat (χs s) f := by
  have e : (fun s => alphaHat (χs s) f) = fun s => C0curry (alphaHat χ f) s :=
    funext fun s => ZeroAtInftyContinuousMap.ext fun y => hχs s f y
  rw [e]
  exact continuous_alphaHat_slice χ f

end Slices

end IndexTheory.Bott
