/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.ModuleDirac
public import IndexTheory.Bott.DiracMorphism

@[expose] public section

/-!
# Transporting the oscillator operators to `L²(ℝᵏ) ⊗ (Λ_k ⊗ F')`

Vault: `proofs/dirac_bott_identity_proof.md` ("Data" and "Step 1"), for
`statements/dirac_bott_identity.md`; it uses `statements/hilbert_space_tensor_identities.md`
(item 1), `definitions/dilated_dirac_and_clifford_operators.md`,
`definitions/module_dirac_operators.md` and `statements/vector_valued_multiplication_operators.md`.
Plain (complex) versions only.

The analysis files (`Analysis/OscillatorFactorization.lean`) work on the Mathlib Hilbert space
`ℋ_k = L²(ℝᵏ, Λ_k) = Lp (Λ k) 2 volume`; the module files (`Bott/ModuleDirac.lean`) work on
`L²(ℝᵏ) ⊗ F` for a graded Hilbert module `F`. This file identifies the two for `F = Λ_k ⊗ F'`.

## Main definitions

* `L2ExtH k`: `ℋ_k` with the pointwise grading, the carrier of `GHilb.L2Exterior k`.
* `l2ExtUnitary k`: the even unitary `𝖻 : L²(ℝᵏ) ⊗ Λ_k ≅ ℋ_k`, `ξ ⊗ e ↦ (x ↦ ξ(x) e)`
  (`l2ExtUnitary_tmul`).
* `bridgeUnitary C F' k`: the even unitary
  `𝖺 = (𝖻 ⊗ 1) ∘ assoc⁻¹ : L²(ℝᵏ) ⊗ (Λ_k ⊗ F') ≅ ℋ_k ⊗ F'`, `ξ ⊗ (e ⊗ x) ↦ (ξ e) ⊗ x`
  (`bridgeUnitary_tmul_tmul`). This is the vault's `𝖺` (the inverse of the associativity unitary,
  composed with the identification `L²(ℝᵏ) ⊗ Λ_k = ℋ_k`).
* `symbSystem C F' hL hanti`: for a Clifford symbol `L` (`OscFactor.IsCliffordSymbol`), the Clifford
  system `(L(e_j) ⊗ 1)_j` on `Λ_k ⊗ F'`. The two instances are
  `cliffSystemOf k C F'` (`δ_j = (i ĉ(e_j)) ⊗ 1`, the Clifford system of
  `statements/dirac_bott_identity.md`) and `posSystemOf k C F'` (`c(e_j) ⊗ 1`).
* `betaSymbHom k C F' t : 𝒮 →⋆ᵍ C₀(ℝᵏ, 𝓛_C(Λ_k ⊗ F'))`, `f ↦ (x ↦ f(c(x/t)) ⊗ 1)`
  (`betaSymbHom_apply`; it is `(posSystemOf k C F').diracSymbol t`), and
  `betaOp k C F' t = mulHom ∘ betaSymbHom`, `f ↦ M_{x ↦ f(c(x/t)) ⊗ 1}` (the vault's `β_t`).
* `oscTensorOne k C F'`: `X ↦ toAdjointable X ⊗ 1`, `(ℋ_k →L ℋ_k) →⋆ₙₐ 𝓛_C(ℋ_k ⊗ F')`
  (`oscTensorOne_apply`, by `rfl`).
* `c0MulRight k T`, `c0MulLeft k T`: `h ↦ (x ↦ h(x) T)`, `h ↦ (x ↦ T h(x))` on
  `C₀(ℝᵏ, 𝓛_C(F))`, bounded linear maps.

`L2ExtH k` is definitionally `Hk k` of `Bott/OscillatorCollapse.lean` (both are the carrier of
`GHilb.L2Exterior k`), so `oscHom k s` of that file composes with the identities below. The
oscillator calculus `g ↦ g(t⁻¹B)` as a graded ⋆-homomorphism is `oscHom` there (not repeated
here).

## Main statements (vault Step 1, first display, and the lemma `M_h (1 ⊗ T) = M_{hT}`)

* `bridge_conj_diracCalc`: `𝖺 f(D_t) 𝖺⁻¹ = f(D_t)^osc ⊗ 1` (`t > 0`).
* `bridge_conj_betaOp`: `𝖺 β_t(f) 𝖺⁻¹ = f(C_t) ⊗ 1` (`t ≠ 0`).
* General Clifford symbols: `bridge_conj_diracCalc_symb`, `bridge_conj_mulHom_diracSymbol`
  (`freqCalc`, `posCalc`), and `mulHom_diracSymbol_eq` (explicit formula for `M_{f(L/t)}`).
* `bridge_conj_idT_oneTensor`: `𝖺 (1 ⊗ (1 ⊗̂ T)) 𝖺⁻¹ = 1 ⊗̂ T`.
* `mulHom_mul_idT`, `idT_mul_mulHom`: `M_h (1 ⊗ T) = M_{hT}`, `(1 ⊗ T) M_h = M_{Th}`.
* Generators: `bridge_conj_ampl` (`X ⊗ 1 ↦ (X ⊗ 1) ⊗ 1`, e.g. `M_φ ⊗ 1`, `𝓕 ⊗ 1`),
  `bridge_conj_idT_tensorOne` (`1 ⊗ (S ⊗ 1) ↦ (1 ⊗ S) ⊗ 1`), `bridge_conj_mulHom_elem`
  (`M_{φ (S ⊗ 1)} ↦ (M_φ ⊗ S) ⊗ 1`), `bridge_conj_ampl_mul_idT`
  (`(X ⊗ 1)(1 ⊗ (S ⊗ 1)) ↦ (X ⊗ S) ⊗ 1`).
* `cliffSystemOf_eq`: for `F' = A`, `cliffSystemOf k A A = diracCliffSystem k A`.

## Deviations

* `C₀(ℝᵏ, 𝓛_C(F))` has no constant functions, so the vault's `hT` (`h ∈ C₀`, `T ∈ 𝓛_C(F)`) is
  the explicit function `c0MulRight k T h = (x ↦ h(x) T)`.
* `symbSystem` takes the Clifford relations of `L(e_j)` as a hypothesis `hanti` (discharged by
  `delta_anticomm`, `cSym_anticomm` for the two instances).
* The calculi `f ↦ f(D_t)^osc`, `f ↦ f(C_t)` of `OscillatorFactorization` take
  `f ∈ C₀(ℝ, ℂ)`; the module calculus takes `f ∈ 𝒮` (the type synonym `SpectralAlgebra` of
  `C₀(ℝ, ℂ)`); the statements use `(show C₀(ℝ, ℂ) from f)`.
* `t` is arbitrary real in the definitions; the identities assume `0 < t` (for `f(D_t)`) or
  `t ≠ 0` (for `β_t`).
* The transport identities are proved for a general Clifford symbol `L` (`freqCalc`, `posCalc`)
  and specialized to `c` and `d`.
-/

open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder RightActions TensorProduct

open MeasureTheory

noncomputable section

namespace IndexTheory.Bott

open IndexTheory.HilbertModules IndexTheory.KTheory HilbTensor
open IndexTheory.Analysis.FourierMult (mulOp rescaleC0_toBCF)

universe u

variable {k : ℕ}

/-! ### The identification `𝖻 : L²(ℝᵏ) ⊗ Λ_k ≅ ℋ_k` -/

section Scalar

/-- `ℋ_k = L²(ℝᵏ, Λ_k)` with the pointwise grading, as a graded Hilbert space (the carrier of
`GHilb.L2Exterior k`). -/
abbrev L2ExtH (k : ℕ) : Type :=
  ScalarHilb (Analysis.Oscillator.ℋ k) (HilbGrading.lp volume (HilbGrading.exterior k))

example : (GHilb.L2Exterior k : Type) = L2ExtH k := rfl

/-- `ξ ⊗ (v + w) = ξ ⊗ v + ξ ⊗ w` in `ℋ_k`. -/
lemma embL_add (v w : Analysis.Exterior.Λ k) (ξ : L2 k) :
    Analysis.OscFactor.embL (v + w) ξ =
      Analysis.OscFactor.embL v ξ + Analysis.OscFactor.embL w ξ := by
  refine Analysis.OscFactor.ext_coordL fun K => ?_
  rw [map_add, Analysis.OscFactor.coordL_embL, Analysis.OscFactor.coordL_embL,
    Analysis.OscFactor.coordL_embL, PiLp.add_apply, add_smul]

/-- `⟨ξ ⊗ v, η ⊗ w⟩ = ⟨ξ, η⟩ ⟨v, w⟩` in `ℋ_k`. -/
lemma inner_embL_embL (v w : Analysis.Exterior.Λ k) (ξ η : L2 k) :
    inner ℂ (Analysis.OscFactor.embL v ξ) (Analysis.OscFactor.embL w η) =
      inner ℂ ξ η * inner ℂ v w := by
  rw [Analysis.OscFactor.inner_eq_sum_coordL, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Analysis.OscFactor.coordL_embL, Analysis.OscFactor.coordL_embL, inner_smul_left,
    inner_smul_right, RCLike.inner_apply]
  ring

/-- `(ξ, e) ↦ ξ ⊗ e ∈ ℋ_k`. -/
def l2ExtBilin (k : ℕ) : L2H k →ₗ[ℂ] ExtH k →ₗ[ℂ] L2ExtH k :=
  LinearMap.mk₂ ℂ (fun ξ e => Analysis.OscFactor.embL (show Analysis.Exterior.Λ k from e)
      (show L2 k from ξ))
    (fun _ _ e => map_add (Analysis.OscFactor.embL (show Analysis.Exterior.Λ k from e)) _ _)
    (fun c _ e => map_smul (Analysis.OscFactor.embL (show Analysis.Exterior.Λ k from e)) c _)
    (fun _ _ _ => embL_add _ _ _)
    (fun c _ _ => Analysis.OscFactor.embL_smul c _ _)

/-- `ξ ⊗ e ↦ (x ↦ ξ(x) e)` on the algebraic tensor product `L²(ℝᵏ) ⊗ Λ_k`. -/
def l2ExtLinear (k : ℕ) : L2H k ⊗[ℂ] ExtH k →ₗ[ℂ] L2ExtH k := TensorProduct.lift (l2ExtBilin k)

lemma l2ExtLinear_tmul (ξ : L2H k) (e : ExtH k) :
    l2ExtLinear k (ξ ⊗ₜ e) =
      Analysis.OscFactor.embL (show Analysis.Exterior.Λ k from e) (show L2 k from ξ) := rfl

lemma l2ExtLinear_hinner (z w : L2H k ⊗[ℂ] ExtH k) :
    ⟪l2ExtLinear k z, l2ExtLinear k w⟫_[ℂ] =
      InteriorTensor.tinner (scalarHom ℂ (ExtH k)) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul ξ e =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul η e' =>
      rw [HilbTensor.tinner_tmul_tmul, l2ExtLinear_tmul, l2ExtLinear_tmul, smul_eq_mul]
      exact inner_embL_embL _ _ _ _

lemma l2ExtLinear_rightAct (c : ℂ) (z : L2H k ⊗[ℂ] ExtH k) :
    l2ExtLinear k (InteriorTensor.rightAct c z) = l2ExtLinear k z <• c := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul ξ e =>
    rw [InteriorTensor.rightAct_tmul, l2ExtLinear_tmul, l2ExtLinear_tmul]
    exact Analysis.OscFactor.embL_smul c _ _

lemma l2ExtLinear_gradingTensor (z : L2H k ⊗[ℂ] ExtH k) :
    l2ExtLinear k (InteriorTensor.gradingTensor ℂ ℂ z) =
      gradingOp (A := ℂ) (l2ExtLinear k z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := ℂ) (E := L2ExtH k)).map_add _ _).symm
  | tmul ξ e =>
    rw [InteriorTensor.gradingTensor_tmul, l2ExtLinear_tmul, l2ExtLinear_tmul]
    change Analysis.OscFactor.embL ((HilbGrading.exterior k).toCLM
        (show Analysis.Exterior.Λ k from e)) (show L2 k from ξ) =
      (HilbGrading.exterior k).toCLM.compLpL 2 volume
        (Analysis.OscFactor.embL (show Analysis.Exterior.Λ k from e) (show L2 k from ξ))
    rw [Analysis.OscFactor.compLpL_embL]

lemma dense_range_l2ExtLinear : Dense (Set.range (l2ExtLinear k)) := by
  have : Set.range (l2ExtLinear k) = Set.univ := by
    refine Set.eq_univ_of_forall fun η => ⟨∑ K, (show L2H k from
      Analysis.OscFactor.coordL K (show Analysis.Oscillator.ℋ k from η)) ⊗ₜ
        (show ExtH k from Analysis.Exterior.basisVec K), ?_⟩
    rw [map_sum]
    exact Analysis.OscFactor.sum_embL_coordL (show Analysis.Oscillator.ℋ k from η)
  rw [this]
  exact dense_univ

variable (k) in
/-- The even unitary `𝖻 : L²(ℝᵏ) ⊗ Λ_k ≅ ℋ_k = L²(ℝᵏ, Λ_k)`, `ξ ⊗ e ↦ (x ↦ ξ(x) e)`
(vault `dilated_dirac_and_clifford_operators`: `ℋ_k = L²(ℝᵏ) ⊗ Λ_k` componentwise). -/
def l2ExtUnitary : EvenUnitary ℂ (L2H k ⊗ᴴ[ℂ] ExtH k) (L2ExtH k) :=
  InteriorTensor.unitary (scalarHom ℂ (ExtH k)) (l2ExtLinear k) l2ExtLinear_hinner
    l2ExtLinear_rightAct l2ExtLinear_gradingTensor dense_range_l2ExtLinear

@[simp] lemma l2ExtUnitary_tmul (ξ : L2H k) (e : ExtH k) :
    l2ExtUnitary k (tmul ℂ ξ e) =
      Analysis.OscFactor.embL (show Analysis.Exterior.Λ k from e) (show L2 k from ξ) :=
  InteriorTensor.lift_tmul _ _ _ ξ e

/-- `𝖻 (X ⊗ 1) 𝖻⁻¹ = X ⊗ 1` (`OscFactor.ampl`). -/
lemma l2ExtUnitary_conj_tensorOne (X : L2 k →L[ℂ] L2 k) :
    (l2ExtUnitary k).conj (tensorOne ℂ (L2H k) (ExtH k) (ScalarHilb.toAdjointable _ X)) =
      ScalarHilb.toAdjointable _ (Analysis.OscFactor.ampl X) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ e => by
    rw [tensorOne_tmul, l2ExtUnitary_tmul, l2ExtUnitary_tmul]
    exact (Analysis.OscFactor.ampl_embL X _ _).symm

/-- `𝖻 (1 ⊗ S) 𝖻⁻¹ = 1 ⊗ S` (pointwise action, `ContinuousLinearMap.compLpL`). -/
lemma l2ExtUnitary_conj_oneTensor (S : Analysis.Exterior.Λ k →L[ℂ] Analysis.Exterior.Λ k) :
    (l2ExtUnitary k).conj (oneTensor ℂ (L2H k) (ExtH k) (ScalarHilb.toAdjointable _ S)) =
      ScalarHilb.toAdjointable _ (S.compLpL 2 volume) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ e => by
    rw [oneTensor_tmul_of_even ℂ _ (ξ := ξ) rfl, l2ExtUnitary_tmul, l2ExtUnitary_tmul]
    exact (Analysis.OscFactor.compLpL_embL S _ _).symm

end Scalar

/-! ### The bridge `𝖺 : L²(ℝᵏ) ⊗ (Λ_k ⊗ F') ≅ ℋ_k ⊗ F'` -/

variable (C : Type u) [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable (F' : Type u) [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F']
  [CStarModule Cᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C F']

/-- The vault's `𝖺 : L²(ℝᵏ) ⊗ (Λ_k ⊗ F') → ℋ_k ⊗ F'` (`proofs/dirac_bott_identity_proof.md`):
the inverse of the associativity unitary (`hilbert_space_tensor_maps`, item 1) followed by
`𝖻 ⊗ 1`, `ξ ⊗ (e ⊗ x) ↦ (ξ e) ⊗ x` (`bridgeUnitary_tmul_tmul`). -/
def bridgeUnitary (k : ℕ) :
    EvenUnitary C (L2F C (ExtH k ⊗ᴴ[C] F') k) (L2ExtH k ⊗ᴴ[C] F') :=
  (assoc C (L2H k) (ExtH k) F').symm.trans
    (InteriorTensor.unitaryTensor (scalarHom C F') (l2ExtUnitary k))

variable {C F'}

@[simp] lemma bridgeUnitary_tmul_tmul (ξ : L2H k) (e : ExtH k) (x : F') :
    bridgeUnitary C F' k (tmul C ξ (tmul C e x)) =
      tmul C (show L2ExtH k from
        Analysis.OscFactor.embL (show Analysis.Exterior.Λ k from e) (show L2 k from ξ)) x := by
  rw [bridgeUnitary, EvenUnitary.trans_apply, assoc_symm_tmul_tmul,
    InteriorTensor.unitaryTensor_tmul, l2ExtUnitary_tmul]

/-- Vault `dirac_bott_identity_proof`, Step 1 (third identity):
`𝖺 (1 ⊗ (1 ⊗̂ T)) 𝖺⁻¹ = 1 ⊗̂ T` (`L²(ℝᵏ)` being trivially graded). -/
theorem bridge_conj_idT_oneTensor (T : 𝓛[C](F')) :
    (bridgeUnitary C F' k).conj (idT (oneTensor C (ExtH k) F' T)) =
      oneTensor C (L2ExtH k) F' T := by
  rw [bridgeUnitary, EvenUnitary.conj_trans, idT,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_oneTensor C T),
    unitaryTensor_conj_oneTensor]

/-- `𝖺 (X ⊗ 1) 𝖺⁻¹ = (X ⊗ 1) ⊗ 1` for an operator `X` on `L²(ℝᵏ)` (e.g. `M_φ`, `𝓕`, `g(D)`). -/
theorem bridge_conj_ampl (X : L2 k →L[ℂ] L2 k) :
    (bridgeUnitary C F' k).conj (ampl X) =
      tensorOne C (L2ExtH k) F' (ScalarHilb.toAdjointable _ (Analysis.OscFactor.ampl X)) := by
  rw [bridgeUnitary, EvenUnitary.conj_trans, ampl,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_tensorOne_tensorOne C _),
    unitaryTensor_conj_tensorOne, l2ExtUnitary_conj_tensorOne]

/-- `𝖺 (1 ⊗ (S ⊗ 1)) 𝖺⁻¹ = (1 ⊗ S) ⊗ 1` for an endomorphism `S` of `Λ_k`. -/
theorem bridge_conj_idT_tensorOne (S : Analysis.Exterior.Λ k →L[ℂ] Analysis.Exterior.Λ k) :
    (bridgeUnitary C F' k).conj
        (idT (tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _ S))) =
      tensorOne C (L2ExtH k) F' (ScalarHilb.toAdjointable _ (S.compLpL 2 volume)) := by
  rw [bridgeUnitary, EvenUnitary.conj_trans, idT,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_tensorOne_oneTensor C _),
    unitaryTensor_conj_tensorOne, l2ExtUnitary_conj_oneTensor]

/-! ### Clifford systems on `Λ_k ⊗ F'` -/

section Systems

open Analysis.Exterior (V stdVec)

variable {L : V k →ₗ[ℝ] (Analysis.Exterior.Λ k →L[ℂ] Analysis.Exterior.Λ k)}

omit [Grading C] in
lemma isOdd_toAdjointable_symbol (hL : Analysis.OscFactor.IsCliffordSymbol L) (v : V k) :
    IsOdd (ScalarHilb.toAdjointable (HilbGrading.exterior k) (L v)) := by
  rw [IsOdd, ScalarHilb.grading_toAdjointable, exterior_toCLM, hL.odd v, neg_mul, mul_assoc,
    Analysis.Exterior.grading_mul_self, mul_one, map_neg]

variable (C F') in
/-- The Clifford system `(L(e_j) ⊗ 1)_j` on `Λ_k ⊗ F'` of a Clifford symbol `L` whose values on
the standard basis satisfy the Clifford relations (vault `module_dirac_operators`, item 2). -/
def symbSystem (hL : Analysis.OscFactor.IsCliffordSymbol L)
    (hanti : ∀ i j : Fin k, L (stdVec i) * L (stdVec j) + L (stdVec j) * L (stdVec i) =
      (if i = j then (2 : ℂ) else 0) • 1) :
    CliffordSystem k C (ExtH k ⊗ᴴ[C] F') where
  δ j := tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _ (L (stdVec j)))
  isOdd j := (isOdd_toAdjointable_symbol hL (stdVec j)).map _
  isSelfAdjoint j := by
    rw [IsSelfAdjoint, ← map_star, ← map_star, (hL.isSelfAdjoint _).star_eq]
  anticomm i j := by
    have h := congrArg (fun S => tensorOne C (ExtH k) F'
      (ScalarHilb.toAdjointable (HilbGrading.exterior k) S)) (hanti i j)
    simp only [map_add, map_mul, map_smul, map_one] at h
    rw [h, tensorOne_one_ext C F']
    split_ifs
    · rw [two_smul, one_add_one_eq_two]
    · rw [zero_smul]

lemma symbSystem_δ (hL : Analysis.OscFactor.IsCliffordSymbol L) (hanti) (j : Fin k) :
    (symbSystem C F' hL hanti).δ j =
      tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _ (L (stdVec j))) := rfl

/-- `δ_i δ_j + δ_j δ_i = 2 δ_{ij}` for `δ_j = i c₋(e_j)`. -/
lemma delta_anticomm (i j : Fin k) :
    Analysis.OscFactor.delta i * Analysis.OscFactor.delta j +
        Analysis.OscFactor.delta j * Analysis.OscFactor.delta i =
      (if i = j then (2 : ℂ) else 0) • 1 := by
  rw [Analysis.OscFactor.delta, Analysis.OscFactor.delta, smul_mul_smul, smul_mul_smul,
    ← smul_add, Analysis.Exterior.cMinus_anticomm, Analysis.Exterior.real_inner_stdVec, smul_smul,
    Complex.I_mul_I]
  split_ifs <;> norm_num

/-- `c(e_i) c(e_j) + c(e_j) c(e_i) = 2 δ_{ij}`. -/
lemma cSym_anticomm (i j : Fin k) :
    Analysis.OscFactor.cSym k (stdVec i) * Analysis.OscFactor.cSym k (stdVec j) +
        Analysis.OscFactor.cSym k (stdVec j) * Analysis.OscFactor.cSym k (stdVec i) =
      (if i = j then (2 : ℂ) else 0) • 1 := by
  rw [Analysis.OscFactor.cSym, Analysis.Exterior.cPlus_anticomm,
    Analysis.Exterior.real_inner_stdVec]
  split_ifs <;> norm_num

variable (k C F') in
/-- Vault `dirac_bott_identity`: the Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` on `Λ_k ⊗ F'`
(`cliffSystemOf_δ`); for `F' = A` it is `diracCliffSystem k A` (`cliffSystemOf_eq`). -/
def cliffSystemOf : CliffordSystem k C (ExtH k ⊗ᴴ[C] F') :=
  symbSystem C F' Analysis.OscFactor.isCliffordSymbol_dSym delta_anticomm

variable (k C F') in
/-- The Clifford system `c(e_j) ⊗ 1` on `Λ_k ⊗ F'` (`c = c₊`); its symbol `x ↦ f(c(x))` defines
the vault's `β_t`. -/
def posSystemOf : CliffordSystem k C (ExtH k ⊗ᴴ[C] F') :=
  symbSystem C F' Analysis.OscFactor.isCliffordSymbol_cSym cSym_anticomm

lemma cliffSystemOf_δ' (j : Fin k) :
    (cliffSystemOf k C F').δ j =
      tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _ (Analysis.OscFactor.delta j)) := rfl

/-- `δ_j = i (ĉ(e_j) ⊗ 1)`. -/
lemma cliffSystemOf_δ (j : Fin k) :
    (cliffSystemOf k C F').δ j = Complex.I • cliffTensor C F' k (stdVec j) := by
  rw [cliffSystemOf_δ', Analysis.OscFactor.delta, map_smul, map_smul]
  rfl

lemma posSystemOf_δ (j : Fin k) :
    (posSystemOf k C F').δ j = tensorOne C (ExtH k) F'
      (ScalarHilb.toAdjointable _ (Analysis.OscFactor.cSym k (stdVec j))) := rfl

/-- Clifford systems are determined by their operators. -/
theorem CliffordSystem.ext_δ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
    [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    {δ δ' : CliffordSystem k C F} (h : δ.δ = δ'.δ) : δ = δ' := by
  cases δ; cases δ'; cases h; rfl

/-- For `F' = A`, `cliffSystemOf` is the Clifford system of the Dirac morphism. -/
theorem cliffSystemOf_eq (n : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] : cliffSystemOf n A A = diracCliffSystem n A :=
  CliffordSystem.ext_δ (funext fun j => by rw [cliffSystemOf_δ, diracCliffSystem_δ])

end Systems

/-! ### The transport identities (vault Step 1) -/

section Transport

open Analysis.Exterior (V stdVec)

variable {L : V k →ₗ[ℝ] (Analysis.Exterior.Λ k →L[ℂ] Analysis.Exterior.Λ k)}

/-- `𝖺 M_{φ (S ⊗ 1)} 𝖺⁻¹ = (M_φ ⊗ S) ⊗ 1` (vault `dirac_bott_identity_proof`, Step 1). -/
theorem bridge_conj_mulHom_elem (φ : C₀(Rk k, ℂ))
    (S : Analysis.Exterior.Λ k →L[ℂ] Analysis.Exterior.Λ k) :
    (bridgeUnitary C F' k).conj
        (mulHom (elem φ (tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _ S)))) =
      tensorOne C (L2ExtH k) F'
        (ScalarHilb.toAdjointable _ (Analysis.OscFactor.tensorOp (mulOp φ.toBCF) S)) := by
  rw [mulHom_elem, map_mul, bridge_conj_ampl, bridge_conj_idT_tensorOne, ← map_mul, ← map_mul]
  rfl

variable (C F' k) in
/-- `X ↦ X ⊗ 1`, from bounded operators on `ℋ_k` to `𝓛_C(ℋ_k ⊗ F')` (through
`ScalarHilb.toAdjointable`), as a ⋆-homomorphism. -/
def oscTensorOne :
    (Analysis.Oscillator.ℋ k →L[ℂ] Analysis.Oscillator.ℋ k) →⋆ₙₐ[ℂ] 𝓛[C](L2ExtH k ⊗ᴴ[C] F') :=
  (tensorOne C (L2ExtH k) F').toNonUnitalStarAlgHom.comp
    { toFun := ScalarHilb.toAdjointable (HilbGrading.lp volume (HilbGrading.exterior k))
      map_smul' := fun _ _ => Adjointable.ext fun _ => rfl
      map_zero' := Adjointable.ext fun _ => rfl
      map_add' := fun _ _ => Adjointable.ext fun _ => rfl
      map_mul' := fun _ _ => Adjointable.ext fun _ => rfl
      map_star' := fun _ => Adjointable.ext fun _ => rfl }

lemma oscTensorOne_apply (X : Analysis.Oscillator.ℋ k →L[ℂ] Analysis.Oscillator.ℋ k) :
    oscTensorOne k C F' X = tensorOne C (L2ExtH k) F' (ScalarHilb.toAdjointable _ X) := rfl

/-- `𝖺 (X ⊗ 1)(1 ⊗ (S ⊗ 1)) 𝖺⁻¹ = (X ⊗ S) ⊗ 1`. -/
theorem bridge_conj_ampl_mul_idT (X : L2 k →L[ℂ] L2 k)
    (S : Analysis.Exterior.Λ k →L[ℂ] Analysis.Exterior.Λ k) :
    (bridgeUnitary C F' k).conj
        (ampl X * idT (tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _ S))) =
      oscTensorOne k C F' (Analysis.OscFactor.ampl X * S.compLpL 2 volume) := by
  rw [map_mul, bridge_conj_ampl, bridge_conj_idT_tensorOne, map_mul]
  rfl

/-- Transport of the module Dirac operator of the Clifford system `(L(e_j) ⊗ 1)_j`:
`𝖺 f(D_t) 𝖺⁻¹ = f(L(D)/t) ⊗ 1` (`t > 0`). -/
theorem bridge_conj_diracCalc_symb (hL : Analysis.OscFactor.IsCliffordSymbol L) (hanti)
    {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    (bridgeUnitary C F' k).conj ((symbSystem C F' hL hanti).diracCalc t f) =
      tensorOne C (L2ExtH k) F' (ScalarHilb.toAdjointable _
        (Analysis.OscFactor.freqCalc hL t (show C₀(ℝ, ℂ) from f))) := by
  rw [CliffordSystem.diracCalc_eq _ ht, Analysis.OscFactor.freqCalc_eq, ← oscTensorOne_apply,
    map_add (oscTensorOne k C F'), map_sum (oscTensorOne k C F'),
    map_add (bridgeUnitary C F' k).conj, map_sum (bridgeUnitary C F' k).conj, bridge_conj_ampl]
  exact congrArg₂ (· + ·) (oscTensorOne_apply _).symm
    (Finset.sum_congr rfl fun j _ => bridge_conj_ampl_mul_idT _ _)

/-- `M_{f(L(·)/t)} = M_{g₀(·/t)} ⊗ 1 + ∑ⱼ (M_{gⱼ(·/t)} ⊗ 1)(1 ⊗ (L(e_j) ⊗ 1))`. -/
lemma mulHom_diracSymbol_eq (hL : Analysis.OscFactor.IsCliffordSymbol L) (hanti)
    {t : ℝ} (ht : t ≠ 0) (f : 𝒮) :
    mulHom ((symbSystem C F' hL hanti).diracSymbol t f) =
      ampl (mulOp (Analysis.FourierMult.rescale t⁻¹
        (Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from f)).toBCF)) +
      ∑ j, ampl (mulOp (Analysis.FourierMult.rescale t⁻¹
        (Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j).toBCF)) *
          idT (tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _ (L (stdVec j)))) := by
  have e : (symbSystem C F' hL hanti).diracSymbol t f =
      dil t ((symbSystem C F' hL hanti).symb f) := rfl
  rw [e, CliffordSystem.symb, map_add (dil (k := k) (D := 𝓛[C](ExtH k ⊗ᴴ[C] F')) t),
    map_sum (dil (k := k) (D := 𝓛[C](ExtH k ⊗ᴴ[C] F')) t), dil_elem ht,
    map_add (mulHom (C := C) (F := ExtH k ⊗ᴴ[C] F') (k := k)),
    map_sum (mulHom (C := C) (F := ExtH k ⊗ᴴ[C] F') (k := k)), mulHom_elem, idT_one, mul_one,
    rescaleC0_toBCF]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [dil_elem ht, mulHom_elem, rescaleC0_toBCF]
  rfl

/-- Transport of the multiplication operator by the symbol of `(L(e_j) ⊗ 1)_j`:
`𝖺 M_{x ↦ f(L(x)/t) ⊗ 1} 𝖺⁻¹ = f(L(x)/t) ⊗ 1` (`t ≠ 0`). -/
theorem bridge_conj_mulHom_diracSymbol (hL : Analysis.OscFactor.IsCliffordSymbol L) (hanti)
    {t : ℝ} (ht : t ≠ 0) (f : 𝒮) :
    (bridgeUnitary C F' k).conj (mulHom ((symbSystem C F' hL hanti).diracSymbol t f)) =
      tensorOne C (L2ExtH k) F' (ScalarHilb.toAdjointable _
        (Analysis.OscFactor.posCalc hL t (show C₀(ℝ, ℂ) from f))) := by
  rw [mulHom_diracSymbol_eq hL hanti ht, Analysis.OscFactor.posCalc_eq, ← oscTensorOne_apply,
    map_add (oscTensorOne k C F'), map_sum (oscTensorOne k C F'),
    map_add (bridgeUnitary C F' k).conj, map_sum (bridgeUnitary C F' k).conj, bridge_conj_ampl]
  exact congrArg₂ (· + ·) (oscTensorOne_apply _).symm
    (Finset.sum_congr rfl fun j _ => bridge_conj_ampl_mul_idT _ _)

/-- Vault `dirac_bott_identity_proof`, Step 1 (first identity): `𝖺 f(D_t) 𝖺⁻¹ = f(D_t)^osc ⊗ 1`
for the Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` and `t > 0`. -/
theorem bridge_conj_diracCalc {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    (bridgeUnitary C F' k).conj ((cliffSystemOf k C F').diracCalc t f) =
      tensorOne C (L2ExtH k) F' (ScalarHilb.toAdjointable _
        (Analysis.OscFactor.calcD k t (show C₀(ℝ, ℂ) from f))) :=
  bridge_conj_diracCalc_symb _ _ ht f

variable (k C F') in
/-- `f ↦ (x ↦ f(c(x/t)) ⊗ 1)`, a graded ⋆-homomorphism `𝒮 → C₀(ℝᵏ, 𝓛_C(Λ_k ⊗ F'))`
(`betaSymbHom_apply`); it is the dilated symbol of the Clifford system `c(e_j) ⊗ 1`. -/
def betaSymbHom (t : ℝ) : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](ExtH k ⊗ᴴ[C] F')) :=
  (posSystemOf k C F').diracSymbol t

/-- `(x ↦ f(c(x/t)) ⊗ 1)(x) = f(c(t⁻¹ x)) ⊗ 1`. -/
theorem betaSymbHom_apply {t : ℝ} (ht : t ≠ 0) (f : 𝒮) (x : Rk k) :
    betaSymbHom k C F' t f x = tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _
      (Analysis.OscFactor.cliffordFun (Analysis.OscFactor.cSym k) f (t⁻¹ • x))) := by
  have e : Analysis.OscFactor.cliffordFun (Analysis.OscFactor.cSym k) f (t⁻¹ • x) =
      Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from f) (t⁻¹ • x) • 1 +
        ∑ j, Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j (t⁻¹ • x) •
          Analysis.OscFactor.cSym k (stdVec j) :=
    Analysis.OscFactor.cliffordFun_eq_sum _ (show C₀(ℝ, ℂ) from f) _
  rw [e, betaSymbHom, CliffordSystem.diracSymbol, GradedHom.comp_apply, dil_apply ht,
    CliffordSystem.symbHom_apply, CliffordSystem.symb, add_apply, c0_sum_apply, elem_apply,
    map_add (ScalarHilb.toAdjointable (HilbGrading.exterior k)),
    map_add (tensorOne C (ExtH k) F'),
    map_smul (ScalarHilb.toAdjointable (HilbGrading.exterior k)),
    map_smul (tensorOne C (ExtH k) F'), map_one (ScalarHilb.toAdjointable (HilbGrading.exterior k)),
    tensorOne_one_ext C F',
    map_sum (ScalarHilb.toAdjointable (HilbGrading.exterior k)),
    map_sum (tensorOne C (ExtH k) F')]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [elem_apply, map_smul (ScalarHilb.toAdjointable (HilbGrading.exterior k)),
    map_smul (tensorOne C (ExtH k) F')]
  rfl

variable (k C F') in
/-- The vault's `β_t(f) = M_{x ↦ f(c(x/t)) ⊗ 1}` on `L²(ℝᵏ) ⊗ (Λ_k ⊗ F')`
(`proofs/dirac_bott_identity_proof.md`, Step 1). -/
def betaOp (t : ℝ) : 𝒮 →⋆ᵍ 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k) :=
  mulHom.comp (betaSymbHom k C F' t)

lemma betaOp_apply (t : ℝ) (f : 𝒮) : betaOp k C F' t f = mulHom (betaSymbHom k C F' t f) := rfl

/-- Vault `dirac_bott_identity_proof`, Step 1 (second identity): `𝖺 β_t(f) 𝖺⁻¹ = f(C_t) ⊗ 1`
(`t ≠ 0`). -/
theorem bridge_conj_betaOp {t : ℝ} (ht : t ≠ 0) (f : 𝒮) :
    (bridgeUnitary C F' k).conj (betaOp k C F' t f) =
      tensorOne C (L2ExtH k) F' (ScalarHilb.toAdjointable _
        (Analysis.OscFactor.calcC k t (show C₀(ℝ, ℂ) from f))) :=
  bridge_conj_mulHom_diracSymbol _ _ ht f

end Transport

/-! ### `M_h (1 ⊗ T) = M_{hT}` -/

section MulRight

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]

omit [Grading C] [GradedHilbertModule C F] in
lemma norm_c0_apply_le (h : C₀(Rk k, 𝓛[C](F))) (x : Rk k) : ‖h x‖ ≤ ‖h‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact h.toBCF.norm_coe_le_norm x

variable (k) in
/-- `h ↦ hT = (x ↦ h(x) T)` on `C₀(ℝᵏ, 𝓛_C(F))`, a bounded linear map. -/
def c0MulRight (T : 𝓛[C](F)) : C₀(Rk k, 𝓛[C](F)) →L[ℂ] C₀(Rk k, 𝓛[C](F)) :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        { toFun := fun x => h x * T
          continuous_toFun := h.continuous.mul continuous_const
          zero_at_infty' := by
            have h0 := h.zero_at_infty'.mul_const T
            rw [zero_mul] at h0
            exact h0 }
      map_add' := fun h g => ZeroAtInftyContinuousMap.ext fun x => add_mul (h x) (g x) T
      map_smul' := fun c h => ZeroAtInftyContinuousMap.ext fun x => smul_mul_assoc c (h x) T }
    ‖T‖ fun h => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      change ‖h x * T‖ ≤ ‖T‖ * ‖h‖
      rw [mul_comm ‖T‖]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_c0_apply_le h x) (norm_nonneg _))

variable (k) in
/-- `h ↦ Th = (x ↦ T h(x))` on `C₀(ℝᵏ, 𝓛_C(F))`, a bounded linear map. -/
def c0MulLeft (T : 𝓛[C](F)) : C₀(Rk k, 𝓛[C](F)) →L[ℂ] C₀(Rk k, 𝓛[C](F)) :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        { toFun := fun x => T * h x
          continuous_toFun := continuous_const.mul h.continuous
          zero_at_infty' := by
            have h0 := h.zero_at_infty'.const_mul T
            rw [mul_zero] at h0
            exact h0 }
      map_add' := fun h g => ZeroAtInftyContinuousMap.ext fun x => mul_add T (h x) (g x)
      map_smul' := fun c h => ZeroAtInftyContinuousMap.ext fun x => mul_smul_comm c T (h x) }
    ‖T‖ fun h => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      change ‖T * h x‖ ≤ ‖T‖ * ‖h‖
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_c0_apply_le h x) (norm_nonneg _))

omit [Grading C] [GradedHilbertModule C F] in
@[simp] lemma c0MulRight_apply (T : 𝓛[C](F)) (h : C₀(Rk k, 𝓛[C](F))) (x : Rk k) :
    c0MulRight k T h x = h x * T := rfl

omit [Grading C] [GradedHilbertModule C F] in
@[simp] lemma c0MulLeft_apply (T : 𝓛[C](F)) (h : C₀(Rk k, 𝓛[C](F))) (x : Rk k) :
    c0MulLeft k T h x = T * h x := rfl

omit [Grading C] [GradedHilbertModule C F] in
lemma c0MulRight_elem (T : 𝓛[C](F)) (φ : C₀(Rk k, ℂ)) (S : 𝓛[C](F)) :
    c0MulRight k T (elem φ S) = elem φ (S * T) :=
  ZeroAtInftyContinuousMap.ext fun x => smul_mul_assoc (φ x) S T

omit [Grading C] [GradedHilbertModule C F] in
lemma c0MulLeft_elem (T : 𝓛[C](F)) (φ : C₀(Rk k, ℂ)) (S : 𝓛[C](F)) :
    c0MulLeft k T (elem φ S) = elem φ (T * S) :=
  ZeroAtInftyContinuousMap.ext fun x => mul_smul_comm (φ x) T S

/-- Vault `dirac_bott_identity_proof`, Step 1: `M_h (1 ⊗ T) = M_{hT}` for
`h ∈ C₀(ℝᵏ, 𝓛_C(F))`, `T ∈ 𝓛_C(F)`. -/
theorem mulHom_mul_idT (h : C₀(Rk k, 𝓛[C](F))) (T : 𝓛[C](F)) :
    mulHom h * idT T = mulHom (c0MulRight k T h) := by
  refine induction_elem
    (P := fun h => mulHom (C := C) (F := F) (k := k) h * idT T = mulHom (c0MulRight k T h))
    (isClosed_eq ((mulCLM (C := C) (F := F) (k := k)).continuous.mul continuous_const)
      ((mulCLM (C := C) (F := F) (k := k)).continuous.comp (c0MulRight k T).continuous))
    ?_ ?_ ?_ ?_ h
  · simp only [map_zero, zero_mul]
  · intro a b ha hb
    simp only [map_add, add_mul, ha, hb]
  · intro c a ha
    simp only [map_smul, smul_mul_assoc, ha]
  · intro φ S _
    rw [c0MulRight_elem, mulHom_elem, mulHom_elem, idT_mul, mul_assoc]

/-- `(1 ⊗ T) M_h = M_{Th}` for `h ∈ C₀(ℝᵏ, 𝓛_C(F))`, `T ∈ 𝓛_C(F)`. -/
theorem idT_mul_mulHom (h : C₀(Rk k, 𝓛[C](F))) (T : 𝓛[C](F)) :
    idT T * mulHom h = mulHom (c0MulLeft k T h) := by
  refine induction_elem
    (P := fun h => idT T * mulHom (C := C) (F := F) (k := k) h = mulHom (c0MulLeft k T h))
    (isClosed_eq (continuous_const.mul (mulCLM (C := C) (F := F) (k := k)).continuous)
      ((mulCLM (C := C) (F := F) (k := k)).continuous.comp (c0MulLeft k T).continuous))
    ?_ ?_ ?_ ?_ h
  · simp only [map_zero, mul_zero]
  · intro a b ha hb
    simp only [map_add, mul_add, ha, hb]
  · intro c a ha
    simp only [map_smul, mul_smul_comm, ha]
  · intro φ S _
    rw [c0MulLeft_elem, mulHom_elem, mulHom_elem, idT_mul, ← mul_assoc, ← ampl_mul_idT,
      mul_assoc]

end MulRight

end IndexTheory.Bott
