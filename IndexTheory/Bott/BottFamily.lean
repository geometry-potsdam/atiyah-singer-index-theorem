/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordFamilies
public import IndexTheory.Bott.OscillatorBridge
public import IndexTheory.Bott.DiracClass
public import IndexTheory.Bott.DiracBottIdentity
public import IndexTheory.Bott.CliffordFamilyNaturality

@[expose] public section

/-!
# Bott families

Vault: `statements/exterior_algebra_of_a_sum.md` (with proof),
`definitions/clifford_bott_family.md`,
`statements/clifford_bott_family_properties.md` (items 1–3, with
`proofs/clifford_bott_family_properties_proof.md`). Plain (complex) versions only.

## Main definitions

* `cliffBottSumUnitary k l : Λ_k ⊗ Λ_l ≅ Λ_{k+l}`, the even unitary `𝗃`,
  `e_I ⊗ e_J ↦ e_I ∧ e_{k+J}` (`cliffBottSumUnitary_tmul`; built from `Exterior.sumMap`).
* `cliffBottSumTensor A F k l : Λ_k ⊗ (Λ_l ⊗ F) ≅ Λ_{k+l} ⊗ F`, `𝗃_F = (𝗃 ⊗ 1) ∘ 𝖺⁻¹`
  (the vault's `𝗃_H` for `F = H ⊗ A`).
* `cliffBottCliffSystem k`: the Clifford system `(c(e_j))_j` on `Λ_k`; its calculus
  `(cliffBottCliffSystem k).cliffHom x` is `g ↦ g(c(x))` (`cliffBottCliffSystem_cliffHom_apply`).
* `cliffBottLeft A G x = (g ↦ g(c(x)) ⊗ 1)`, `cliffBottRight A G φ = (h ↦ 1 ⊗̂ φ(h))` and their
  graded sum `cliffBottSumHom x φ = b_x ⋆ (1 ⊗̂ φ)` (`= ρ_{x,y} ∘ Δ` for `φ = Θ(·)(y)`).
* `cliffBottFiber Θ y = (h ↦ Θ(h)(y))`, `cliffBottValueAt k Θ x y`
  (`f ↦ 𝗃_H (b_x ⋆ t_y)(f) 𝗃_H⁻¹`), and the **Bott family**
  `cliffBottFamily k Θ : CliffFamily H A (k + l)` (vault `β^k Θ`), with value formula
  `incl_cliffBottFamily_apply`:
  `(β^k Θ)(f)(appendVec x y) = 𝗃_H ((g ↦ g(c(x)) ⊗ 1) ⋆ (h ↦ 1 ⊗̂ Θ(h)(y)))(f) 𝗃_H⁻¹`.
* `cliffBottHom k l A : K(𝒞_l ⊗̂ A) →+ K(𝒞_{k+l} ⊗̂ A)` (vault `β^k_{l,A}`) and, for `l = 0`,
  `cliffBottHom0 k A : K(A) →+ K(𝒞_k ⊗̂ A)` (with `[Θ]_0 ∈ K(A)`).
* `cliffBottOplus k r = 1 ⊕ r ∈ O(k + l)` for `r ∈ O(l)`.

## Main statements

* Vault `exterior_algebra_of_a_sum`: `cliffBottSumUnitary_conj_cPlus`,
  `cliffBottSumUnitary_conj_cliffOp` (`𝗃 (c±(x) ⊗ 1 + 1 ⊗̂ c±(y)) 𝗃⁻¹ = c±(x, y)`; `ĉ = c₋`);
  `cliffBottSumTensor_conj_cliffTensor` (the same for `ĉ(·) ⊗ 1` on `Λ ⊗ F`).
* Item 1: `cliffBottValueAt_mem` (compact values in `𝒦^H_{k+l,A}`), `continuous_cliffBottValueAt`,
  `tendsto_cliffBottValueAt`; `cliffBottFamily` is a `(k+l)`-family by construction.
* Item 2: `cliffBottFamily_conj`, `continuous_cliffBottFamily` (homotopies),
  `cliffBottFamily_sum`, `cliffBottFamily_zero`; `existsUnique_cliffBottHom`,
  `cliffBottHom_cliffFamilyClass` (`β^k_{l,A}[Θ]_l = [β^k Θ]_{k+l}`), `cliffBottHom_unique`;
  `l = 0`: `existsUnique_cliffBottHom0`, `cliffBottHom0_cliffFamilyClass0`.
* Item 3: `extMapOp_cliffBottOplus` (`Λ(1 ⊕ r) = 𝗃 (1 ⊗ Λ(r)) 𝗃⁻¹`),
  `cliffBottFamily_cliffFamilyRho` (`β^k(ρ_r Θ) = ρ_{1⊕r}(β^k Θ)`),
  `cliffBottHom_comp_cliffKRho_of`, `cliffBottHom_comp_cliffKRho` (`β ∘ R_r = R_{1⊕r} ∘ β`).
* Vault `clifford_coefficient_homomorphisms_properties`, item 4: `cliffFamilyRho_cliffBottFamily`
  (`ρ_g(β^k Θ) = β^k Θ`), `cliffFamilyHom_cliffBottFamily` (`ψ_♯(β^k Θ) = β^k(ψ_♯ Θ)`), for
  `0`-families `Θ`. Ingredients: `extMapOp_eq_cliffBottLeftOp` (`Λ(g) = 𝗃 (Λ(g) ⊗ 1) 𝗃⁻¹` for
  `l = 0`), `cliffBottSumHom_extTensor`; `cliffBott_compacts_oneTensor`
  (`j_*(1 ⊗̂ M) = 1 ⊗̂ j_*(M)` for `j = 1 ⊗ τ`), `cliffBott_compacts_sumHom`,
  `cliffBott_compacts_comp_sumTensor`.

## Deviations

* `k ≥ 0` is allowed everywhere (the vault assumes `k ≥ 1`; nothing changes for `k = 0`).
* `ℝ^{k+l} = ℝᵏ × ℝˡ`: the family is built on `ℝᵏ × ℝˡ` (`cliffBottProdFamily`) and pulled back
  along `cliffBottSplitEquiv : ℝ^{k+l} ≃ ℝᵏ × ℝˡ` (inverse `appendVec`).
* The universal product map `ρ_{x,y}` on `𝒮 ⊗̂ 𝒮` is not used: the vault's equivalent form
  `ρ_{x,y} Δ = b_x ⋆ t_y` (graded sum, `KTheory/Comultiplication.lean`) is the definition.
  The Clifford calculus `g ↦ g(c(x))` is the calculus of the Clifford system `c(e_j)` of
  `ModuleDirac` (`CliffordSystem.cliffHom`); it agrees with `OscFactor.cliffordFun (cSym k)`.
* Continuity, decay and homotopies avoid the vault's compactification argument: decay uses
  `cocompact (ℝᵏ × ℝˡ) = cocompact ℝᵏ ⊔ cocompact ℝˡ` (coproduct), and homotopy invariance applies
  `continuous_gradedSum_family` in the C⋆-algebra `C_b(ℝᵏ × ℝˡ, 𝓛_A(E))`.
  `continuous_cliffBottFamily` is stated for any parameter space.
* The vault's distribution unitary `D̃` is `tensorSumUnitary' (Λ_k) (cliffSumUnitary … l)` and the
  relation `D_{k+l} 𝗃_{H⊕H'} = (𝗃_H ⊕ 𝗃_{H'}) D̃` is `cliffBottSumTensor_sum`.
* `β^k_{l,A}` is obtained from the descent statement as `Exists.choose` (`cliffBottHom`), with its
  characterising property and uniqueness; for `l = 0` the descent statement is about
  `K(𝒞_{k+0} ⊗̂ A)`, definitionally `K(𝒞_k ⊗̂ A)`, the declared target of `cliffBottHom0`.
* Item 4 (`ψ_♯`): the twisted compact maps `j_* = (1 ⊗ τ)_*` are compared on rank-one operators
  (`compacts_hom_ext`), using the basis expansion `1 = ∑_I θ_{e_I, e_I}` of `Λ_k`
  (`cliffBott_sum_θ_basis`) instead of the vault's operator identity (i) alone.
* The vault's `N`-identity of `exterior_algebra_of_a_sum` is the Mathlib-level
  `Exterior.sumOp_conj_degree` (not repeated for graded Hilbert spaces).
* Item 3 on `K` is proved for any `R` with `R_g[Θ]_m = [ρ_g Θ]_m`
  (`cliffBottHom_comp_cliffKRho_of`) and specialised with `cliffKRho_cliffFamilyClass`.
* `bottAlpha` of `DiracBottIdentity` evaluated at `x` is `cliffBottLeft x`
  (`bottAlpha_apply_eq_cliffBottLeft`).
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct InnerProductSpace
  BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V stdVec)

/-! ### The unitary `𝗃 : Λ_k ⊗ Λ_l ≅ Λ_{k+l}` (vault `exterior_algebra_of_a_sum`) -/

section ExtSum

variable {k l : ℕ}

lemma cliffBottTmul_add_left (a a' : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.tmul (a + a') b =
      Analysis.Exterior.tmul a b + Analysis.Exterior.tmul a' b := by
  ext ⟨I, J⟩
  simp only [Analysis.Exterior.tmul_apply, PiLp.add_apply, add_mul]

lemma cliffBottTmul_add_right (a : Analysis.Exterior.Λ k) (b b' : Analysis.Exterior.Λ l) :
    Analysis.Exterior.tmul a (b + b') =
      Analysis.Exterior.tmul a b + Analysis.Exterior.tmul a b' := by
  ext ⟨I, J⟩
  simp only [Analysis.Exterior.tmul_apply, PiLp.add_apply, mul_add]

lemma cliffBottTmul_smul_left (c : ℂ) (a : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.tmul (c • a) b = c • Analysis.Exterior.tmul a b := by
  ext ⟨I, J⟩
  simp only [Analysis.Exterior.tmul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]

lemma cliffBottTmul_smul_right (c : ℂ) (a : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.tmul a (c • b) = c • Analysis.Exterior.tmul a b := by
  ext ⟨I, J⟩
  simp only [Analysis.Exterior.tmul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `⟨a ⊗ b, a' ⊗ b'⟩ = ⟨a, a'⟩ ⟨b, b'⟩` in `Λ_k ⊗ Λ_l`. -/
lemma cliffBottTmul_inner (a a' : Analysis.Exterior.Λ k) (b b' : Analysis.Exterior.Λ l) :
    inner ℂ (Analysis.Exterior.tmul a b) (Analysis.Exterior.tmul a' b') =
      inner ℂ a a' * inner ℂ b b' := by
  simp only [PiLp.inner_apply, Analysis.Exterior.tmul_apply, RCLike.inner_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum, map_mul]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

/-- `∑_{I,J} z(I,J) e_I ⊗ e_J = z`. -/
lemma cliffBottTmul_sum_basisVec (z : Analysis.Exterior.ΛTensor k l) :
    ∑ p : Finset (Fin k) × Finset (Fin l),
      z p • Analysis.Exterior.tmul (Analysis.Exterior.basisVec p.1)
        (Analysis.Exterior.basisVec p.2) = z := by
  ext q
  simp only [Analysis.Exterior.tmul_basisVec, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (k l) in
/-- `(a, b) ↦ 𝗃(a ⊗ b)` on `Λ_k × Λ_l`. -/
def cliffBottSumBilinΛ :
    Analysis.Exterior.Λ k →ₗ[ℂ] Analysis.Exterior.Λ l →ₗ[ℂ] Analysis.Exterior.Λ (k + l) :=
  LinearMap.mk₂ ℂ (fun a b => Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b))
    (fun a a' b => by rw [cliffBottTmul_add_left, map_add])
    (fun c a b => by rw [cliffBottTmul_smul_left, map_smul])
    (fun a b b' => by rw [cliffBottTmul_add_right, map_add])
    (fun c a b => by rw [cliffBottTmul_smul_right, map_smul])

variable (k l) in
/-- `(a, b) ↦ 𝗃(a ⊗ b)`. -/
def cliffBottSumBilin : ExtH k →ₗ[ℂ] ExtH l →ₗ[ℂ] ExtH (k + l) :=
  ((cliffBottSumBilinΛ k l).compl₁₂
    (ScalarHilb.equiv (HilbGrading.exterior k)).symm.toLinearEquiv.toLinearMap
    (ScalarHilb.equiv (HilbGrading.exterior l)).symm.toLinearEquiv.toLinearMap).compr₂
    (ScalarHilb.equiv (HilbGrading.exterior (k + l))).toLinearEquiv.toLinearMap

variable (k l) in
/-- `𝗃` on the algebraic tensor product `Λ_k ⊗ Λ_l`. -/
def cliffBottSumLinear : ExtH k ⊗[ℂ] ExtH l →ₗ[ℂ] ExtH (k + l) :=
  TensorProduct.lift (cliffBottSumBilin k l)

variable (k) in
/-- The identification `Λ_k = ExtH k` (the identity of the underlying spaces). -/
abbrev cliffBottExtEquiv : Analysis.Exterior.Λ k ≃ₗᵢ[ℂ] ExtH k :=
  ScalarHilb.equiv (HilbGrading.exterior k)

/-- The grading of `ExtH n` is `γ_Λ`. -/
lemma cliffBottGradingOp_eq (n : ℕ) (x : ExtH n) : gradingOp (A := ℂ) x =
    cliffBottExtEquiv n (Analysis.Exterior.grading n ((cliffBottExtEquiv n).symm x)) := by
  rw [← exterior_toCLM n]; rfl

lemma cliffBottSumLinear_tmul (a : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l) :
    cliffBottSumLinear k l (cliffBottExtEquiv k a ⊗ₜ cliffBottExtEquiv l b) =
      cliffBottExtEquiv (k + l) (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := rfl

lemma cliffBottSumLinear_hinner (z w : ExtH k ⊗[ℂ] ExtH l) :
    ⟪cliffBottSumLinear k l z, cliffBottSumLinear k l w⟫_[ℂ] =
      InteriorTensor.tinner (scalarHom ℂ (ExtH l)) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul a' b' =>
      rw [HilbTensor.tinner_tmul_tmul, smul_eq_mul]
      have key : ∀ (a a' : Analysis.Exterior.Λ k) (b b' : Analysis.Exterior.Λ l),
          inner ℂ (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b))
            (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a' b')) =
            inner ℂ a a' * inner ℂ b b' := fun a a' b b' => by
        rw [LinearIsometryEquiv.inner_map_map, cliffBottTmul_inner]
      exact key a a' b b'

lemma cliffBottSumLinear_rightAct (c : ℂ) (z : ExtH k ⊗[ℂ] ExtH l) :
    cliffBottSumLinear k l (InteriorTensor.rightAct c z) = cliffBottSumLinear k l z <• c := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul a b =>
    rw [InteriorTensor.rightAct_tmul, ScalarHilb.smul_op_def, ScalarHilb.smul_op_def]
    have key : ∀ (a : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l),
        Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a (c • b)) =
          c • Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b) := fun a b => by
      rw [cliffBottTmul_smul_right, map_smul]
    exact key a b

lemma cliffBottSumLinear_gradingTensor (z : ExtH k ⊗[ℂ] ExtH l) :
    cliffBottSumLinear k l (InteriorTensor.gradingTensor ℂ ℂ z) =
      gradingOp (A := ℂ) (cliffBottSumLinear k l z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := ℂ) (E := ExtH (k + l))).map_add _ _).symm
  | tmul a b =>
    rw [InteriorTensor.gradingTensor_tmul]
    have key : ∀ (a : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l),
        Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.grading k a)
          (Analysis.Exterior.grading l b)) =
          Analysis.Exterior.grading (k + l)
            (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := fun a b => by
      have h := congrArg (fun T => T (Analysis.Exterior.tmul a b))
        Analysis.Exterior.sumOp_conj_grading
      change Analysis.Exterior.sumOpInv k l (Analysis.Exterior.grading (k + l)
          (Analysis.Exterior.sumOp k l (Analysis.Exterior.tmul a b))) =
        Analysis.Exterior.opTensorOne (Analysis.Exterior.grading k)
          (Analysis.Exterior.oneTensorOp (Analysis.Exterior.grading l)
            (Analysis.Exterior.tmul a b)) at h
      rw [Analysis.Exterior.oneTensorOp_tmul, Analysis.Exterior.opTensorOne_tmul] at h
      rw [← h]
      exact (Analysis.Exterior.sumMap k l).apply_symm_apply _
    rw [cliffBottGradingOp_eq, cliffBottGradingOp_eq, cliffBottGradingOp_eq]
    exact key ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv l).symm b)

lemma dense_range_cliffBottSumLinear : Dense (Set.range (cliffBottSumLinear k l)) := by
  have : Set.range (cliffBottSumLinear k l) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    refine ⟨∑ p : Finset (Fin k) × Finset (Fin l),
      cliffBottExtEquiv k (((Analysis.Exterior.sumMap k l).symm
          ((cliffBottExtEquiv (k + l)).symm z) p) • Analysis.Exterior.basisVec p.1) ⊗ₜ
        cliffBottExtEquiv l (Analysis.Exterior.basisVec p.2), ?_⟩
    have key : ∀ w : Analysis.Exterior.Λ (k + l), ∑ p : Finset (Fin k) × Finset (Fin l),
        Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul
          (((Analysis.Exterior.sumMap k l).symm w p) • Analysis.Exterior.basisVec p.1)
          (Analysis.Exterior.basisVec p.2)) = w := fun w => by
      simp_rw [cliffBottTmul_smul_left]
      rw [← map_sum, cliffBottTmul_sum_basisVec, LinearIsometryEquiv.apply_symm_apply]
    rw [map_sum]
    simp only [cliffBottSumLinear_tmul]
    rw [← map_sum, key, LinearIsometryEquiv.apply_symm_apply]
  rw [this]
  exact dense_univ

variable (k l) in
/-- Vault `exterior_algebra_of_a_sum`: the even unitary `𝗃 : Λ_k ⊗ Λ_l → Λ_{k+l}`,
`e_I ⊗ e_J ↦ e_I ∧ e_{k+J}` (`cliffBottSumUnitary_tmul`), of graded Hilbert spaces. -/
def cliffBottSumUnitary : EvenUnitary ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) (ExtH (k + l)) :=
  InteriorTensor.unitary (scalarHom ℂ (ExtH l)) (cliffBottSumLinear k l) cliffBottSumLinear_hinner
    cliffBottSumLinear_rightAct cliffBottSumLinear_gradingTensor dense_range_cliffBottSumLinear

@[simp] lemma cliffBottSumUnitary_tmul (a : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l) :
    cliffBottSumUnitary k l (HilbTensor.tmul ℂ (cliffBottExtEquiv k a) (cliffBottExtEquiv l b)) =
      cliffBottExtEquiv (k + l) (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) :=
  InteriorTensor.lift_tmul _ _ _ _ _

lemma cliffBottSumUnitary_tmul' (a : ExtH k) (b : ExtH l) :
    cliffBottSumUnitary k l (HilbTensor.tmul ℂ a b) =
      cliffBottExtEquiv (k + l) (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul
        ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv l).symm b))) :=
  InteriorTensor.lift_tmul _ _ _ _ _

/-- `𝗃 (c₊(x) ⊗ 1 + 1 ⊗̂ c₊(y)) = c₊(x, y) 𝗃` on simple tensors (Mathlib level). -/
lemma cliffBottSumMap_cPlus (x : V k) (y : V l) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.cPlus k x a) b) +
      Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.grading k a)
        (Analysis.Exterior.cPlus l y b)) =
      Analysis.Exterior.cPlus (k + l) (Analysis.Exterior.appendVec x y)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  have h := congrArg (fun T => T (Analysis.Exterior.tmul a b))
    (Analysis.Exterior.sumOp_conj_cPlus x y)
  change Analysis.Exterior.sumOpInv k l (Analysis.Exterior.cPlus (k + l)
      (Analysis.Exterior.appendVec x y) (Analysis.Exterior.sumOp k l
        (Analysis.Exterior.tmul a b))) =
    Analysis.Exterior.opTensorOne (Analysis.Exterior.cPlus k x) (Analysis.Exterior.tmul a b) +
      Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.cPlus l y)
        (Analysis.Exterior.tmul a b) at h
  rw [Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.gradedOneTensorOp_tmul] at h
  rw [← map_add, ← h]
  exact (Analysis.Exterior.sumMap k l).apply_symm_apply _

/-- `𝗃 (c₋(x) ⊗ 1 + 1 ⊗̂ c₋(y)) = c₋(x, y) 𝗃` on simple tensors (Mathlib level). -/
lemma cliffBottSumMap_cMinus (x : V k) (y : V l) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.cMinus k x a) b) +
      Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (Analysis.Exterior.grading k a)
        (Analysis.Exterior.cMinus l y b)) =
      Analysis.Exterior.cMinus (k + l) (Analysis.Exterior.appendVec x y)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) := by
  have h := congrArg (fun T => T (Analysis.Exterior.tmul a b))
    (Analysis.Exterior.sumOp_conj_cMinus x y)
  change Analysis.Exterior.sumOpInv k l (Analysis.Exterior.cMinus (k + l)
      (Analysis.Exterior.appendVec x y) (Analysis.Exterior.sumOp k l
        (Analysis.Exterior.tmul a b))) =
    Analysis.Exterior.opTensorOne (Analysis.Exterior.cMinus k x) (Analysis.Exterior.tmul a b) +
      Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.cMinus l y)
        (Analysis.Exterior.tmul a b) at h
  rw [Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.gradedOneTensorOp_tmul] at h
  rw [← map_add, ← h]
  exact (Analysis.Exterior.sumMap k l).apply_symm_apply _

lemma cliffBott_isOdd_toAdjointable_cPlus (n : ℕ) (v : V n) :
    IsOdd (ScalarHilb.toAdjointable (HilbGrading.exterior n) (Analysis.Exterior.cPlus n v)) := by
  rw [IsOdd, ScalarHilb.grading_toAdjointable, exterior_toCLM,
    Analysis.Exterior.grading_mul_cPlus, neg_mul, mul_assoc, Analysis.Exterior.grading_mul_self,
    mul_one, map_neg]

/-- Vault `exterior_algebra_of_a_sum`: `𝗃 (c₊(x) ⊗ 1 + 1 ⊗̂ c₊(y)) 𝗃⁻¹ = c₊(x, y)`. -/
theorem cliffBottSumUnitary_conj_cPlus (x : V k) (y : V l) :
    (cliffBottSumUnitary k l).conj
        (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l)
            (ScalarHilb.toAdjointable _ (Analysis.Exterior.cPlus k x)) +
          HilbTensor.oneTensor ℂ (ExtH k) (ExtH l)
            (ScalarHilb.toAdjointable _ (Analysis.Exterior.cPlus l y))) =
      ScalarHilb.toAdjointable _ (Analysis.Exterior.cPlus (k + l)
        (Analysis.Exterior.appendVec x y)) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun a b => by
    rw [Adjointable.add_apply, HilbTensor.tensorOne_tmul,
      HilbTensor.oneTensor_tmul_of_isOdd ℂ (cliffBott_isOdd_toAdjointable_cPlus l y),
      EvenUnitary.map_add,
      cliffBottSumUnitary_tmul', cliffBottSumUnitary_tmul', cliffBottSumUnitary_tmul',
          cliffBottGradingOp_eq]
    exact congrArg (cliffBottExtEquiv (k + l))
      (cliffBottSumMap_cPlus x y ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv l).symm b))

/-- Vault `exterior_algebra_of_a_sum`: `𝗃 (c₋(x) ⊗ 1 + 1 ⊗̂ c₋(y)) 𝗃⁻¹ = c₋(x, y)`, i.e.
`𝗃 (ĉ(x) ⊗ 1 + 1 ⊗̂ ĉ(y)) 𝗃⁻¹ = ĉ(x, y)`. -/
theorem cliffBottSumUnitary_conj_cliffOp (x : V k) (y : V l) :
    (cliffBottSumUnitary k l).conj
        (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l) (cliffOp k x) +
          HilbTensor.oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l y)) =
      cliffOp (k + l) (Analysis.Exterior.appendVec x y) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun a b => by
    rw [Adjointable.add_apply, HilbTensor.tensorOne_tmul,
      HilbTensor.oneTensor_tmul_of_isOdd ℂ (isOdd_cliffOp y), EvenUnitary.map_add,
      cliffBottSumUnitary_tmul', cliffBottSumUnitary_tmul', cliffBottSumUnitary_tmul',
          cliffBottGradingOp_eq]
    exact congrArg (cliffBottExtEquiv (k + l))
      (cliffBottSumMap_cMinus x y ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv l).symm b))

end ExtSum

/-! ### `𝗃_F : Λ_k ⊗ (Λ_l ⊗ F) ≅ Λ_{k+l} ⊗ F` (vault `clifford_bott_family`) -/

section SumTensor

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
variable (k l : ℕ)

/-- The even unitary `𝗃_F = (𝗃 ⊗ 1) ∘ 𝖺⁻¹ : Λ_k ⊗ (Λ_l ⊗ F) → Λ_{k+l} ⊗ F`
(vault `clifford_bott_family`, `𝗃_H` for `F = H ⊗ A`), `a ⊗ (b ⊗ x) ↦ 𝗃(a ⊗ b) ⊗ x`
(`cliffBottSumTensor_tmul_tmul`). -/
def cliffBottSumTensor : EvenUnitary A (ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) (ExtH (k + l) ⊗ᴴ[A] F) :=
  (HilbTensor.assoc A (ExtH k) (ExtH l) F).symm.trans
    (InteriorTensor.unitaryTensor (scalarHom A F) (cliffBottSumUnitary k l))

variable {A F k l}

@[simp] lemma cliffBottSumTensor_tmul_tmul (a : ExtH k) (b : ExtH l) (x : F) :
    cliffBottSumTensor A F k l (HilbTensor.tmul A a (HilbTensor.tmul A b x)) =
      HilbTensor.tmul A (cliffBottSumUnitary k l (HilbTensor.tmul ℂ a b)) x := by
  rw [cliffBottSumTensor, EvenUnitary.trans_apply, HilbTensor.assoc_symm_tmul_tmul,
    InteriorTensor.unitaryTensor_tmul]

/-- `𝗃_F (X ⊗ 1) 𝗃_F⁻¹ = (𝗃 (X ⊗ 1) 𝗃⁻¹) ⊗ 1` for an operator `X` of `Λ_k`. -/
theorem cliffBottSumTensor_conj_tensorOne (X : 𝓛[ℂ](ExtH k)) :
    (cliffBottSumTensor A F k l).conj (HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) X) =
      HilbTensor.tensorOne A (ExtH (k + l)) F
        ((cliffBottSumUnitary k l).conj (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l) X)) := by
  rw [cliffBottSumTensor, EvenUnitary.conj_trans,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (HilbTensor.assoc_conj_tensorOne_tensorOne A X),
    HilbTensor.unitaryTensor_conj_tensorOne]

/-- `𝗃_F (1 ⊗̂ (Y ⊗ 1)) 𝗃_F⁻¹ = (𝗃 (1 ⊗̂ Y) 𝗃⁻¹) ⊗ 1` for an operator `Y` of `Λ_l`. -/
theorem cliffBottSumTensor_conj_oneTensor_tensorOne (Y : 𝓛[ℂ](ExtH l)) :
    (cliffBottSumTensor A F k l).conj (HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F)
        (HilbTensor.tensorOne A (ExtH l) F Y)) =
      HilbTensor.tensorOne A (ExtH (k + l)) F
        ((cliffBottSumUnitary k l).conj (HilbTensor.oneTensor ℂ (ExtH k) (ExtH l) Y)) := by
  rw [cliffBottSumTensor, EvenUnitary.conj_trans,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (HilbTensor.assoc_conj_tensorOne_oneTensor A Y),
    HilbTensor.unitaryTensor_conj_tensorOne]

/-- `𝗃_F (1 ⊗̂ (1 ⊗̂ T)) 𝗃_F⁻¹ = 1 ⊗̂ T` for an operator `T` of `F`. -/
theorem cliffBottSumTensor_conj_oneTensor_oneTensor (T : 𝓛[A](F)) :
    (cliffBottSumTensor A F k l).conj (HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F)
        (HilbTensor.oneTensor A (ExtH l) F T)) =
      HilbTensor.oneTensor A (ExtH (k + l)) F T := by
  rw [cliffBottSumTensor, EvenUnitary.conj_trans,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (HilbTensor.assoc_conj_oneTensor A T),
    HilbTensor.unitaryTensor_conj_oneTensor]

/-- `𝗃_F (ĉ(x) ⊗ 1 + 1 ⊗̂ (ĉ(y) ⊗ 1)) 𝗃_F⁻¹ = ĉ(x, y) ⊗ 1` (vault
`clifford_bott_family_properties_proof`, item 1, "Commutation"). -/
theorem cliffBottSumTensor_conj_cliffTensor (x : V k) (y : V l) :
    (cliffBottSumTensor A F k l).conj (cliffTensor A (ExtH l ⊗ᴴ[A] F) k x +
        HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l y)) =
      cliffTensor A F (k + l) (Analysis.Exterior.appendVec x y) := by
  calc _ = HilbTensor.tensorOne A (ExtH (k + l)) F
          ((cliffBottSumUnitary k l).conj (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l) (cliffOp k
              x))) +
        HilbTensor.tensorOne A (ExtH (k + l)) F
          ((cliffBottSumUnitary k l).conj (HilbTensor.oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l
              y))) :=
        (map_add _ _ _).trans (congrArg₂ (· + ·) (cliffBottSumTensor_conj_tensorOne _)
          (cliffBottSumTensor_conj_oneTensor_tensorOne _))
    _ = HilbTensor.tensorOne A (ExtH (k + l)) F ((cliffBottSumUnitary k l).conj
          (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l) (cliffOp k x) +
            HilbTensor.oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l y))) := by
        rw [map_add, map_add]
    _ = _ := congrArg (HilbTensor.tensorOne A (ExtH (k + l)) F) (cliffBottSumUnitary_conj_cliffOp
        x y)

end SumTensor

/-! ### The factor homomorphisms `g ↦ g(c(x)) ⊗ 1` and `h ↦ 1 ⊗̂ φ(h)` -/

section Factors

variable {k : ℕ}

variable (k) in
/-- The Clifford system `(c(e_j))_j` on `Λ_k` (`c = c₊`, `ModuleDirac.CliffordSystem` with
`C = ℂ`, `F = Λ_k`); its calculus `(cliffBottCliffSystem k).cliffHom x` is `g ↦ g(c(x))`
(vault `dilated_dirac_and_clifford_operators`, item 1; `cliffBottCliffSystem_cliffHom_apply`). -/
def cliffBottCliffSystem : CliffordSystem k ℂ (ExtH k) where
  δ j := ScalarHilb.toAdjointable _ (Analysis.OscFactor.cSym k (stdVec j))
  isOdd j := isOdd_toAdjointable_symbol Analysis.OscFactor.isCliffordSymbol_cSym (stdVec j)
  isSelfAdjoint j := by
    rw [IsSelfAdjoint, ← map_star,
      (Analysis.OscFactor.isCliffordSymbol_cSym.isSelfAdjoint (stdVec j)).star_eq]
  anticomm i j := by
    have h := congrArg (fun S => ScalarHilb.toAdjointable (HilbGrading.exterior k) S)
      (cSym_anticomm i j)
    simp only [map_add, map_mul, map_smul, map_one] at h
    rw [h]
    split_ifs
    · rw [two_smul, one_add_one_eq_two]
    · rw [zero_smul]

lemma cliffBottCliffSystem_dOp (x : V k) :
    (cliffBottCliffSystem k).dOp x = ScalarHilb.toAdjointable _ (Analysis.OscFactor.cSym k x) := by
  rw [CliffordSystem.dOp, Analysis.OscFactor.cSym_eq_sum x, map_sum]
  simp only [map_smul]
  rfl

/-- `g ↦ g(c(x))` is the scalar Clifford calculus `cliffordFun (cSym k) g x` of
`OscillatorFactorization`. -/
theorem cliffBottCliffSystem_cliffHom_apply (x : V k) (g : 𝒮) :
    (cliffBottCliffSystem k).cliffHom x g = ScalarHilb.toAdjointable _
      (Analysis.OscFactor.cliffordFun (Analysis.OscFactor.cSym k) g x) := by
  rw [CliffordSystem.cliffHom_apply, CliffordSystem.cliffFun, cliffBottCliffSystem_dOp,
    Analysis.OscFactor.cliffordFun, map_add, map_smul, map_smul, map_one]
  rfl

/-- `x ↦ g(c(x))` is continuous. -/
lemma continuous_cliffBottCliffHom (g : 𝒮) : Continuous fun x : V k => (cliffBottCliffSystem
    k).cliffHom x g :=
  ((cliffBottCliffSystem k).symbHom g).continuous.congr fun x => (cliffBottCliffSystem
      k).symb_apply g x

/-- `g(c(x)) → 0` as `x → ∞`. -/
lemma tendsto_cliffBottCliffHom (g : 𝒮) :
    Filter.Tendsto (fun x : V k => (cliffBottCliffSystem k).cliffHom x g) (Filter.cocompact (V k))
      (nhds 0) :=
  (((cliffBottCliffSystem k).symbHom g).zero_at_infty').congr fun x =>
    (cliffBottCliffSystem k).symb_apply g x

/-- `g(c(x))` graded-commutes with `ĉ(x')`: `g(c(x)) ĉ(x') = ĉ(x') ε(g(c(x)))`. -/
lemma cliffBottCliffHom_mul_cliffOp (x x' : V k) (g : 𝒮) :
    (cliffBottCliffSystem k).cliffHom x g * cliffOp k x' =
      cliffOp k x' * grading ((cliffBottCliffSystem k).cliffHom x g) := by
  have hc : (cliffBottCliffSystem k).dOp x * cliffOp k x' = -(cliffOp k x' * (cliffBottCliffSystem
      k).dOp x) := by
    rw [cliffBottCliffSystem_dOp, cliffOp, ← map_mul, ← map_mul, ← map_neg]
    congr 1
    exact eq_neg_of_add_eq_zero_left (Analysis.Exterior.cPlus_cMinus_anticomm x x')
  rw [CliffordSystem.cliffHom_apply, CliffordSystem.cliffFun, map_add, map_smul, map_smul,
    grading_one, ((cliffBottCliffSystem k).isOdd_dOp x).grading_eq, add_mul, mul_add,
        smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one, hc, mul_neg, smul_neg]

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]

/-- The first factor `b_x : g ↦ g(c(x)) ⊗ 1` on `Λ_k ⊗ G` (vault `clifford_bott_family`). -/
def cliffBottLeft (x : V k) : 𝒮 →⋆ᵍ 𝓛[A](ExtH k ⊗ᴴ[A] G) :=
  (HilbTensor.tensorOne A (ExtH k) G).comp ((cliffBottCliffSystem k).cliffHom x)

/-- The second factor `t : h ↦ 1 ⊗̂ φ(h)` on `Λ_k ⊗ G` (vault `clifford_bott_family`, with
`φ = Θ(·)(y)`). -/
def cliffBottRight (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) : 𝒮 →⋆ᵍ 𝓛[A](ExtH k ⊗ᴴ[A] G) :=
  (HilbTensor.oneTensor A (ExtH k) G).comp φ

variable {A G}

lemma cliffBottLeft_apply (x : V k) (g : 𝒮) :
    cliffBottLeft A G x g = HilbTensor.tensorOne A (ExtH k) G ((cliffBottCliffSystem k).cliffHom x
        g) := rfl

/-- The factor `b_x` is `bottAlpha` (of `DiracBottIdentity`) evaluated at `x`. -/
lemma bottAlpha_apply_eq_cliffBottLeft {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] {G : GHilb A} (g : 𝒮) (x : V k) :
    bottAlpha k A G g x = cliffBottLeft A G x g := by
  rw [bottAlpha_apply, cliffBottLeft_apply, cliffBottCliffSystem_cliffHom_apply]

lemma cliffBottRight_apply (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) (g : 𝒮) :
    cliffBottRight (k := k) A G φ g = HilbTensor.oneTensor A (ExtH k) G (φ g) := rfl

/-- The images of `b_x` and `t` graded-commute (vault `hilbert_space_tensor_identities`, item 3). -/
lemma cliffBottLeft_gradedCommute (x : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) :
    GradedHom.GradedCommute (cliffBottLeft A G x) (cliffBottRight A G φ) :=
  (HilbTensor.gradedCommute_tensorOne_oneTensor A (ExtH k) G).comp _ _

/-- Vault `clifford_bott_family`: the graded sum `b_x ⋆ t = ρ_{x,y} ∘ Δ`, with
`b_x(g) = g(c(x)) ⊗ 1` and `t(h) = 1 ⊗̂ φ(h)`. -/
def cliffBottSumHom (x : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) : 𝒮 →⋆ᵍ 𝓛[A](ExtH k ⊗ᴴ[A] G) :=
  gradedSum (cliffBottLeft A G x) (cliffBottRight A G φ) (cliffBottLeft_gradedCommute x φ)

lemma cliffBottSumHom_u (x : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) :
    cliffBottSumHom x φ u = cliffBottLeft A G x u * cliffBottRight A G φ u :=
  gradedSum_u _ _ _

lemma cliffBottSumHom_v (x : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) :
    cliffBottSumHom x φ v = cliffBottLeft A G x v * cliffBottRight A G φ u + cliffBottLeft A G x u
        * cliffBottRight A G φ v :=
  gradedSum_v _ _ _

end Factors

/-! ### Splitting `ℝ^{k+l} = ℝᵏ × ℝˡ` -/

section Split

variable {k l : ℕ}

/-- The first `k` coordinates `x` of `(x, y) ∈ ℝ^{k+l}`. -/
def cliffBottSplitL (z : V (k + l)) : V k := WithLp.toLp 2 fun i => z (Fin.castAdd l i)

/-- The last `l` coordinates `y` of `(x, y) ∈ ℝ^{k+l}`. -/
def cliffBottSplitR (z : V (k + l)) : V l := WithLp.toLp 2 fun j => z (Fin.natAdd k j)

@[simp] lemma cliffBottSplitL_appendVec (x : V k) (y : V l) :
    cliffBottSplitL (Analysis.Exterior.appendVec x y) = x := by
  ext i; simp [cliffBottSplitL]

@[simp] lemma cliffBottSplitR_appendVec (x : V k) (y : V l) :
    cliffBottSplitR (Analysis.Exterior.appendVec x y) = y := by
  ext i; simp [cliffBottSplitR]

@[simp] lemma appendVec_cliffBottSplit (z : V (k + l)) :
    Analysis.Exterior.appendVec (cliffBottSplitL z) (cliffBottSplitR z) = z := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [cliffBottSplitL]
  · simp [cliffBottSplitR]

variable (k l) in
/-- `ℝ^{k+l} ≅ ℝᵏ × ℝˡ`, `z ↦ (x, y)`, with inverse `(x, y) ↦ appendVec x y`. -/
def cliffBottSplitEquiv : V (k + l) ≃L[ℝ] V k × V l :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (cliffBottSplitL z, cliffBottSplitR z)
      invFun := fun p => Analysis.Exterior.appendVec p.1 p.2
      map_add' := fun z w => Prod.ext (by ext i; simp [cliffBottSplitL]) (by ext i; simp
          [cliffBottSplitR])
      map_smul' := fun c z => Prod.ext (by ext i; simp [cliffBottSplitL])
        (by ext i; simp [cliffBottSplitR])
      left_inv := appendVec_cliffBottSplit
      right_inv := fun p => Prod.ext (cliffBottSplitL_appendVec _ _) (cliffBottSplitR_appendVec _
          _) }

@[simp] lemma cliffBottSplitEquiv_apply (z : V (k + l)) :
    cliffBottSplitEquiv k l z = (cliffBottSplitL z, cliffBottSplitR z) := rfl

lemma cliffBottSplitEquiv_appendVec (x : V k) (y : V l) :
    cliffBottSplitEquiv k l (Analysis.Exterior.appendVec x y) = (x, y) := by simp

end Split

/-! ### The Clifford commutant of `Λ_k ⊗ (Λ_l ⊗ F)` -/

section Commutant

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
variable (k l : ℕ)

/-- `ĉ(x) ⊗ 1 + 1 ⊗̂ (ĉ(y) ⊗ 1)` on `Λ_k ⊗ (Λ_l ⊗ F)`, the transport of `ĉ(x, y) ⊗ 1` along
`𝗃_F` (`cliffBottSumTensor_conj_cliffTensor`). -/
def cliffBottCliffPair (p : V k × V l) : 𝓛[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) :=
  cliffTensor A (ExtH l ⊗ᴴ[A] F) k p.1 +
    HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l p.2)

lemma isOdd_cliffBottCliffPair (p : V k × V l) : IsOdd (cliffBottCliffPair A F k l p) :=
  (isOdd_cliffTensor A _ p.1).add ((isOdd_cliffTensor A F p.2).map _)

lemma star_cliffBottCliffPair (p : V k × V l) :
    star (cliffBottCliffPair A F k l p) = cliffBottCliffPair A F k l (-p) := by
  rw [cliffBottCliffPair, cliffBottCliffPair, star_add, star_cliffTensor, ← map_star,
      star_cliffTensor]
  rfl

/-- The graded commutant of `{ĉ(x) ⊗ 1 + 1 ⊗̂ (ĉ(y) ⊗ 1)}` in `𝓛_A(Λ_k ⊗ (Λ_l ⊗ F))`. -/
def cliffBottCliffComm : GradedSubalgebra 𝓛[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) :=
  GradedSubalgebra.gradedCommutant (Set.range (cliffBottCliffPair A F k l))
    (by rintro _ ⟨p, rfl⟩; exact Or.inr (isOdd_cliffBottCliffPair A F k l p))
    (by rintro _ ⟨p, rfl⟩; exact Or.inl ⟨-p, (star_cliffBottCliffPair A F k l p).symm⟩)

variable {A F k l}

lemma mem_cliffBottCliffComm_iff {T : 𝓛[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F))} :
    T ∈ cliffBottCliffComm A F k l ↔
      ∀ p, T * cliffBottCliffPair A F k l p = cliffBottCliffPair A F k l p * grading T := by
  refine ⟨fun h p => (GradedCommutesWith.iff_of_isOdd (isOdd_cliffBottCliffPair A F k l p)).mp
    (h _ ⟨p, rfl⟩), fun h _ ⟨p, hp⟩ => ?_⟩
  rw [← hp]
  exact (GradedCommutesWith.iff_of_isOdd (isOdd_cliffBottCliffPair A F k l p)).mpr (h p)

/-- `X ⊗ 1` lies in the commutant if `X` graded-commutes with every `ĉ(x')`. -/
lemma tensorOne_mem_cliffBottCliffComm {Z : 𝓛[ℂ](ExtH k)}
    (hZ : ∀ x', Z * cliffOp k x' = cliffOp k x' * grading Z) :
    HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) Z ∈ cliffBottCliffComm A F k l := by
  refine mem_cliffBottCliffComm_iff.mpr fun p => ?_
  have hc := HilbTensor.gradedCommute_tensorOne_oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F)
  have h1 : HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) Z *
      HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffOp k p.1) =
      HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffOp k p.1) *
        HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) (grading Z) := by
    rw [← map_mul, ← map_mul, hZ]
  have h2 := hc.odd_right (grading Z) (isOdd_cliffTensor A F p.2)
  rw [Grading.grading_grading] at h2
  change HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) Z *
      (HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffOp k p.1) +
        HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l p.2)) =
    (HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffOp k p.1) +
        HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l p.2)) *
      grading (HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) Z)
  rw [← (HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F)).map_grading]
  exact (mul_add _ _ _).trans ((congrArg₂ (· + ·) h1 h2.symm).trans (add_mul _ _ _).symm)

/-- `1 ⊗̂ M` lies in the commutant for `M` in the Clifford commutant of `Λ_l ⊗ F`. -/
lemma oneTensor_mem_cliffBottCliffComm {M : 𝓛[A](ExtH l ⊗ᴴ[A] F)} (hM : M ∈ cliffCommutant A F l) :
    HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) M ∈ cliffBottCliffComm A F k l := by
  refine mem_cliffBottCliffComm_iff.mpr fun p => ?_
  have hc := HilbTensor.gradedCommute_tensorOne_oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F)
  have h1 := hc.odd_left (isOdd_cliffOp p.1) M
  have h2 : HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) M *
      HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l p.2) =
      HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l p.2) *
        HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (grading M) := by
    rw [← map_mul, ← map_mul, mem_cliffCommutant_iff.mp hM p.2]
  change HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) M *
      (HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffOp k p.1) +
        HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l p.2)) =
    (HilbTensor.tensorOne A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffOp k p.1) +
        HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) (cliffTensor A F l p.2)) *
      grading (HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F) M)
  rw [← (HilbTensor.oneTensor A (ExtH k) (ExtH l ⊗ᴴ[A] F)).map_grading]
  exact (mul_add _ _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (add_mul _ _ _).symm)

/-- Vault `clifford_bott_family_properties_proof`, item 1 (compactness and commutation): the values
of `b_x ⋆ t` lie in the commutant and are compact, if `t = 1 ⊗̂ φ` with `φ` taking values in
`𝒦_l(F)`. -/
theorem cliffBottSumHom_mem (x : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](ExtH l ⊗ᴴ[A] F))
    (hφ : ∀ g, φ g ∈ cliffCompactsGen A F l) (g : 𝒮) :
    cliffBottSumHom x φ g ∈ (cliffBottCliffComm A F k l).infIdeal 𝒦[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A]
        F)) := by
  have hS : ∀ a b, cliffBottLeft A _ x a * cliffBottRight A _ φ b ∈
      (cliffBottCliffComm A F k l).infIdeal 𝒦[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) := fun a b => by
    refine ⟨?_, ?_⟩
    · exact (cliffBottCliffComm A F k l).mul_mem'
        (tensorOne_mem_cliffBottCliffComm fun x' => cliffBottCliffHom_mul_cliffOp x x' a)
        (oneTensor_mem_cliffBottCliffComm (hφ b).1)
    · have hZ : (cliffBottCliffSystem k).cliffHom x a ∈ 𝒦[ℂ](ExtH k) := by
        have := ClosedStarIdeal.mul_mem_left ((cliffBottCliffSystem k).cliffHom x a)
          (one_mem_compacts_ext k)
        rwa [mul_one] at this
      exact HilbTensor.tensorOne_mul_oneTensor_mem_compacts (B := A) hZ (hφ b).2
  exact gradedSum_mem _ _ _ ((cliffBottCliffComm A F k l).infIdeal _).toNonUnitalStarSubalgebra
    ((cliffBottCliffComm A F k l).infIdeal _).isClosed' hS g

/-- Conjugation by `𝗃_F` maps the commutant (intersected with the compacts) into `𝒦_{k+l}(F)`. -/
theorem cliffBottSumTensor_conj_mem {T : 𝓛[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F))}
    (hT : T ∈ (cliffBottCliffComm A F k l).infIdeal 𝒦[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F))) :
    (cliffBottSumTensor A F k l).conj T ∈ cliffCompactsGen A F (k + l) := by
  refine ⟨GradedSubalgebra.map_mem_gradedCommutant (cliffBottSumTensor A F k l).conj ?_ hT.1, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨cliffBottCliffPair A F k l (cliffBottSplitL v, cliffBottSplitR v), ⟨_, rfl⟩, ?_⟩
    rw [cliffBottCliffPair, cliffBottSumTensor_conj_cliffTensor, appendVec_cliffBottSplit]
  · have h := ((cliffBottSumTensor A F k l).toIsometry.embCompacts ⟨T, hT.2⟩).2
    rwa [EvenUnitary.embCompacts_toIsometry] at h

end Commutant

/-! ### The Bott family `β^k Θ` (vault `clifford_bott_family`) -/

section Family

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H : GHilb ℂ} {k l : ℕ}

/-- `h ↦ Θ(h)(y)`, as operators on `Λ_l ⊗ (H ⊗ A)`. -/
def cliffBottFiber (Θ : CliffFamily H A l) (y : V l) : 𝒮 →⋆ᵍ 𝓛[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  (cliffCompacts H A l).incl.comp ((C0.ev _ y).comp Θ)

lemma cliffBottFiber_apply (Θ : CliffFamily H A l) (y : V l) (g : 𝒮) :
    cliffBottFiber Θ y g = (cliffCompacts H A l).incl (Θ g y) := rfl

variable (k) in
/-- Vault `clifford_bott_family`: the Bott assignment at `(x, y)`,
`f ↦ 𝗃_H ((g ↦ g(c(x)) ⊗ 1) ⋆ (h ↦ 1 ⊗̂ Θ(h)(y)))(f) 𝗃_H⁻¹`, as a graded ⋆-homomorphism
`𝒮 → 𝓛_A(Λ_{k+l} ⊗ (H ⊗ A))`. -/
def cliffBottValueAt (Θ : CliffFamily H A l) (x : V k) (y : V l) :
    𝒮 →⋆ᵍ 𝓛[A](ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj.comp (cliffBottSumHom x (cliffBottFiber Θ y))

lemma cliffBottValueAt_apply (Θ : CliffFamily H A l) (x : V k) (y : V l) (f : 𝒮) :
    cliffBottValueAt k Θ x y f = (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj
      (gradedSum (cliffBottLeft A _ x) (cliffBottRight A _ (cliffBottFiber Θ y))
        (cliffBottLeft_gradedCommute x (cliffBottFiber Θ y)) f) := rfl

/-- Vault `clifford_bott_family_properties`, item 1 (values): `(β^k Θ)(f)(x, y) ∈ 𝒦^H_{k+l,A}`. -/
theorem cliffBottValueAt_mem (Θ : CliffFamily H A l) (x : V k) (y : V l) (f : 𝒮) :
    cliffBottValueAt k Θ x y f ∈ cliffCompacts H A (k + l) := by
  have hφ : ∀ g, cliffBottFiber Θ y g ∈ cliffCompactsGen A (H ⊗ᴴ[A] A) l := fun g => (Θ g y).2
  have h := cliffBottSumHom_mem (A := A) (F := H ⊗ᴴ[A] A) (k := k) (l := l) x (cliffBottFiber Θ y)
      hφ f
  exact cliffBottSumTensor_conj_mem h

variable (k) in
/-- The Bott assignment on `ℝᵏ × ℝˡ`, with values in `𝒦^H_{k+l,A}`. -/
def cliffBottValue (Θ : CliffFamily H A l) (p : V k × V l) :
    𝒮 →⋆ᵍ (cliffCompacts H A (k + l)).Carrier :=
  (cliffCompacts H A (k + l)).lift (cliffBottValueAt k Θ p.1 p.2) (cliffBottValueAt_mem Θ p.1 p.2)

lemma continuous_cliffBottValueAt (Θ : CliffFamily H A l) (f : 𝒮) :
    Continuous fun p : V k × V l => cliffBottValueAt k Θ p.1 p.2 f := by
  have hc : ∀ a b, Continuous fun p : V k × V l =>
      cliffBottLeft A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) p.1 a *
        cliffBottRight A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffBottFiber Θ p.2) b := fun a b =>
    ((gradedHom_continuous (HilbTensor.tensorOne A (ExtH k) _)).comp
      ((continuous_cliffBottCliffHom a).comp continuous_fst)).mul
    ((gradedHom_continuous (HilbTensor.oneTensor A (ExtH k) _)).comp
      ((gradedHom_continuous (cliffCompacts H A l).incl).comp
        ((Θ b).continuous.comp continuous_snd)))
  exact (gradedHom_continuous (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj).comp
    (continuous_gradedSum_family (fun p : V k × V l => cliffBottLeft A _ p.1)
      (fun p => cliffBottRight A _ (cliffBottFiber Θ p.2)) (fun p => cliffBottLeft_gradedCommute _
          _) hc f)

lemma tendsto_cliffBottValueAt (Θ : CliffFamily H A l) (f : 𝒮) :
    Filter.Tendsto (fun p : V k × V l => cliffBottValueAt k Θ p.1 p.2 f)
      (Filter.cocompact (V k × V l)) (nhds 0) := by
  have hc : ∀ a b, Filter.Tendsto (fun p : V k × V l =>
      cliffBottLeft A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) p.1 a *
        cliffBottRight A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffBottFiber Θ p.2) b)
      (Filter.cocompact (V k × V l)) (nhds 0) := fun a b => by
    rw [← Filter.coprod_cocompact, Filter.coprod, Filter.tendsto_sup]
    refine ⟨Filter.Tendsto.zero_mul_isBoundedUnder_le ?_ ?_,
      Filter.isBoundedUnder_le_mul_tendsto_zero ?_ ?_⟩
    · have h0 := ((gradedHom_continuous (HilbTensor.tensorOne A (ExtH k)
        (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)))).tendsto' 0 0 (map_zero _)).comp
        ((tendsto_cliffBottCliffHom a).comp
          (Filter.tendsto_comap (f := (Prod.fst : V k × V l → V k))))
      exact h0
    · exact Filter.isBoundedUnder_of ⟨‖b‖, fun p =>
        NonUnitalStarAlgHom.norm_apply_le (cliffBottRight A _ (cliffBottFiber Θ
            p.2)).toNonUnitalStarAlgHom b⟩
    · exact Filter.isBoundedUnder_of ⟨‖a‖, fun p =>
        NonUnitalStarAlgHom.norm_apply_le (cliffBottLeft A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A))
          p.1).toNonUnitalStarAlgHom a⟩
    · have h0 := ((gradedHom_continuous (HilbTensor.oneTensor A (ExtH k)
        (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)))).tendsto' 0 0 (map_zero _)).comp
        (((gradedHom_continuous (cliffCompacts H A l).incl).tendsto' 0 0 (map_zero _)).comp
          (((Θ b).zero_at_infty').comp
            (Filter.tendsto_comap (f := (Prod.snd : V k × V l → V l)))))
      exact h0
  exact ((gradedHom_continuous (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj).tendsto' 0 0
    (map_zero _)).comp (tendsto_gradedSum_family (fun p : V k × V l => cliffBottLeft A _ p.1)
      (fun p => cliffBottRight A _ (cliffBottFiber Θ p.2)) (fun p => cliffBottLeft_gradedCommute _
          _) hc f)

variable (k) in
/-- The Bott assignment as a family on `ℝᵏ × ℝˡ` (continuity and decay:
vault `clifford_bott_family_properties_proof`, item 1). -/
def cliffBottProdFamily (Θ : CliffFamily H A l) :
    𝒮 →⋆ᵍ C₀(V k × V l, (cliffCompacts H A (k + l)).Carrier) :=
  C0.ofHomFamily (cliffBottValue k Θ)
    (fun f => continuous_induced_rng.2 (continuous_cliffBottValueAt Θ f))
    (fun f => tendsto_subtype_rng.2 (tendsto_cliffBottValueAt Θ f))

variable (k) in
/-- Vault `clifford_bott_family` and `clifford_bott_family_properties`, item 1: the **Bott family**
`β^k Θ` of an `l`-family `Θ` on `H`, a `(k+l)`-family on `H`, with
`(β^k Θ)(f)(x, y) = 𝗃_H ((g ↦ g(c(x)) ⊗ 1) ⋆ (h ↦ 1 ⊗̂ Θ(h)(y)))(f) 𝗃_H⁻¹`
(`incl_cliffBottFamily_apply`), `(x, y) = appendVec x y ∈ ℝ^{k+l}`. -/
def cliffBottFamily (Θ : CliffFamily H A l) : CliffFamily H A (k + l) :=
  (C0.pullbackHomeomorph _ (cliffBottSplitEquiv k l).toHomeomorph).comp (cliffBottProdFamily k Θ)

/-- The defining formula of the Bott family (vault `clifford_bott_family`). -/
theorem incl_cliffBottFamily_apply (Θ : CliffFamily H A l) (f : 𝒮) (x : V k) (y : V l) :
    (cliffCompacts H A (k + l)).incl (cliffBottFamily k Θ f (Analysis.Exterior.appendVec x y)) =
      (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj
        (gradedSum (cliffBottLeft A _ x) (cliffBottRight A _ (cliffBottFiber Θ y))
          (cliffBottLeft_gradedCommute x (cliffBottFiber Θ y)) f) := by
  change cliffBottValueAt k Θ (cliffBottSplitEquiv k l (Analysis.Exterior.appendVec x y)).1
    (cliffBottSplitEquiv k l (Analysis.Exterior.appendVec x y)).2 f = _
  rw [cliffBottSplitEquiv_appendVec]
  rfl

lemma incl_cliffBottFamily_apply' (Θ : CliffFamily H A l) (f : 𝒮) (z : V (k + l)) :
    (cliffCompacts H A (k + l)).incl (cliffBottFamily k Θ f z) =
      cliffBottValueAt k Θ (cliffBottSplitL z) (cliffBottSplitR z) f := rfl

end Family

/-! ### Naturality of the Bott assignment under unitaries of the module -/

section Naturality

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G]
  [CStarModule Aᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule A G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [SMul Aᵐᵒᵖ G'] [CStarModule Aᵐᵒᵖ G']
  [CompleteSpace G'] [GradedHilbertModule A G']
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `(1 ⊗ W)(X ⊗ 1)(1 ⊗ W)⁻¹ = X ⊗ 1`. -/
lemma cliffBottModuleUnitary_conj_tensorOne (W : EvenUnitary A G G') (X : 𝓛[ℂ](K)) :
    (HilbTensor.moduleUnitary A K W).conj (HilbTensor.tensorOne A K G X) =
      HilbTensor.tensorOne A K G' X :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    rw [HilbTensor.tensorOne_tmul, HilbTensor.moduleUnitary_tmul, HilbTensor.moduleUnitary_tmul,
      HilbTensor.tensorOne_tmul]

/-- `(1 ⊗ W)(1 ⊗̂ T)(1 ⊗ W)⁻¹ = 1 ⊗̂ (W T W⁻¹)`. -/
lemma cliffBottModuleUnitary_conj_oneTensor (W : EvenUnitary A G G') (T : 𝓛[A](G)) :
    (HilbTensor.moduleUnitary A K W).conj (HilbTensor.oneTensor A K G T) =
      HilbTensor.oneTensor A K G' (W.conj T) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    rw [HilbTensor.oneTensor_tmul', HilbTensor.moduleUnitary_tmul, EvenUnitary.map_add,
      HilbTensor.moduleUnitary_tmul, HilbTensor.moduleUnitary_tmul, HilbTensor.oneTensor_tmul',
      EvenUnitary.conj_apply_apply, ← W.conj.map_grading, EvenUnitary.conj_apply_apply]

variable {k : ℕ}

/-- Naturality of `b_x ⋆ t` under `1 ⊗ W` (vault `graded_sum_properties`, item 1):
`(1 ⊗ W) (b_x ⋆ (1 ⊗̂ φ)) (1 ⊗ W)⁻¹ = b_x ⋆ (1 ⊗̂ W φ W⁻¹)`. -/
theorem cliffBottSumHom_conj (W : EvenUnitary A G G') (x : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) :
    (HilbTensor.moduleUnitary A (ExtH k) W).conj.comp (cliffBottSumHom x φ) =
      cliffBottSumHom x (W.conj.comp φ) :=
  (gradedSum_comp _ _ _ _).trans (gradedSum_congr _ _
    (GradedHom.ext fun _ => cliffBottModuleUnitary_conj_tensorOne W _)
    (GradedHom.ext fun _ => cliffBottModuleUnitary_conj_oneTensor W _))

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
  [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Aᵐᵒᵖ F'] [CStarModule Aᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule A F']
variable {l : ℕ}

/-- `𝗃_{F'} (1 ⊗ (1 ⊗ W)) = (1 ⊗ W) 𝗃_F`. -/
lemma cliffBottSumTensor_moduleUnitary (W : EvenUnitary A F F')
    (u : ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) :
    cliffBottSumTensor A F' k l (HilbTensor.moduleUnitary A (ExtH k)
        (HilbTensor.moduleUnitary A (ExtH l) W) u) =
      HilbTensor.moduleUnitary A (ExtH (k + l)) W (cliffBottSumTensor A F k l u) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom A F) (scalarHom A (ExtH l ⊗ᴴ[A] F))
    (f := fun u => cliffBottSumTensor A F' k l (HilbTensor.moduleUnitary A (ExtH k)
        (HilbTensor.moduleUnitary A (ExtH l) W) u))
    (g := fun u => HilbTensor.moduleUnitary A (ExtH (k + l)) W (cliffBottSumTensor A F k l u))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun a b x => by
      change cliffBottSumTensor A F' k l (HilbTensor.moduleUnitary A (ExtH k)
          (HilbTensor.moduleUnitary A (ExtH l) W) (HilbTensor.tmul A a (HilbTensor.tmul A b x))) =
        HilbTensor.moduleUnitary A (ExtH (k + l)) W
          (cliffBottSumTensor A F k l (HilbTensor.tmul A a (HilbTensor.tmul A b x)))
      rw [HilbTensor.moduleUnitary_tmul, HilbTensor.moduleUnitary_tmul,
          cliffBottSumTensor_tmul_tmul,
        cliffBottSumTensor_tmul_tmul, HilbTensor.moduleUnitary_tmul]) u

end Naturality

/-! ### Properties of Bott families (vault `clifford_bott_family_properties`, item 2) -/

section Moves

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H H' : GHilb ℂ} {k l : ℕ}

/-- The graded sum with the zero homomorphism vanishes (vault `graded_sum_properties`). -/
lemma cliffBott_gradedSum_zero_right {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] (φ : 𝒮 →⋆ᵍ C)
    (h : GradedHom.GradedCommute φ 0) : gradedSum φ 0 h = 0 :=
  gradedHom_ext_of_u_v ((gradedSum_u φ 0 h).trans (mul_zero (φ u)))
    ((gradedSum_v φ 0 h).trans (by
      change φ v * 0 + φ u * 0 = 0
      rw [mul_zero, mul_zero, add_zero]))

lemma cliffBottSumHom_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G]
    [CStarModule Aᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule A G] (x : V k)
    (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) (hφ : ∀ g, φ g = 0) : cliffBottSumHom (A := A) (G := G) x φ = 0 :=
  gradedHom_ext_of_u_v
    (by rw [cliffBottSumHom_u, cliffBottRight_apply, hφ, map_zero, mul_zero]; rfl)
    (by rw [cliffBottSumHom_v, cliffBottRight_apply, cliffBottRight_apply, hφ, hφ, map_zero,
        mul_zero, mul_zero,
      add_zero]; rfl)

/-- Vault `clifford_bott_family_properties`, item 2: `β^k 0 = 0`. -/
theorem cliffBottFamily_zero : cliffBottFamily k (0 : CliffFamily H A l) = 0 := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun z => ?_
  apply GradedSubalgebra.incl_injective (S := cliffCompacts H A (k + l))
  change (cliffBottSumTensor A _ k l).conj (cliffBottSumHom (cliffBottSplitL z)
      (cliffBottFiber (0 : CliffFamily H A l) (cliffBottSplitR z)) f) = (cliffCompacts H A (k +
          l)).incl 0
  rw [cliffBottSumHom_zero _ _ fun g => (map_zero (cliffCompacts H A l).incl :)]
  exact (map_zero _).trans (map_zero _).symm

/-- Vault `clifford_bott_family_properties`, item 2 (unitaries):
`β^k(Ad(1 ⊗ (w ⊗ 1)) Θ) = Ad(1 ⊗ (w ⊗ 1)) β^k Θ`. -/
theorem cliffBottFamily_conj (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A l) :
    cliffBottFamily k (cliffFamilyConj w Θ) = cliffFamilyConj w (cliffBottFamily k Θ) := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun z => ?_
  apply GradedSubalgebra.incl_injective (S := cliffCompacts H' A (k + l))
  set U := InteriorTensor.unitaryTensor (scalarHom A A) w
  have hfib : cliffBottFiber (cliffFamilyConj w Θ) (cliffBottSplitR z) =
      (HilbTensor.moduleUnitary A (ExtH l) U).conj.comp (cliffBottFiber Θ (cliffBottSplitR z)) :=
    GradedHom.ext fun g => incl_cliffFamilyConj_apply w Θ g (cliffBottSplitR z)
  have h1 := incl_cliffFamilyConj_apply w (cliffBottFamily k Θ) f z
  have h2 := DFunLike.congr_fun (cliffBottSumHom_conj (HilbTensor.moduleUnitary A (ExtH l) U)
    (cliffBottSplitL z) (cliffBottFiber Θ (cliffBottSplitR z))) f
  rw [h1]
  change (cliffBottSumTensor A _ k l).conj (cliffBottSumHom (cliffBottSplitL z)
      (cliffBottFiber (cliffFamilyConj w Θ) (cliffBottSplitR z)) f) =
    (HilbTensor.moduleUnitary A (ExtH (k + l)) U).conj ((cliffBottSumTensor A _ k l).conj
      (cliffBottSumHom (cliffBottSplitL z) (cliffBottFiber Θ (cliffBottSplitR z)) f))
  have h3 : cliffBottSumHom (cliffBottSplitL z)
      (cliffBottFiber (cliffFamilyConj w Θ) (cliffBottSplitR z)) f =
      (HilbTensor.moduleUnitary A (ExtH k) (HilbTensor.moduleUnitary A (ExtH l) U)).conj
        (cliffBottSumHom (cliffBottSplitL z) (cliffBottFiber Θ (cliffBottSplitR z)) f) :=
    (congrArg (fun φ => cliffBottSumHom (cliffBottSplitL z) φ f) hfib).trans h2.symm
  have h4 := evenUnitary_conj_conj_of_comm _ _ _ _ (cliffBottSumTensor_moduleUnitary
    (k := k) (l := l) U) (cliffBottSumHom (cliffBottSplitL z) (cliffBottFiber Θ (cliffBottSplitR
        z)) f)
  exact (congrArg (cliffBottSumTensor A _ k l).conj h3).trans h4

end Moves

/-! ### Homotopies (vault `clifford_bott_family_properties`, item 2) -/

section Homotopy

open scoped IndexTheory.KTheory.Cb

/-- A map whose distances are dominated by those of a continuous map is continuous. -/
lemma cliffBott_continuous_of_dist_le {P β γ : Type*} [TopologicalSpace P] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {F : P → β} {G : P → γ} (hG : Continuous G)
    (h : ∀ s t, dist (F s) (F t) ≤ dist (G s) (G t)) : Continuous F :=
  continuous_iff_continuousAt.2 fun s => Metric.tendsto_nhds.2 fun ε hε =>
    (Metric.tendsto_nhds.1 (hG.tendsto s) ε hε).mono fun t ht => (h t s).trans_lt ht

/-- Graded ⋆-homomorphisms are `1`-Lipschitz. -/
lemma cliffBott_dist_gradedHom_le {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    [NonUnitalCStarAlgebra Y] [Grading Y] (φ : X →⋆ᵍ Y) (a b : X) :
    dist (φ a) (φ b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _

/-- Distances in a closed graded subalgebra are those of the ambient algebra. -/
lemma cliffBott_dist_carrier {X : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    (S : GradedSubalgebra X)
    (a b : S.Carrier) : dist a b = dist (S.incl a) (S.incl b) := rfl

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H : GHilb ℂ} {k l : ℕ}

variable (k) in
/-- `p ↦ b_{p.1}` as a homomorphism into `C_b(ℝᵏ × ℝˡ, 𝓛_A(Λ_k ⊗ (Λ_l ⊗ (H ⊗ A))))`. -/
def cliffBottLeftCb (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (l : ℕ) :
    𝒮 →⋆ᵍ (V k × V l →ᵇ 𝓛[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)))) :=
  Cb.ofHomFamily (fun p : V k × V l => cliffBottLeft A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) p.1)
    fun a => (gradedHom_continuous (HilbTensor.tensorOne A (ExtH k) _)).comp
      ((continuous_cliffBottCliffHom a).comp continuous_fst)

variable (k) in
/-- `p ↦ t_{p.2}` as a homomorphism into `C_b(ℝᵏ × ℝˡ, 𝓛_A(Λ_k ⊗ (Λ_l ⊗ (H ⊗ A))))`. -/
def cliffBottRightCb (Θ : CliffFamily H A l) :
    𝒮 →⋆ᵍ (V k × V l →ᵇ 𝓛[A](ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)))) :=
  Cb.ofHomFamily (fun p : V k × V l =>
      cliffBottRight A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffBottFiber Θ p.2))
    fun b => (gradedHom_continuous (HilbTensor.oneTensor A (ExtH k) _)).comp
      ((gradedHom_continuous (cliffCompacts H A l).incl).comp ((Θ b).continuous.comp
          continuous_snd))

lemma cliffBottCb_gradedCommute (Θ : CliffFamily H A l) :
    GradedHom.GradedCommute (cliffBottLeftCb k H A l) (cliffBottRightCb k Θ) :=
  Cb.gradedCommute_ofHomFamily _ _ fun _ => cliffBottLeft_gradedCommute _ _

lemma dist_cliffBottRightCb_le (Θ Θ' : CliffFamily H A l) (b : 𝒮) :
    dist (cliffBottRightCb k Θ b) (cliffBottRightCb k Θ' b) ≤ dist (Θ b) (Θ' b) :=
  (BoundedContinuousFunction.dist_le dist_nonneg).2 fun p =>
    (cliffBott_dist_gradedHom_le
      ((HilbTensor.oneTensor A (ExtH k) _).comp (cliffCompacts H A l).incl)
      (Θ b p.2) (Θ' b p.2)).trans
      ((BoundedContinuousFunction.dist_coe_le_dist (f := (Θ b).toBCF) (g := (Θ' b).toBCF)
        p.2).trans_eq ZeroAtInftyContinuousMap.dist_toBCF_eq_dist)

lemma dist_cliffBottFamily_le (Θ Θ' : CliffFamily H A l) (f : 𝒮) :
    dist (cliffBottFamily k Θ f) (cliffBottFamily k Θ' f) ≤
      dist (gradedSum (cliffBottLeftCb k H A l) (cliffBottRightCb k Θ)
          (cliffBottCb_gradedCommute Θ) f)
        (gradedSum (cliffBottLeftCb k H A l) (cliffBottRightCb k Θ')
          (cliffBottCb_gradedCommute Θ') f) := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun z => ?_
  have e : ∀ Θ₀ : CliffFamily H A l,
      gradedSum (cliffBottLeftCb k H A l) (cliffBottRightCb k Θ₀)
        (cliffBottCb_gradedCommute Θ₀) f (cliffBottSplitL z, cliffBottSplitR z) =
      cliffBottSumHom (cliffBottSplitL z) (cliffBottFiber Θ₀ (cliffBottSplitR z)) f := fun Θ₀ =>
    Cb.gradedSum_ofHomFamily_apply _ _ (fun _ => cliffBottLeft_gradedCommute _ _) f _
  change dist (cliffBottFamily k Θ f z) (cliffBottFamily k Θ' f z) ≤ _
  refine (cliffBott_dist_carrier (cliffCompacts H A (k + l)) _ _).le.trans ?_
  refine (cliffBott_dist_gradedHom_le (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj
    (cliffBottSumHom (cliffBottSplitL z) (cliffBottFiber Θ (cliffBottSplitR z)) f)
    (cliffBottSumHom (cliffBottSplitL z) (cliffBottFiber Θ' (cliffBottSplitR z)) f)).trans ?_
  exact (le_of_eq (congrArg₂ dist (e Θ) (e Θ')).symm).trans
    (BoundedContinuousFunction.dist_coe_le_dist _)

/-- Vault `clifford_bott_family_properties`, item 2 (homotopies): if `s ↦ Θ_s(f)` is continuous
for the supremum norm for every `f`, so is `s ↦ (β^k Θ_s)(f)`. Stated for any parameter space. -/
theorem continuous_cliffBottFamily {P : Type*} [TopologicalSpace P] (Θ : P → CliffFamily H A l)
    (hΘ : ∀ f, Continuous fun s => Θ s f) (f : 𝒮) :
    Continuous fun s => cliffBottFamily k (Θ s) f := by
  have hT : ∀ b, Continuous fun s => cliffBottRightCb k (Θ s) b := fun b =>
    cliffBott_continuous_of_dist_le (hΘ b) fun s t => dist_cliffBottRightCb_le _ _ b
  have hG := continuous_gradedSum_family (fun _ : P => cliffBottLeftCb k H A l)
    (fun s => cliffBottRightCb k (Θ s)) (fun s => cliffBottCb_gradedCommute (Θ s))
    (fun a b => continuous_const.mul (hT b)) f
  exact cliffBott_continuous_of_dist_le hG fun s t => dist_cliffBottFamily_le _ _ f

end Homotopy

/-! ### Direct sums (vault `clifford_bott_family_properties_proof`, item 2) -/

section SumGen

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {G G₁ G₂ : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
  [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [SMul Aᵐᵒᵖ G₁] [CStarModule Aᵐᵒᵖ G₁]
  [CompleteSpace G₁] [GradedHilbertModule A G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [SMul Aᵐᵒᵖ G₂] [CStarModule Aᵐᵒᵖ G₂]
  [CompleteSpace G₂] [GradedHilbertModule A G₂]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

lemma cliffBott_blockDiag_add (S S' : 𝓛[A](G₁)) (T T' : 𝓛[A](G₂)) :
    S.blockDiag T + S'.blockDiag T' = (S + S').blockDiag (T + T') :=
  Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl

/-- `D (1 ⊗̂ (M₁ ⊕ M₂)) D⁻¹ = (1 ⊗̂ M₁) ⊕ (1 ⊗̂ M₂)` for `D : K ⊗ (G₁ ⊕ G₂) ≅ (K ⊗ G₁) ⊕ (K ⊗
G₂)`. -/
lemma cliffBott_sumUnitaryRight_conj_oneTensor (M₁ : 𝓛[A](G₁)) (M₂ : 𝓛[A](G₂)) :
    (HilbTensor.sumUnitaryRight A K G₁ G₂).conj
        (HilbTensor.oneTensor A K (G₁ ⊕[A] G₂) (M₁.blockDiag M₂)) =
      (HilbTensor.oneTensor A K G₁ M₁).blockDiag (HilbTensor.oneTensor A K G₂ M₂) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ w => by
    rw [HilbTensor.oneTensor_tmul', EvenUnitary.map_add, HilbTensor.sumUnitaryRight_tmul,
      HilbTensor.sumUnitaryRight_tmul, HilbTensor.sumUnitaryRight_tmul]
    ext
    · change _ = HilbTensor.oneTensor A K G₁ M₁ (HilbTensor.tmul A ξ w.1)
      rw [HilbTensor.oneTensor_tmul']
      rfl
    · change _ = HilbTensor.oneTensor A K G₂ M₂ (HilbTensor.tmul A ξ w.2)
      rw [HilbTensor.oneTensor_tmul']
      rfl

variable {k : ℕ}

/-- The graded sum of block-diagonal factors is block diagonal (vault
`clifford_bott_family_properties_proof`, item 2, "Direct sums"). -/
theorem cliffBottSumHom_blockDiag (J : EvenUnitary A G (G₁ ⊕[A] G₂)) (x : V k)
    (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) (φ₁ : 𝒮 →⋆ᵍ 𝓛[A](G₁)) (φ₂ : 𝒮 →⋆ᵍ 𝓛[A](G₂))
    (hφ : ∀ g, J.conj (φ g) = (φ₁ g).blockDiag (φ₂ g)) (f : 𝒮) :
    (tensorSumUnitary' (ExtH k) J).conj (cliffBottSumHom x φ f) =
      (cliffBottSumHom x φ₁ f).blockDiag (cliffBottSumHom x φ₂ f) := by
  have hb : ∀ g, (tensorSumUnitary' (ExtH k) J).conj (cliffBottLeft A G x g) =
      (cliffBottLeft A G₁ x g).blockDiag (cliffBottLeft A G₂ x g) := fun g =>
    tensorSumUnitary'_conj_tensorOne J _
  have ht : ∀ g, (tensorSumUnitary' (ExtH k) J).conj (cliffBottRight A G φ g) =
      (cliffBottRight A G₁ φ₁ g).blockDiag (cliffBottRight A G₂ φ₂ g) := fun g => by
    rw [tensorSumUnitary', EvenUnitary.conj_trans, cliffBottRight_apply,
      cliffBottModuleUnitary_conj_oneTensor, hφ]
    exact cliffBott_sumUnitaryRight_conj_oneTensor _ _
  have hu : (tensorSumUnitary' (ExtH k) J).conj (cliffBottSumHom x φ u) =
      (cliffBottSumHom x φ₁ u).blockDiag (cliffBottSumHom x φ₂ u) := by
    rw [cliffBottSumHom_u, map_mul, hb, ht, cliffBottSumHom_u, cliffBottSumHom_u]
    rfl
  have hv : (tensorSumUnitary' (ExtH k) J).conj (cliffBottSumHom x φ v) =
      (cliffBottSumHom x φ₁ v).blockDiag (cliffBottSumHom x φ₂ v) := by
    rw [cliffBottSumHom_v, map_add, map_mul, map_mul, hb, hb, ht, ht, cliffBottSumHom_v,
      cliffBottSumHom_v]
    exact Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl
  have key := gradedHom_ext_of_u_v
    (F := (tensorSumUnitary' (ExtH k) J).conj.comp (cliffBottSumHom x φ))
    (G := (blockDiagHom A (ExtH k ⊗ᴴ[A] G₁) (ExtH k ⊗ᴴ[A] G₂)).comp
      ((cliffBottSumHom x φ₁).prod (cliffBottSumHom x φ₂))) hu hv
  have h := DFunLike.congr_fun key f
  exact h

variable {F F₁ F₂ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Aᵐᵒᵖ F₁] [CStarModule Aᵐᵒᵖ F₁]
  [CompleteSpace F₁] [GradedHilbertModule A F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Aᵐᵒᵖ F₂] [CStarModule Aᵐᵒᵖ F₂]
  [CompleteSpace F₂] [GradedHilbertModule A F₂]
variable {l : ℕ}

/-- `D_{k+l} 𝗃_F = (𝗃_{F₁} ⊕ 𝗃_{F₂}) D̃` (vault `clifford_bott_family_properties_proof`, item 2). -/
lemma cliffBottSumTensor_sum (U : EvenUnitary A F (F₁ ⊕[A] F₂))
    (e : ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) :
    tensorSumUnitary' (ExtH (k + l)) U (cliffBottSumTensor A F k l e) =
      (cliffBottSumTensor A F₁ k l).sumMap (cliffBottSumTensor A F₂ k l)
        (tensorSumUnitary' (ExtH k) (tensorSumUnitary' (ExtH l) U) e) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom A F) (scalarHom A (ExtH l ⊗ᴴ[A] F))
    (f := fun e => tensorSumUnitary' (ExtH (k + l)) U (cliffBottSumTensor A F k l e))
    (g := fun e => (cliffBottSumTensor A F₁ k l).sumMap (cliffBottSumTensor A F₂ k l)
        (tensorSumUnitary' (ExtH k) (tensorSumUnitary' (ExtH l) U) e))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun a b x => by
      change tensorSumUnitary' (ExtH (k + l)) U (cliffBottSumTensor A F k l
          (HilbTensor.tmul A a (HilbTensor.tmul A b x))) =
        (cliffBottSumTensor A F₁ k l).sumMap (cliffBottSumTensor A F₂ k l)
          (tensorSumUnitary' (ExtH k) (tensorSumUnitary' (ExtH l) U)
            (HilbTensor.tmul A a (HilbTensor.tmul A b x)))
      simp only [tensorSumUnitary', EvenUnitary.trans_apply, cliffBottSumTensor_tmul_tmul,
        HilbTensor.moduleUnitary_tmul, HilbTensor.sumUnitaryRight_tmul,
        EvenUnitary.sumMap_apply, HilbertModules.DirectSum.mk_fst,
        HilbertModules.DirectSum.mk_snd]) e

end SumGen

/-! ### Direct sums and the induced homomorphism `β^k_{l,A}` -/

section Descent

variable {k l : ℕ}
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H H' : GHilb ℂ}

/-- Vault `clifford_bott_family_properties`, item 2 (direct sums):
`β^k(Θ ⊕ Θ') = β^k Θ ⊕ β^k Θ'`. -/
theorem cliffBottFamily_sum (Θ : CliffFamily H A l) (Θ' : CliffFamily H' A l) :
    cliffBottFamily k (cliffFamilySum Θ Θ') =
      cliffFamilySum (cliffBottFamily k Θ) (cliffBottFamily k Θ') := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun z => ?_
  apply GradedSubalgebra.incl_injective (S := cliffCompacts (H.sum H') A (k + l))
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Analysis.Exterior.appendVec x y :=
    ⟨_, _, (appendVec_cliffBottSplit z).symm⟩
  have hφ : ∀ g, (cliffSumUnitary H H' A l).conj (cliffBottFiber (cliffFamilySum Θ Θ') y g) =
      (cliffBottFiber Θ y g).blockDiag (cliffBottFiber Θ' y g) := fun g =>
    (congrArg (cliffSumUnitary H H' A l).conj (incl_cliffFamilySum_apply Θ Θ' g y)).trans
      (evenUnitary_conj_symm_conj _ _)
  have hS := cliffBottSumHom_blockDiag (k := k) (cliffSumUnitary H H' A l) x
    (cliffBottFiber (cliffFamilySum Θ Θ') y) (cliffBottFiber Θ y) (cliffBottFiber Θ' y) hφ f
  have hS' := EvenUnitary.symm_conj_eq_of_conj_eq _ hS
  have hrel : ∀ e, cliffSumUnitary H H' A (k + l)
      (cliffBottSumTensor A ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A) k l e) =
      (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).sumMap (cliffBottSumTensor A (H' ⊗ᴴ[A] A) k l)
        (tensorSumUnitary' (ExtH k) (cliffSumUnitary H H' A l) e) :=
    cliffBottSumTensor_sum (k := k) (l := l) (InteriorTensor.sumUnitary (scalarHom A A))
  have h4 := evenUnitary_conj_conj_of_comm
    (tensorSumUnitary' (ExtH k) (cliffSumUnitary H H' A l)).symm
    (cliffBottSumTensor A ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A) k l)
    ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).sumMap (cliffBottSumTensor A (H' ⊗ᴴ[A] A) k l))
    (cliffSumUnitary H H' A (k + l)).symm (fun w =>
      ((cliffSumUnitary H H' A (k + l)).symm_apply_apply _).symm.trans
        (congrArg (cliffSumUnitary H H' A (k + l)).symm ((hrel _).trans (congrArg _
          ((tensorSumUnitary' (ExtH k) (cliffSumUnitary H H' A l)).apply_symm_apply w)))))
    (((cliffBottSumHom x (cliffBottFiber Θ y) f)).blockDiag
      (cliffBottSumHom x (cliffBottFiber Θ' y) f))
  have hSig : ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).sumMap
      (cliffBottSumTensor A (H' ⊗ᴴ[A] A) k l)).conj
        ((cliffBottSumHom x (cliffBottFiber Θ y) f).blockDiag
          (cliffBottSumHom x (cliffBottFiber Θ' y) f)) =
      ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj (cliffBottSumHom x (cliffBottFiber Θ y)
          f)).blockDiag
        ((cliffBottSumTensor A (H' ⊗ᴴ[A] A) k l).conj
          (cliffBottSumHom x (cliffBottFiber Θ' y) f)) :=
    (EvenUnitary.conj_eq_iff _).2 fun w => HilbertModules.DirectSum.ext
      (EvenUnitary.conj_apply_apply _ _ _).symm (EvenUnitary.conj_apply_apply _ _ _).symm
  have hR := incl_cliffFamilySum_apply (cliffBottFamily k Θ) (cliffBottFamily k Θ') f
    (Analysis.Exterior.appendVec x y)
  have h1 : (cliffCompacts H A (k + l)).incl (cliffBottFamily k Θ f
      (Analysis.Exterior.appendVec x y)) =
      (cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj (cliffBottSumHom x (cliffBottFiber Θ y) f) :=
    incl_cliffBottFamily_apply Θ f x y
  have h2 : (cliffCompacts H' A (k + l)).incl (cliffBottFamily k Θ' f
      (Analysis.Exterior.appendVec x y)) =
      (cliffBottSumTensor A (H' ⊗ᴴ[A] A) k l).conj
        (cliffBottSumHom x (cliffBottFiber Θ' y) f) :=
    incl_cliffBottFamily_apply Θ' f x y
  have hL : (cliffCompacts (H.sum H') A (k + l)).incl (cliffBottFamily k (cliffFamilySum Θ Θ') f
      (Analysis.Exterior.appendVec x y)) =
      (cliffBottSumTensor A ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A) k l).conj
        (cliffBottSumHom x (cliffBottFiber (cliffFamilySum Θ Θ') y) f) :=
    incl_cliffBottFamily_apply (cliffFamilySum Θ Θ') f x y
  have hbd := congrArg (cliffSumUnitary H H' A (k + l)).symm.conj
    (congrArg₂ Adjointable.blockDiag h1 h2)
  exact hL.trans ((congrArg (cliffBottSumTensor A _ k l).conj hS'.symm).trans
    (h4.trans ((congrArg (cliffSumUnitary H H' A (k + l)).symm.conj hSig).trans
      (hbd.symm.trans hR.symm))))

variable (k l A) in
/-- Vault `clifford_bott_family_properties`, item 2: there is a unique group homomorphism
`β^k_{l,A} : K(𝒞_l ⊗̂ A) → K(𝒞_{k+l} ⊗̂ A)` with `β^k_{l,A}[Θ]_l = [β^k Θ]_{k+l}` for all
`l`-families `Θ` on separable graded Hilbert spaces (descent, `cliffFamilyClass_descent`). -/
theorem existsUnique_cliffBottHom :
    ∃! J : K (cliffCoeffAlg A l) →+ K (cliffCoeffAlg A (k + l)),
      ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H A l),
        J (cliffFamilyClass Θ) = cliffFamilyClass (cliffBottFamily k Θ) :=
  cliffFamilyClass_descent (fun H _ Θ => cliffFamilyClass (cliffBottFamily k Θ))
    (fun H H' _ _ w Θ => by
      rw [cliffBottFamily_conj, cliffFamilyClass_conj])
    (fun H _ Θ hΘ => cliffFamilyClass_eq_of_homotopy (fun s => cliffBottFamily k (Θ s))
      (continuous_cliffBottFamily Θ hΘ))
    (fun H H' _ _ _ Θ Θ' => by
      change cliffFamilyClass (cliffBottFamily k (cliffFamilySum Θ Θ')) =
        cliffFamilyClass (cliffBottFamily k Θ) + cliffFamilyClass (cliffBottFamily k Θ')
      rw [cliffBottFamily_sum, cliffFamilyClass_sum])
    (fun H _ => by
      change cliffFamilyClass (cliffBottFamily k (0 : CliffFamily H A l)) = 0
      rw [cliffBottFamily_zero, cliffFamilyClass_zero])

variable (k l A) in
/-- Vault `clifford_bott_family_properties`, item 2: the homomorphism
`β^k_{l,A} : K_l(A) = K(𝒞_l ⊗̂ A) → K_{k+l}(A) = K(𝒞_{k+l} ⊗̂ A)`. -/
def cliffBottHom : K (cliffCoeffAlg A l) →+ K (cliffCoeffAlg A (k + l)) :=
  (existsUnique_cliffBottHom k l A).exists.choose

/-- Vault `clifford_bott_family_properties`, item 2: `β^k_{l,A}[Θ]_l = [β^k Θ]_{k+l}`. -/
theorem cliffBottHom_cliffFamilyClass [TopologicalSpace.SeparableSpace H]
    (Θ : CliffFamily H A l) :
    cliffBottHom k l A (cliffFamilyClass Θ) = cliffFamilyClass (cliffBottFamily k Θ) :=
  (existsUnique_cliffBottHom k l A).exists.choose_spec H Θ

/-- Uniqueness of `β^k_{l,A}`. -/
theorem cliffBottHom_unique (J : K (cliffCoeffAlg A l) →+ K (cliffCoeffAlg A (k + l)))
    (hJ : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H A l),
      J (cliffFamilyClass Θ) = cliffFamilyClass (cliffBottFamily k Θ)) :
    J = cliffBottHom k l A :=
  (existsUnique_cliffBottHom k l A).unique hJ fun _ _ Θ => cliffBottHom_cliffFamilyClass Θ

/-! #### The case `l = 0`: `β^n_{0,A} : K(A) → K(𝒞_n ⊗̂ A)` -/

variable (k A) in
/-- Vault `clifford_bott_family_properties`, item 2, for `l = 0` with the class `[Θ]_0 ∈ K(A)`:
a unique group homomorphism `β^k_{0,A} : K(A) → K(𝒞_k ⊗̂ A)` with
`β^k_{0,A}[Θ]_0 = [β^k Θ]_k` (descent, `cliffFamilyClass0_descent`). -/
theorem existsUnique_cliffBottHom0 :
    ∃! J : K A →+ K (cliffCoeffAlg A (k + 0)),
      ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H A 0),
        J (cliffFamilyClass0 Θ) = cliffFamilyClass (cliffBottFamily k Θ) :=
  cliffFamilyClass0_descent (fun H _ Θ => cliffFamilyClass (cliffBottFamily k Θ))
    (fun H H' _ _ w Θ => by
      rw [cliffBottFamily_conj, cliffFamilyClass_conj])
    (fun H _ Θ hΘ => cliffFamilyClass_eq_of_homotopy (fun s => cliffBottFamily k (Θ s))
      (continuous_cliffBottFamily Θ hΘ))
    (fun H H' _ _ _ Θ Θ' => by
      change cliffFamilyClass (cliffBottFamily k (cliffFamilySum Θ Θ')) =
        cliffFamilyClass (cliffBottFamily k Θ) + cliffFamilyClass (cliffBottFamily k Θ')
      rw [cliffBottFamily_sum, cliffFamilyClass_sum])
    (fun H _ => by
      change cliffFamilyClass (cliffBottFamily k (0 : CliffFamily H A 0)) = 0
      rw [cliffBottFamily_zero, cliffFamilyClass_zero])

variable (k A) in
/-- The homomorphism `β^k_{0,A} : K(A) → K(𝒞_k ⊗̂ A)` (`k + 0` is `k` by definition, so
`[β^k Θ]_{k+0} ∈ K(𝒞_k ⊗̂ A)`). -/
def cliffBottHom0 : K A →+ K (cliffCoeffAlg A k) :=
  (existsUnique_cliffBottHom0 k A).exists.choose

/-- `β^k_{0,A}[Θ]_0 = [β^k Θ]_k`. -/
theorem cliffBottHom0_cliffFamilyClass0 [TopologicalSpace.SeparableSpace H]
    (Θ : CliffFamily H A 0) :
    cliffBottHom0 k A (cliffFamilyClass0 Θ) = cliffFamilyClass (cliffBottFamily k Θ) :=
  (existsUnique_cliffBottHom0 k A).exists.choose_spec H Θ

end Descent

/-! ### `1 ⊕ r` and `Λ(1 ⊕ r) 𝗃 = 𝗃 (1 ⊗ Λ(r))` (vault `clifford_bott_family_properties_proof`,
item 3) -/

section Oplus

variable {k l : ℕ}

lemma cliffBott_norm_sq_appendVec (x : V k) (y : V l) :
    ‖Analysis.Exterior.appendVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, Analysis.Exterior.appendVec_castAdd,
    Analysis.Exterior.appendVec_natAdd]

variable (k) in
/-- `1 ⊕ r ∈ O(k + l)` for `r ∈ O(l)`: `(x, y) ↦ (x, r y)`. -/
def cliffBottOplus (r : V l ≃ₗᵢ[ℝ] V l) : V (k + l) ≃ₗᵢ[ℝ] V (k + l) where
  toLinearEquiv := ((cliffBottSplitEquiv k l).toLinearEquiv.trans
    ((LinearEquiv.refl ℝ (V k)).prodCongr r.toLinearEquiv)).trans
    (cliffBottSplitEquiv k l).symm.toLinearEquiv
  norm_map' z := by
    change ‖Analysis.Exterior.appendVec (cliffBottSplitL z) (r (cliffBottSplitR z))‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), cliffBott_norm_sq_appendVec, r.norm_map,
      ← cliffBott_norm_sq_appendVec, appendVec_cliffBottSplit]

@[simp] lemma cliffBottOplus_appendVec (r : V l ≃ₗᵢ[ℝ] V l) (x : V k) (y : V l) :
    cliffBottOplus k r (Analysis.Exterior.appendVec x y) =
      Analysis.Exterior.appendVec x (r y) := by
  change Analysis.Exterior.appendVec (cliffBottSplitL (Analysis.Exterior.appendVec x y))
    (r (cliffBottSplitR (Analysis.Exterior.appendVec x y))) = _
  rw [cliffBottSplitL_appendVec, cliffBottSplitR_appendVec]

@[simp] lemma cliffBottOplus_symm_appendVec (r : V l ≃ₗᵢ[ℝ] V l) (x : V k) (y : V l) :
    (cliffBottOplus k r).symm (Analysis.Exterior.appendVec x y) =
      Analysis.Exterior.appendVec x (r.symm y) := by
  rw [LinearIsometryEquiv.symm_apply_eq, cliffBottOplus_appendVec,
    LinearIsometryEquiv.apply_symm_apply]

/-- Operators on `Λ_k ⊗ Λ_l` agree if they agree on simple tensors. -/
lemma cliffBottTensor_ext {S T : Analysis.Exterior.ΛTensor k l →L[ℂ] Analysis.Exterior.ΛTensor k l}
    (h : ∀ a b, S (Analysis.Exterior.tmul a b) = T (Analysis.Exterior.tmul a b)) : S = T := by
  ext1 z
  rw [← cliffBottTmul_sum_basisVec z, map_sum, map_sum]
  simp only [map_smul, h]

/-- An operator intertwining `ε(v)` with `ε(g v)` and fixing the vacuum `e_∅` is `Λ(g)`. -/
lemma cliffBott_eq_extMapOp {n : ℕ} (g : V n ≃ₗᵢ[ℝ] V n)
    (T : Analysis.Exterior.Λ n →L[ℂ] Analysis.Exterior.Λ n)
    (hT : ∀ v, T * Analysis.Exterior.eps n v = Analysis.Exterior.eps n (g v) * T)
    (h0 : T (Analysis.Exterior.basisVec ∅) = Analysis.Exterior.basisVec ∅) :
    T = Analysis.Exterior.extMapOp g := by
  have key : ∀ (p : ℕ) (u : Fin p → V n),
      T (Analysis.Exterior.wedge u) = Analysis.Exterior.wedge (g ∘ u) := by
    intro p
    induction p with
    | zero => intro u; rw [Analysis.Exterior.wedge_zero, h0]; rfl
    | succ p ih =>
      intro u
      have h : T (Analysis.Exterior.eps n (u 0) (Analysis.Exterior.wedge (Fin.tail u))) =
          Analysis.Exterior.eps n (g (u 0)) (T (Analysis.Exterior.wedge (Fin.tail u))) :=
        congrArg (fun S => S (Analysis.Exterior.wedge (Fin.tail u))) (hT (u 0))
      rw [Analysis.Exterior.wedge_succ, Analysis.Exterior.wedge_succ]
      change T (Analysis.Exterior.eps n (u 0) (Analysis.Exterior.wedge (Fin.tail u))) = _
      rw [h, ih]
      rfl
  refine Analysis.Exterior.ext_basisVec fun I => ?_
  rw [Analysis.Exterior.basisVec_eq_wedge, key, Analysis.Exterior.extMapOp_apply,
    Analysis.Exterior.extMap_wedge]

/-- `(1 ⊗ Λ(r)) (ε(x) ⊗ 1 + 1 ⊗̂ ε(y)) = (ε(x) ⊗ 1 + 1 ⊗̂ ε(r y)) (1 ⊗ Λ(r))`. -/
lemma cliffBott_oneTensorOp_comm (r : V l ≃ₗᵢ[ℝ] V l) (x : V k) (y : V l) :
    Analysis.Exterior.oneTensorOp (Analysis.Exterior.extMapOp r) *
        (Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x) +
          Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l y)) =
      (Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x) +
          Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l (r y))) *
        Analysis.Exterior.oneTensorOp (Analysis.Exterior.extMapOp r) := by
  refine cliffBottTensor_ext fun a b => ?_
  have h : Analysis.Exterior.extMapOp r (Analysis.Exterior.eps l y b) =
      Analysis.Exterior.eps l (r y) (Analysis.Exterior.extMapOp r b) :=
    congrArg (fun S => S b) (Analysis.Exterior.extMapOp_mul_eps r y)
  change Analysis.Exterior.oneTensorOp (Analysis.Exterior.extMapOp r)
      (Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x) (Analysis.Exterior.tmul a b) +
        Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l y)
          (Analysis.Exterior.tmul a b)) =
    Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x)
        (Analysis.Exterior.oneTensorOp (Analysis.Exterior.extMapOp r)
          (Analysis.Exterior.tmul a b)) +
      Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l (r y))
        (Analysis.Exterior.oneTensorOp (Analysis.Exterior.extMapOp r)
          (Analysis.Exterior.tmul a b))
  rw [Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.gradedOneTensorOp_tmul, map_add,
    Analysis.Exterior.oneTensorOp_tmul, Analysis.Exterior.oneTensorOp_tmul,
    Analysis.Exterior.oneTensorOp_tmul, Analysis.Exterior.opTensorOne_tmul,
    Analysis.Exterior.gradedOneTensorOp_tmul, h]

variable (k) in
/-- `𝗃 (1 ⊗ Λ(r)) 𝗃⁻¹` on `Λ_{k+l}`. -/
def cliffBottOplusOp (r : V l ≃ₗᵢ[ℝ] V l) :
    Analysis.Exterior.Λ (k + l) →L[ℂ] Analysis.Exterior.Λ (k + l) :=
  Analysis.Exterior.sumOp k l ∘L Analysis.Exterior.oneTensorOp (Analysis.Exterior.extMapOp r) ∘L
    Analysis.Exterior.sumOpInv k l

/-- `Λ(1 ⊕ r) = 𝗃 (1 ⊗ Λ(r)) 𝗃⁻¹` (vault `clifford_bott_family_properties_proof`, item 3). -/
theorem extMapOp_cliffBottOplus (r : V l ≃ₗᵢ[ℝ] V l) :
    Analysis.Exterior.extMapOp (cliffBottOplus k r) = cliffBottOplusOp k r := by
  refine (cliffBott_eq_extMapOp _ _ (fun v => ?_) ?_).symm
  · rw [← appendVec_cliffBottSplit v, cliffBottOplus_appendVec]
    have hP : ∀ (x : V k) (y : V l) (z : Analysis.Exterior.ΛTensor k l),
        Analysis.Exterior.eps (k + l) (Analysis.Exterior.appendVec x y)
            (Analysis.Exterior.sumMap k l z) =
          Analysis.Exterior.sumMap k l
            ((Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x) +
              Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l y) :
                Analysis.Exterior.ΛTensor k l →L[ℂ] Analysis.Exterior.ΛTensor k l) z) := by
      intro x y z
      have h := congrArg (fun T => T z) (Analysis.Exterior.sumOp_conj_eps x y)
      change (Analysis.Exterior.sumMap k l).symm (Analysis.Exterior.eps (k + l)
        (Analysis.Exterior.appendVec x y) (Analysis.Exterior.sumMap k l z)) = _ at h
      rw [← h, LinearIsometryEquiv.apply_symm_apply]
    ext1 w
    obtain ⟨z, rfl⟩ := (Analysis.Exterior.sumMap k l).surjective w
    change Analysis.Exterior.sumMap k l (Analysis.Exterior.oneTensorOp
        (Analysis.Exterior.extMapOp r) ((Analysis.Exterior.sumMap k l).symm
          (Analysis.Exterior.eps (k + l) (Analysis.Exterior.appendVec (cliffBottSplitL v)
            (cliffBottSplitR v)) (Analysis.Exterior.sumMap k l z)))) =
      Analysis.Exterior.eps (k + l) (Analysis.Exterior.appendVec (cliffBottSplitL v)
        (r (cliffBottSplitR v))) (Analysis.Exterior.sumMap k l (Analysis.Exterior.oneTensorOp
          (Analysis.Exterior.extMapOp r) ((Analysis.Exterior.sumMap k l).symm
            (Analysis.Exterior.sumMap k l z))))
    rw [hP, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, hP]
    exact congrArg (Analysis.Exterior.sumMap k l)
      (congrArg (fun T => T z) (cliffBott_oneTensorOp_comm r (cliffBottSplitL v)
        (cliffBottSplitR v)))
  · have h0 : Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul
        (Analysis.Exterior.basisVec ∅) (Analysis.Exterior.basisVec ∅)) =
        Analysis.Exterior.basisVec ∅ := by
      rw [Analysis.Exterior.tmul_basisVec, Analysis.Exterior.sumMap_single]
      congr 1
    have he : Analysis.Exterior.extMapOp r (Analysis.Exterior.basisVec ∅) =
        Analysis.Exterior.basisVec ∅ := by
      rw [Analysis.Exterior.extMapOp_apply, Analysis.Exterior.extMap_basisVec]
      rfl
    rw [← h0]
    change Analysis.Exterior.sumMap k l (Analysis.Exterior.oneTensorOp
        (Analysis.Exterior.extMapOp r) ((Analysis.Exterior.sumMap k l).symm
          (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul
            (Analysis.Exterior.basisVec ∅) (Analysis.Exterior.basisVec ∅))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, Analysis.Exterior.oneTensorOp_tmul, he]

/-- `Λ(1 ⊕ r)(𝗃(a ⊗ b)) = 𝗃(a ⊗ Λ(r) b)`. -/
theorem extMap_cliffBottOplus_sumMap (r : V l ≃ₗᵢ[ℝ] V l) (a : Analysis.Exterior.Λ k)
    (b : Analysis.Exterior.Λ l) :
    Analysis.Exterior.extMap (cliffBottOplus k r)
        (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) =
      Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a (Analysis.Exterior.extMap r b)) := by
  have h := congrArg (fun T => T (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)))
    (extMapOp_cliffBottOplus (k := k) r)
  refine h.trans ?_
  change Analysis.Exterior.sumMap k l (Analysis.Exterior.oneTensorOp (Analysis.Exterior.extMapOp r)
    ((Analysis.Exterior.sumMap k l).symm (Analysis.Exterior.sumMap k l
      (Analysis.Exterior.tmul a b)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, Analysis.Exterior.oneTensorOp_tmul]
  rfl

end Oplus

/-! ### Orthogonal naturality (vault `clifford_bott_family_properties`, item 3) -/

section Orthogonal

variable {k l : ℕ}

/-- `𝗃 (a ⊗ Λ(r) b) = Λ(1 ⊕ r) 𝗃(a ⊗ b)`. -/
lemma cliffBottSumUnitary_extUnitary (r : V l ≃ₗᵢ[ℝ] V l) (a : ExtH k) (b : ExtH l) :
    cliffBottSumUnitary k l (HilbTensor.tmul ℂ a (extUnitary r b)) =
      extUnitary (cliffBottOplus k r) (cliffBottSumUnitary k l (HilbTensor.tmul ℂ a b)) := by
  rw [cliffBottSumUnitary_tmul', cliffBottSumUnitary_tmul']
  exact congrArg (cliffBottExtEquiv (k + l))
    (extMap_cliffBottOplus_sumMap r ((cliffBottExtEquiv k).symm a)
      ((cliffBottExtEquiv l).symm b)).symm

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
  [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]

/-- `𝗃_F (1 ⊗ (Λ(r) ⊗ 1)) = (Λ(1 ⊕ r) ⊗ 1) 𝗃_F`. -/
lemma cliffBottSumTensor_extTensor (r : V l ≃ₗᵢ[ℝ] V l) (u : ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) :
    cliffBottSumTensor A F k l (HilbTensor.moduleUnitary A (ExtH k) (extTensor A F r) u) =
      extTensor A F (cliffBottOplus k r) (cliffBottSumTensor A F k l u) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom A F) (scalarHom A (ExtH l ⊗ᴴ[A] F))
    (f := fun u => cliffBottSumTensor A F k l
      (HilbTensor.moduleUnitary A (ExtH k) (extTensor A F r) u))
    (g := fun u => extTensor A F (cliffBottOplus k r) (cliffBottSumTensor A F k l u))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun a b x => by
      change cliffBottSumTensor A F k l (HilbTensor.moduleUnitary A (ExtH k) (extTensor A F r)
          (HilbTensor.tmul A a (HilbTensor.tmul A b x))) =
        extTensor A F (cliffBottOplus k r)
          (cliffBottSumTensor A F k l (HilbTensor.tmul A a (HilbTensor.tmul A b x)))
      rw [HilbTensor.moduleUnitary_tmul, extTensor_tmul, cliffBottSumTensor_tmul_tmul,
        cliffBottSumTensor_tmul_tmul, extTensor_tmul, cliffBottSumUnitary_extUnitary]) u

variable {H : GHilb ℂ}

/-- Vault `clifford_bott_family_properties`, item 3: `β^k(ρ_r Θ) = ρ_{1⊕r}(β^k Θ)` for
`r ∈ O(l)`. -/
theorem cliffBottFamily_cliffFamilyRho (r : V l ≃ₗᵢ[ℝ] V l) (Θ : CliffFamily H A l) :
    cliffBottFamily k (cliffFamilyRho r Θ) =
      cliffFamilyRho (cliffBottOplus k r) (cliffBottFamily k Θ) := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun z => ?_
  apply GradedSubalgebra.incl_injective (S := cliffCompacts H A (k + l))
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Analysis.Exterior.appendVec x y :=
    ⟨_, _, (appendVec_cliffBottSplit z).symm⟩
  have hfib : cliffBottFiber (cliffFamilyRho r Θ) y =
      (extTensor A (H ⊗ᴴ[A] A) r).conj.comp (cliffBottFiber Θ (r.symm y)) :=
    GradedHom.ext fun g => incl_cliffFamilyRho_apply r Θ g y
  have h2 := DFunLike.congr_fun (cliffBottSumHom_conj (extTensor A (H ⊗ᴴ[A] A) r) x
    (cliffBottFiber Θ (r.symm y))) f
  have h3 : cliffBottSumHom x (cliffBottFiber (cliffFamilyRho r Θ) y) f =
      (HilbTensor.moduleUnitary A (ExtH k) (extTensor A (H ⊗ᴴ[A] A) r)).conj
        (cliffBottSumHom x (cliffBottFiber Θ (r.symm y)) f) :=
    (congrArg (fun φ => cliffBottSumHom x φ f) hfib).trans h2.symm
  have h4 := evenUnitary_conj_conj_of_comm _ _ _ _ (cliffBottSumTensor_extTensor
    (k := k) (l := l) (F := H ⊗ᴴ[A] A) r) (cliffBottSumHom x (cliffBottFiber Θ (r.symm y)) f)
  have h5 : (cliffBottOplus k r).symm (Analysis.Exterior.appendVec x y) =
      Analysis.Exterior.appendVec x (r.symm y) := cliffBottOplus_symm_appendVec r x y
  have h6 := incl_cliffBottFamily_apply Θ f x (r.symm y)
  have h1 := incl_cliffFamilyRho_apply (cliffBottOplus k r) (cliffBottFamily k Θ) f
    (Analysis.Exterior.appendVec x y)
  have h7 : (cliffCompacts H A (k + l)).incl
      (cliffBottFamily k Θ f ((cliffBottOplus k r).symm (Analysis.Exterior.appendVec x y))) =
      (cliffBottSumTensor A _ k l).conj (cliffBottSumHom x (cliffBottFiber Θ (r.symm y)) f) :=
    (congrArg (fun w => (cliffCompacts H A (k + l)).incl (cliffBottFamily k Θ f w)) h5).trans h6
  refine ((incl_cliffBottFamily_apply (cliffFamilyRho r Θ) f x y).trans ?_).trans h1.symm
  exact ((congrArg (cliffBottSumTensor A _ k l).conj h3).trans h4).trans
    (congrArg (extTensor A (H ⊗ᴴ[A] A) (cliffBottOplus k r)).conj h7.symm)

end Orthogonal

/-! ### `β^k_{l,A} ∘ R_r = R_{1⊕r} ∘ β^k_{l,A}` (vault `clifford_bott_family_properties`, item 3) -/

section KOrthogonal

variable {k l : ℕ}
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Vault `clifford_bott_family_properties`, item 3 (on `K`), assuming the identity
`R_g[Θ]_m = [ρ_g Θ]_m` (vault `clifford_coefficient_homomorphisms_properties`, item 2) in degrees
`l` and `k + l`. -/
theorem cliffBottHom_comp_cliffKRho_of
    (hR : ∀ (m : ℕ) (g : V m ≃ₗᵢ[ℝ] V m) (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : CliffFamily H A m), cliffKRho A g (cliffFamilyClass Θ) =
        cliffFamilyClass (cliffFamilyRho g Θ))
    (r : V l ≃ₗᵢ[ℝ] V l) :
    (cliffBottHom k l A).comp (cliffKRho A r) =
      (cliffKRho A (cliffBottOplus k r)).comp (cliffBottHom k l A) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Θ, rfl⟩ := cliffFamilyClass_surjective A l x
  have e1 := hR l r (GHilb.of StdHilb) Θ
  have e2 := cliffBottHom_cliffFamilyClass (k := k) (cliffFamilyRho r Θ)
  have e3 := cliffBottHom_cliffFamilyClass (k := k) Θ
  have e4 := hR (k + l) (cliffBottOplus k r) (GHilb.of StdHilb) (cliffBottFamily k Θ)
  have e5 := congrArg cliffFamilyClass (cliffBottFamily_cliffFamilyRho (k := k) r Θ)
  exact (congrArg (cliffBottHom k l A) e1).trans
    (e2.trans (e5.trans (e4.symm.trans (congrArg (cliffKRho A (cliffBottOplus k r)) e3.symm))))

/-- Vault `clifford_bott_family_properties`, item 3 (on `K`): `β^k_{l,A} ∘ R_r = R_{1⊕r} ∘
β^k_{l,A}`.
The proof uses `R_g[Θ]_m = [ρ_g Θ]_m` (`cliffKRho_cliffFamilyClass`, vault
`clifford_coefficient_homomorphisms_properties`, item 2). -/
theorem cliffBottHom_comp_cliffKRho (r : V l ≃ₗᵢ[ℝ] V l) :
    (cliffBottHom k l A).comp (cliffKRho A r) =
      (cliffKRho A (cliffBottOplus k r)).comp (cliffBottHom k l A) :=
  cliffBottHom_comp_cliffKRho_of (fun _ g _ _ Θ => cliffKRho_cliffFamilyClass g Θ) r

end KOrthogonal

/-! ### `Λ(g) 𝗃 = 𝗃 (Λ(g) ⊗ 1)` for `l = 0` (vault
`clifford_coefficient_homomorphisms_properties_proof`, item 4) -/

section ZeroOrth

variable {k l : ℕ}

/-- For `l = 0`, `(x, y) = x` in `ℝ^{k+0} = ℝᵏ`. -/
lemma cliffBott_appendVec_zero (w : V k) (y : V 0) : Analysis.Exterior.appendVec w y = w := by
  ext i
  exact Analysis.Exterior.appendVec_castAdd w y i

lemma cliffBott_V_zero_eq (a b : V 0) : a = b := by
  ext i
  exact i.elim0

lemma cliffBottSplitL_zero (z : V (k + 0)) : cliffBottSplitL z = z := by
  ext i
  rfl

/-- `(Λ(g) ⊗ 1) (ε(x) ⊗ 1 + 1 ⊗̂ ε(y)) = (ε(g x) ⊗ 1 + 1 ⊗̂ ε(y)) (Λ(g) ⊗ 1)`. -/
lemma cliffBott_opTensorOne_comm (g : V k ≃ₗᵢ[ℝ] V k) (x : V k) (y : V l) :
    Analysis.Exterior.opTensorOne (Analysis.Exterior.extMapOp g) *
        (Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x) +
          Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l y)) =
      (Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k (g x)) +
          Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l y)) *
        Analysis.Exterior.opTensorOne (l := l) (Analysis.Exterior.extMapOp g) := by
  refine cliffBottTensor_ext fun a b => ?_
  have h : Analysis.Exterior.extMapOp g (Analysis.Exterior.eps k x a) =
      Analysis.Exterior.eps k (g x) (Analysis.Exterior.extMapOp g a) :=
    congrArg (fun S => S a) (Analysis.Exterior.extMapOp_mul_eps g x)
  have hγ : Analysis.Exterior.extMapOp g (Analysis.Exterior.grading k a) =
      Analysis.Exterior.grading k (Analysis.Exterior.extMapOp g a) :=
    congrArg (fun S => S a) (Analysis.Exterior.extMapOp_mul_grading g)
  change Analysis.Exterior.opTensorOne (Analysis.Exterior.extMapOp g)
      (Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x) (Analysis.Exterior.tmul a b) +
        Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l y)
          (Analysis.Exterior.tmul a b)) =
    Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k (g x))
        (Analysis.Exterior.opTensorOne (Analysis.Exterior.extMapOp g)
          (Analysis.Exterior.tmul a b)) +
      Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps l y)
        (Analysis.Exterior.opTensorOne (Analysis.Exterior.extMapOp g)
          (Analysis.Exterior.tmul a b))
  rw [Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.gradedOneTensorOp_tmul, map_add,
    Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.opTensorOne_tmul,
    Analysis.Exterior.opTensorOne_tmul, Analysis.Exterior.opTensorOne_tmul,
    Analysis.Exterior.gradedOneTensorOp_tmul, h, hγ]

/-- For `l = 0`: `Λ(g) = 𝗃 (Λ(g) ⊗ 1) 𝗃⁻¹` on `Λ_{k+0} = Λ_k`. -/
theorem extMapOp_eq_cliffBottLeftOp (g : V k ≃ₗᵢ[ℝ] V k) :
    Analysis.Exterior.extMapOp (n := k + 0) g =
      Analysis.Exterior.sumOp k 0 ∘L Analysis.Exterior.opTensorOne (Analysis.Exterior.extMapOp g)
        ∘L Analysis.Exterior.sumOpInv k 0 := by
  refine (cliffBott_eq_extMapOp (n := k + 0) g _ (fun v => ?_) ?_).symm
  · have hP : ∀ (x : V k) (y : V 0) (z : Analysis.Exterior.ΛTensor k 0),
        Analysis.Exterior.eps (k + 0) (Analysis.Exterior.appendVec x y)
            (Analysis.Exterior.sumMap k 0 z) =
          Analysis.Exterior.sumMap k 0
            ((Analysis.Exterior.opTensorOne (Analysis.Exterior.eps k x) +
              Analysis.Exterior.gradedOneTensorOp (Analysis.Exterior.eps 0 y) :
                Analysis.Exterior.ΛTensor k 0 →L[ℂ] Analysis.Exterior.ΛTensor k 0) z) := by
      intro x y z
      have h := congrArg (fun T => T z) (Analysis.Exterior.sumOp_conj_eps x y)
      change (Analysis.Exterior.sumMap k 0).symm (Analysis.Exterior.eps (k + 0)
        (Analysis.Exterior.appendVec x y) (Analysis.Exterior.sumMap k 0 z)) = _ at h
      rw [← h, LinearIsometryEquiv.apply_symm_apply]
    have hv : v = Analysis.Exterior.appendVec (k := k) v (0 : V 0) :=
      (cliffBott_appendVec_zero v 0).symm
    have hgv : g v = Analysis.Exterior.appendVec (k := k) (g v) (0 : V 0) :=
      (cliffBott_appendVec_zero (g v) 0).symm
    ext1 w
    obtain ⟨z, rfl⟩ := (Analysis.Exterior.sumMap k 0).surjective w
    change Analysis.Exterior.sumMap k 0 (Analysis.Exterior.opTensorOne
        (Analysis.Exterior.extMapOp g) ((Analysis.Exterior.sumMap k 0).symm
          (Analysis.Exterior.eps (k + 0) v (Analysis.Exterior.sumMap k 0 z)))) =
      Analysis.Exterior.eps (k + 0) (g v) (Analysis.Exterior.sumMap k 0
        (Analysis.Exterior.opTensorOne (Analysis.Exterior.extMapOp g)
          ((Analysis.Exterior.sumMap k 0).symm (Analysis.Exterior.sumMap k 0 z))))
    rw [hgv]
    conv_lhs => rw [hv]
    rw [hP, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, hP]
    exact congrArg (Analysis.Exterior.sumMap k 0)
      (congrArg (fun T => T z) (cliffBott_opTensorOne_comm g v (0 : V 0)))
  · have h0 : Analysis.Exterior.sumMap k 0 (Analysis.Exterior.tmul
        (Analysis.Exterior.basisVec ∅) (Analysis.Exterior.basisVec ∅)) =
        Analysis.Exterior.basisVec ∅ := by
      rw [Analysis.Exterior.tmul_basisVec, Analysis.Exterior.sumMap_single]
      congr 1
    have he : Analysis.Exterior.extMapOp g (Analysis.Exterior.basisVec ∅) =
        Analysis.Exterior.basisVec ∅ := by
      rw [Analysis.Exterior.extMapOp_apply, Analysis.Exterior.extMap_basisVec]
      rfl
    rw [← h0]
    change Analysis.Exterior.sumMap k 0 (Analysis.Exterior.opTensorOne
        (Analysis.Exterior.extMapOp g) ((Analysis.Exterior.sumMap k 0).symm
          (Analysis.Exterior.sumMap k 0 (Analysis.Exterior.tmul
            (Analysis.Exterior.basisVec ∅) (Analysis.Exterior.basisVec ∅))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, Analysis.Exterior.opTensorOne_tmul, he]

/-- `𝗃 (Λ(g) a ⊗ b) = Λ(g) 𝗃(a ⊗ b)` for `l = 0`. -/
lemma cliffBottSumUnitary_extUnitary_left (g : V k ≃ₗᵢ[ℝ] V k) (a : ExtH k) (b : ExtH 0) :
    cliffBottSumUnitary k 0 (HilbTensor.tmul ℂ (extUnitary g a) b) =
      extUnitary (m := k + 0) g (cliffBottSumUnitary k 0 (HilbTensor.tmul ℂ a b)) := by
  rw [cliffBottSumUnitary_tmul', cliffBottSumUnitary_tmul']
  have h := congrArg (fun T => T (Analysis.Exterior.sumMap k 0 (Analysis.Exterior.tmul
    ((cliffBottExtEquiv k).symm a) ((cliffBottExtEquiv 0).symm b))))
    (extMapOp_eq_cliffBottLeftOp g)
  change _ = Analysis.Exterior.sumMap k 0 (Analysis.Exterior.opTensorOne
    (Analysis.Exterior.extMapOp g) ((Analysis.Exterior.sumMap k 0).symm
      (Analysis.Exterior.sumMap k 0 (Analysis.Exterior.tmul ((cliffBottExtEquiv k).symm a)
        ((cliffBottExtEquiv 0).symm b))))) at h
  rw [LinearIsometryEquiv.symm_apply_apply, Analysis.Exterior.opTensorOne_tmul] at h
  exact congrArg (cliffBottExtEquiv (k + 0)) h.symm

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
  [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]

/-- `𝗃_F ((Λ(g) ⊗ 1) ⊗ 1) = (Λ(g) ⊗ 1) 𝗃_F` for `l = 0`. -/
lemma cliffBottSumTensor_extTensor_left (g : V k ≃ₗᵢ[ℝ] V k)
    (u : ExtH k ⊗ᴴ[A] (ExtH 0 ⊗ᴴ[A] F)) :
    cliffBottSumTensor A F k 0 (extTensor A (ExtH 0 ⊗ᴴ[A] F) g u) =
      extTensor (m := k + 0) A F g (cliffBottSumTensor A F k 0 u) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom A F) (scalarHom A (ExtH 0 ⊗ᴴ[A] F))
    (f := fun u => cliffBottSumTensor A F k 0 (extTensor A (ExtH 0 ⊗ᴴ[A] F) g u))
    (g := fun u => extTensor (m := k + 0) A F g (cliffBottSumTensor A F k 0 u))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun u v => by simp only [EvenUnitary.map_add])
    (fun a b x => by
      change cliffBottSumTensor A F k 0 (extTensor A (ExtH 0 ⊗ᴴ[A] F) g
          (HilbTensor.tmul A a (HilbTensor.tmul A b x))) =
        extTensor (m := k + 0) A F g
          (cliffBottSumTensor A F k 0 (HilbTensor.tmul A a (HilbTensor.tmul A b x)))
      rw [extTensor_tmul, cliffBottSumTensor_tmul_tmul, cliffBottSumTensor_tmul_tmul,
        extTensor_tmul, cliffBottSumUnitary_extUnitary_left]) u

/-- `Λ(g) 1 Λ(g)⁻¹ = 1`. -/
lemma cliffBott_extUnitary_conj_one (g : V k ≃ₗᵢ[ℝ] V k) :
    (extUnitary g).conj (1 : 𝓛[ℂ](ExtH k)) = 1 :=
  (EvenUnitary.conj_eq_iff _).2 fun _ => rfl

/-- `Λ(g) c(v) Λ(g)⁻¹ = c(g v)`. -/
lemma cliffBott_extUnitary_conj_dOp (g : V k ≃ₗᵢ[ℝ] V k) (v : V k) :
    (extUnitary g).conj ((cliffBottCliffSystem k).dOp v) =
      (cliffBottCliffSystem k).dOp (g v) := by
  rw [cliffBottCliffSystem_dOp, cliffBottCliffSystem_dOp]
  exact (EvenUnitary.conj_eq_iff _).mpr fun x =>
    congrArg (fun T : Analysis.Exterior.Λ k →L[ℂ] Analysis.Exterior.Λ k => T x)
      (Analysis.Exterior.extMapOp_mul_cPlus g v)

/-- `Λ(g) h(c(v)) Λ(g)⁻¹ = h(c(g v))`. -/
lemma cliffBott_extUnitary_conj_cliffHom (g : V k ≃ₗᵢ[ℝ] V k) (v : V k) (h : 𝒮) :
    (extUnitary g).conj ((cliffBottCliffSystem k).cliffHom v h) =
      (cliffBottCliffSystem k).cliffHom (g v) h := by
  rw [CliffordSystem.cliffHom_apply, CliffordSystem.cliffHom_apply, CliffordSystem.cliffFun,
    CliffordSystem.cliffFun, map_add, map_smul, map_smul, cliffBott_extUnitary_conj_one,
    cliffBott_extUnitary_conj_dOp, LinearIsometryEquiv.norm_map]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G]
  [CStarModule Aᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule A G]

/-- `(Λ(g) ⊗ 1) (b_v ⋆ t) (Λ(g) ⊗ 1)⁻¹ = b_{g v} ⋆ t`. -/
theorem cliffBottSumHom_extTensor (g : V k ≃ₗᵢ[ℝ] V k) (v : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) :
    (extTensor A G g).conj.comp (cliffBottSumHom v φ) = cliffBottSumHom (g v) φ :=
  (gradedSum_comp _ _ _ _).trans (gradedSum_congr _ _
    (GradedHom.ext fun h => (HilbTensor.unitaryTensor_conj_tensorOne A (extUnitary g) _).trans
      (congrArg (HilbTensor.tensorOne A (ExtH k) G) (cliffBott_extUnitary_conj_cliffHom g v h)))
    (GradedHom.ext fun _ => HilbTensor.unitaryTensor_conj_oneTensor A (extUnitary g) _))

end ZeroOrth

/-! ### Twisted maps and Bott assignments (vault
`clifford_coefficient_homomorphisms_properties_proof`, item 4) -/

section TwistedBott

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G]
  [CStarModule Bᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule B G]

/-- Finite sums of operators are evaluated termwise. -/
lemma cliffBott_adjointable_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] {ι : Type*} (s : Finset ι) (T : ι → 𝓛[B](E)) (x : E) :
    (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Adjointable.add_apply, ih]

/-- Operators commute with finite sums. -/
lemma cliffBott_adjointable_apply_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] {ι : Type*} (s : Finset ι) (T : 𝓛[B](E)) (x : ι → E) :
    T (∑ i ∈ s, x i) = ∑ i ∈ s, T (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact map_zero T.toLinearMap
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Adjointable.map_add, ih]

/-- `(θ_{ξ,η} ⊗ 1)(1 ⊗̂ θ_{p,q}) = θ_{ξ ⊗ p, η₀ ⊗ q} + θ_{ξ ⊗ γp, η₁ ⊗ γq}`. -/
lemma cliffBott_tensorOne_θ_mul_oneTensor_θ (ξ η : K) (p q : G) :
    HilbTensor.tensorOne B K G (θ ℂ ξ η) * HilbTensor.oneTensor B K G (θ B p q) =
      θ B (HilbTensor.tmul B ξ p) (HilbTensor.tmul B (HilbTensor.evenProj K η) q) +
        θ B (HilbTensor.tmul B ξ (gradingOp (A := B) p))
          (HilbTensor.tmul B (HilbTensor.oddProj K η) (gradingOp (A := B) q)) := by
  rw [HilbTensor.tensorOne_θ_mul_oneTensor, grading_θ, θ_comp, θ_comp, comp_θ, comp_θ]
  rfl

/-- The basis expansion `X = ∑_I θ_{X e_I, e_I}` of an operator of `Λ_k`. -/
lemma cliffBott_sum_θ_basis {k : ℕ} (X : 𝓛[ℂ](ExtH k)) :
    ∑ I : Finset (Fin k), θ ℂ (X (cliffBottExtEquiv k (Analysis.Exterior.basisVec I)))
      (cliffBottExtEquiv k (Analysis.Exterior.basisVec I)) = X := by
  refine Adjointable.ext fun x => ?_
  have hx : ∑ I : Finset (Fin k), (cliffBottExtEquiv k (Analysis.Exterior.basisVec I)) <•
      ⟪cliffBottExtEquiv k (Analysis.Exterior.basisVec I), x⟫_[ℂ] = x := by
    have key : ∀ y : Analysis.Exterior.Λ k, ∑ I : Finset (Fin k),
        inner ℂ (Analysis.Exterior.basisVec I) y • Analysis.Exterior.basisVec I = y := by
      intro y
      ext J
      simp only [Analysis.Exterior.basisVec, EuclideanSpace.inner_single_left, map_one,
        one_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
    simp only [ScalarHilb.smul_op_def, ScalarHilb.hinner_eq_inner]
    exact key ((cliffBottExtEquiv k).symm x)
  conv_rhs => rw [← hx]
  rw [cliffBott_adjointable_sum_apply, cliffBott_adjointable_apply_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [θ_apply, Adjointable.map_smul_op]

/-- `1 ⊗̂ θ_{p,q} = ∑_I (θ_{e_I ⊗ p, (e_I)₀ ⊗ q} + θ_{e_I ⊗ γp, (e_I)₁ ⊗ γq})` on `Λ_k ⊗ G`. -/
lemma cliffBott_oneTensor_θ {k : ℕ} (p q : G) :
    HilbTensor.oneTensor B (ExtH k) G (θ B p q) =
      ∑ I : Finset (Fin k),
        (θ B (HilbTensor.tmul B (cliffBottExtEquiv k (Analysis.Exterior.basisVec I)) p)
            (HilbTensor.tmul B (HilbTensor.evenProj (ExtH k)
              (cliffBottExtEquiv k (Analysis.Exterior.basisVec I))) q) +
          θ B (HilbTensor.tmul B (cliffBottExtEquiv k (Analysis.Exterior.basisVec I))
              (gradingOp (A := B) p))
            (HilbTensor.tmul B (HilbTensor.oddProj (ExtH k)
              (cliffBottExtEquiv k (Analysis.Exterior.basisVec I))) (gradingOp (A := B) q))) := by
  have h1 : HilbTensor.oneTensor B (ExtH k) G (θ B p q) =
      HilbTensor.tensorOne B (ExtH k) G 1 * HilbTensor.oneTensor B (ExtH k) G (θ B p q) := by
    rw [tensorOne_one_ext B G k, one_mul]
  rw [h1, ← cliffBott_sum_θ_basis (1 : 𝓛[ℂ](ExtH k)), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Adjointable.one_apply, cliffBott_tensorOne_θ_mul_oneTensor_θ]

end TwistedBott

section TwistedCompacts

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G]
  [CStarModule Aᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule A G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [SMul A'ᵐᵒᵖ G'] [CStarModule A'ᵐᵒᵖ G']
  [CompleteSpace G'] [GradedHilbertModule A' G']
variable {ψ : A →⋆ᵍ A'}
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E]
  [CStarModule Aᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A' E']

/-- `j_*` on finite sums of pairs of rank-one operators. -/
lemma cliffBott_compacts_sum_θ (τ : TwistedIsometry E E' ψ) {ι : Type*} (s : Finset ι)
    (x y x' y' : ι → E) (h : ∑ i ∈ s, (θ A (x i) (y i) + θ A (x' i) (y' i)) ∈ 𝒦[A](E)) :
    (τ.compacts ⟨∑ i ∈ s, (θ A (x i) (y i) + θ A (x' i) (y' i)), h⟩ : 𝓛[A'](E')) =
      ∑ i ∈ s, (θ A' (τ (x i)) (τ (y i)) + θ A' (τ (x' i)) (τ (y' i))) := by
  induction s using Finset.cons_induction with
  | empty =>
    have h0 : (⟨∑ i ∈ (∅ : Finset ι), (θ A (x i) (y i) + θ A (x' i) (y' i)), h⟩ : 𝒦[A](E)) = 0 :=
      Subtype.ext (show (∑ i ∈ (∅ : Finset ι), (θ A (x i) (y i) + θ A (x' i) (y' i))) = 0
        from Finset.sum_empty)
    rw [h0, map_zero, Finset.sum_empty]
    rfl
  | cons a s ha ih =>
    have hs : ∑ i ∈ s, (θ A (x i) (y i) + θ A (x' i) (y' i)) ∈ 𝒦[A](E) :=
      (ClosedStarIdeal.toNonUnitalStarSubalgebra 𝒦[A](E)).sum_mem fun i _ =>
        add_mem (θ_mem_compacts _ _) (θ_mem_compacts _ _)
    have hsplit : (⟨∑ i ∈ Finset.cons a s ha, (θ A (x i) (y i) + θ A (x' i) (y' i)), h⟩ :
        𝒦[A](E)) = ⟨θ A (x a) (y a), θ_mem_compacts _ _⟩ + ⟨θ A (x' a) (y' a), θ_mem_compacts _ _⟩
          + ⟨_, hs⟩ := Subtype.ext (show (∑ i ∈ Finset.cons a s ha,
            (θ A (x i) (y i) + θ A (x' i) (y' i))) = (θ A (x a) (y a) + θ A (x' a) (y' a)) +
              ∑ i ∈ s, (θ A (x i) (y i) + θ A (x' i) (y' i)) from Finset.sum_cons ha)
    rw [hsplit, map_add, map_add, Finset.sum_cons, ← ih hs]
    change (τ.compacts ⟨θ A (x a) (y a), θ_mem_compacts _ _⟩ : 𝓛[A'](E')) +
        (τ.compacts ⟨θ A (x' a) (y' a), θ_mem_compacts _ _⟩ : 𝓛[A'](E')) + _ = _
    rw [TwistedIsometry.compacts_θ, TwistedIsometry.compacts_θ]

lemma cliffBott_compacts_sum_θ' (τ : TwistedIsometry E E' ψ) {ι : Type*} (s : Finset ι)
    (x y x' y' : ι → E) (K : 𝒦[A](E))
    (hK : (K : 𝓛[A](E)) = ∑ i ∈ s, (θ A (x i) (y i) + θ A (x' i) (y' i))) :
    (τ.compacts K : 𝓛[A'](E')) =
      ∑ i ∈ s, (θ A' (τ (x i)) (τ (y i)) + θ A' (τ (x' i)) (τ (y' i))) := by
  obtain ⟨T, hT⟩ := K
  change T = _ at hK
  subst hK
  exact cliffBott_compacts_sum_θ τ s x y x' y' hT

variable {k : ℕ}

/-- `j_*(1 ⊗̂ M) = 1 ⊗̂ j_*(M)` for `j = 1 ⊗ τ` on `Λ_k ⊗ G` (vault
`clifford_coefficient_homomorphisms_properties_proof`, item 4). -/
theorem cliffBott_compacts_oneTensor (τ : TwistedIsometry G G' ψ) (M : 𝒦[A](G)) :
    ((τ.tensorLeft (ExtH k)).compacts ⟨HilbTensor.oneTensor A (ExtH k) G M,
        oneTensor_mem_compacts M.2⟩ : 𝓛[A'](ExtH k ⊗ᴴ[A'] G')) =
      HilbTensor.oneTensor A' (ExtH k) G' (τ.compacts M) := by
  let oneK : 𝒦[A](G) →⋆ᵍ 𝒦[A](ExtH k ⊗ᴴ[A] G) :=
    (𝒦[A](ExtH k ⊗ᴴ[A] G)).codRestrict
      ((HilbTensor.oneTensor A (ExtH k) G).comp (ClosedStarIdeal.incl _))
      fun M => oneTensor_mem_compacts M.2
  have key := compacts_hom_ext
    (f := (ClosedStarIdeal.incl _).comp ((τ.tensorLeft (ExtH k)).compacts.comp oneK))
    (g := (HilbTensor.oneTensor A' (ExtH k) G').comp ((ClosedStarIdeal.incl _).comp τ.compacts))
    fun p q => by
      change ((τ.tensorLeft (ExtH k)).compacts (oneK ⟨θ A p q, θ_mem_compacts p q⟩) :
          𝓛[A'](ExtH k ⊗ᴴ[A'] G')) =
        HilbTensor.oneTensor A' (ExtH k) G' (τ.compacts ⟨θ A p q, θ_mem_compacts p q⟩)
      rw [cliffBott_compacts_sum_θ' _ _ _ _ _ _ _ (cliffBott_oneTensor_θ (B := A) (G := G) p q),
        TwistedIsometry.compacts_θ, cliffBott_oneTensor_θ]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [TwistedIsometry.tensorLeft_tmul]
      rw [← τ.map_gradingOp', ← τ.map_gradingOp']
  exact DFunLike.congr_fun key M

/-- `j_*((X ⊗ 1)(1 ⊗̂ M)) = (X ⊗ 1)(1 ⊗̂ j_*(M))`. -/
theorem cliffBott_compacts_tensorOne_mul_oneTensor (τ : TwistedIsometry G G' ψ)
    (X : 𝓛[ℂ](ExtH k)) (M : 𝒦[A](G))
    (h : HilbTensor.tensorOne A (ExtH k) G X * HilbTensor.oneTensor A (ExtH k) G M ∈
      𝒦[A](ExtH k ⊗ᴴ[A] G)) :
    ((τ.tensorLeft (ExtH k)).compacts ⟨HilbTensor.tensorOne A (ExtH k) G X *
        HilbTensor.oneTensor A (ExtH k) G M, h⟩ : 𝓛[A'](ExtH k ⊗ᴴ[A'] G')) =
      HilbTensor.tensorOne A' (ExtH k) G' X *
        HilbTensor.oneTensor A' (ExtH k) G' (τ.compacts M) := by
  have h1 := tensorLeft_compacts_tensorOne_mul τ (K := ExtH k)
    ⟨HilbTensor.oneTensor A (ExtH k) G M, oneTensor_mem_compacts M.2⟩ X
  rw [cliffBott_compacts_oneTensor] at h1
  exact h1

lemma cliffBott_cliffHom_mem_compacts (x : V k) (a : 𝒮) :
    (cliffBottCliffSystem k).cliffHom x a ∈ 𝒦[ℂ](ExtH k) := by
  have := ClosedStarIdeal.mul_mem_left ((cliffBottCliffSystem k).cliffHom x a)
    (one_mem_compacts_ext k)
  rwa [mul_one] at this

/-- The values of `b_x ⋆ (1 ⊗̂ φ)` are compact if those of `φ` are. -/
lemma cliffBottSumHom_mem_compacts (x : V k) (φ : 𝒮 →⋆ᵍ 𝓛[A](G))
    (hφ : ∀ g, φ g ∈ 𝒦[A](G)) (f : 𝒮) : cliffBottSumHom x φ f ∈ 𝒦[A](ExtH k ⊗ᴴ[A] G) :=
  gradedSum_mem _ _ _ (𝒦[A](ExtH k ⊗ᴴ[A] G)).toNonUnitalStarSubalgebra
    (ClosedStarIdeal.isClosed _) (fun a b =>
      HilbTensor.tensorOne_mul_oneTensor_mem_compacts (B := A)
        (cliffBott_cliffHom_mem_compacts x a) (hφ b)) f

/-- `j_*(b_x ⋆ (1 ⊗̂ φ)) = b_x ⋆ (1 ⊗̂ j_* φ)` for `j = 1 ⊗ τ` (vault
`clifford_coefficient_homomorphisms_properties_proof`, item 4). -/
theorem cliffBott_compacts_sumHom (τ : TwistedIsometry G G' ψ) (x : V k)
    (φ : 𝒮 →⋆ᵍ 𝓛[A](G)) (hφ : ∀ g, φ g ∈ 𝒦[A](G)) (φ' : 𝒮 →⋆ᵍ 𝓛[A'](G'))
    (hφ' : ∀ g, φ' g = (τ.compacts ⟨φ g, hφ g⟩ : 𝓛[A'](G'))) (f : 𝒮) :
    ((τ.tensorLeft (ExtH k)).compacts ⟨cliffBottSumHom x φ f,
        cliffBottSumHom_mem_compacts x φ hφ f⟩ : 𝓛[A'](ExtH k ⊗ᴴ[A'] G')) =
      cliffBottSumHom x φ' f := by
  let S : 𝒮 →⋆ᵍ 𝒦[A](ExtH k ⊗ᴴ[A] G) := (𝒦[A](ExtH k ⊗ᴴ[A] G)).codRestrict
    (cliffBottSumHom x φ) (cliffBottSumHom_mem_compacts x φ hφ)
  have hm : ∀ a b, HilbTensor.tensorOne A (ExtH k) G ((cliffBottCliffSystem k).cliffHom x a) *
      HilbTensor.oneTensor A (ExtH k) G (φ b) ∈ 𝒦[A](ExtH k ⊗ᴴ[A] G) := fun a b =>
    HilbTensor.tensorOne_mul_oneTensor_mem_compacts (B := A)
      (cliffBott_cliffHom_mem_compacts x a) (hφ b)
  have hu : ((τ.tensorLeft (ExtH k)).compacts (S u) : 𝓛[A'](ExtH k ⊗ᴴ[A'] G')) =
      cliffBottSumHom x φ' u := by
    have e : S u = ⟨_, hm u u⟩ := Subtype.ext (cliffBottSumHom_u x φ)
    rw [e, cliffBott_compacts_tensorOne_mul_oneTensor τ _ ⟨φ u, hφ u⟩, cliffBottSumHom_u,
      cliffBottLeft_apply, cliffBottRight_apply, hφ']
  have hv : ((τ.tensorLeft (ExtH k)).compacts (S v) : 𝓛[A'](ExtH k ⊗ᴴ[A'] G')) =
      cliffBottSumHom x φ' v := by
    have e : S v = ⟨_, hm v u⟩ + ⟨_, hm u v⟩ := Subtype.ext (cliffBottSumHom_v x φ)
    rw [e, map_add, AddMemClass.coe_add,
      cliffBott_compacts_tensorOne_mul_oneTensor τ _ ⟨φ u, hφ u⟩,
      cliffBott_compacts_tensorOne_mul_oneTensor τ _ ⟨φ v, hφ v⟩, cliffBottSumHom_v,
      cliffBottLeft_apply, cliffBottLeft_apply, cliffBottRight_apply, cliffBottRight_apply,
      hφ', hφ']
  have key := gradedHom_ext_of_u_v
    (F := (ClosedStarIdeal.incl _).comp ((τ.tensorLeft (ExtH k)).compacts.comp S))
    (G := cliffBottSumHom x φ') hu hv
  exact DFunLike.congr_fun key f

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
  [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A'ᵐᵒᵖ F'] [CStarModule A'ᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule A' F']
variable {l : ℕ}

/-- `(1 ⊗ τ) 𝗃_F = 𝗃_{F'} (1 ⊗ (1 ⊗ τ))`. -/
lemma cliffBottSumTensor_tensorLeft (τ : TwistedIsometry F F' ψ)
    (e : ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] F)) :
    τ.tensorLeft (ExtH (k + l)) (cliffBottSumTensor A F k l e) =
      cliffBottSumTensor A' F' k l ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) e) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom A F) (scalarHom A (ExtH l ⊗ᴴ[A] F))
    (f := fun e => τ.tensorLeft (ExtH (k + l)) (cliffBottSumTensor A F k l e))
    (g := fun e => cliffBottSumTensor A' F' k l ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) e))
    ((τ.tensorLeft (ExtH (k + l))).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k)).continuous)
    (fun u v => by
      rw [EvenUnitary.map_add, map_add])
    (fun u v => by
      rw [map_add, EvenUnitary.map_add])
    (fun a b x => by
      change τ.tensorLeft (ExtH (k + l)) (cliffBottSumTensor A F k l
          (HilbTensor.tmul A a (HilbTensor.tmul A b x))) =
        cliffBottSumTensor A' F' k l ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k)
          (HilbTensor.tmul A a (HilbTensor.tmul A b x)))
      rw [cliffBottSumTensor_tmul_tmul, TwistedIsometry.tensorLeft_tmul,
        TwistedIsometry.tensorLeft_tmul, TwistedIsometry.tensorLeft_tmul,
        cliffBottSumTensor_tmul_tmul]) e

/-- `Ψ_{k+l} ∘ (𝗃_F)_* = (𝗃_{F'})_* ∘ (1 ⊗ (1 ⊗ τ))_*` on compact operators. -/
theorem cliffBott_compacts_comp_sumTensor (τ : TwistedIsometry F F' ψ) :
    (τ.tensorLeft (ExtH (k + l))).compacts.comp
        (cliffBottSumTensor A F k l).toIsometry.embCompacts =
      (cliffBottSumTensor A' F' k l).toIsometry.embCompacts.comp
        ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k)).compacts :=
  compacts_hom_ext fun x y => by
    have h1 : (cliffBottSumTensor A F k l).toIsometry.embCompacts ⟨θ A x y, θ_mem_compacts x y⟩ =
        ⟨θ A (cliffBottSumTensor A F k l x) (cliffBottSumTensor A F k l y),
          θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ _ x y)
    have h2 : (cliffBottSumTensor A' F' k l).toIsometry.embCompacts
        ⟨θ A' ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) x)
          ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) y), θ_mem_compacts _ _⟩ =
        ⟨θ A' (cliffBottSumTensor A' F' k l ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) x))
          (cliffBottSumTensor A' F' k l ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) y)),
          θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ _ _ _)
    have h3 : (⟨θ A' (τ.tensorLeft (ExtH (k + l)) (cliffBottSumTensor A F k l x))
        (τ.tensorLeft (ExtH (k + l)) (cliffBottSumTensor A F k l y)), θ_mem_compacts _ _⟩ :
          𝒦[A'](ExtH (k + l) ⊗ᴴ[A'] F')) =
        ⟨θ A' (cliffBottSumTensor A' F' k l ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) x))
          (cliffBottSumTensor A' F' k l ((τ.tensorLeft (ExtH l)).tensorLeft (ExtH k) y)),
          θ_mem_compacts _ _⟩ :=
      Subtype.ext (congrArg₂ (θ A') (cliffBottSumTensor_tensorLeft τ x)
        (cliffBottSumTensor_tensorLeft τ y))
    exact (congrArg (τ.tensorLeft (ExtH (k + l))).compacts h1).trans
      ((TwistedIsometry.compacts_θ' _ _ _).trans (h3.trans (h2.symm.trans
        (congrArg (cliffBottSumTensor A' F' k l).toIsometry.embCompacts
          (TwistedIsometry.compacts_θ' _ _ _).symm))))

end TwistedCompacts


/-! ### Bott families of `0`-families and coefficient changes (vault
`clifford_coefficient_homomorphisms_properties`, item 4) -/

section CoefficientBott

variable {k : ℕ} {H : GHilb ℂ}
variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 4 (first part): for a `0`-family
`Θ` and `g ∈ O(k)`, `ρ_g(β^k Θ) = β^k Θ` (`β^k Θ` is a `(k+0)`-family, `k + 0 = k`). -/
theorem cliffFamilyRho_cliffBottFamily (g : V k ≃ₗᵢ[ℝ] V k) (Θ : CliffFamily H A 0) :
    cliffFamilyRho g (cliffBottFamily k Θ) = cliffBottFamily k Θ := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun z => ?_
  apply GradedSubalgebra.incl_injective (S := cliffCompacts H A (k + 0))
  have h1 := incl_cliffFamilyRho_apply g (cliffBottFamily k Θ) f z
  have h3 := evenUnitary_conj_conj_of_comm (extTensor A (ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)) g)
    (cliffBottSumTensor A (H ⊗ᴴ[A] A) k 0) (cliffBottSumTensor A (H ⊗ᴴ[A] A) k 0)
    (extTensor (m := k + 0) A (H ⊗ᴴ[A] A) g) (cliffBottSumTensor_extTensor_left g)
    (cliffBottSumHom (cliffBottSplitL (k := k) (l := 0) (g.symm z)) (cliffBottFiber Θ
        (cliffBottSplitR (k := k) (l := 0) (g.symm z))) f)
  have h4 := DFunLike.congr_fun (cliffBottSumHom_extTensor (A := A) g (cliffBottSplitL (k := k) (l
      := 0) (g.symm z))
    (cliffBottFiber Θ (cliffBottSplitR (k := k) (l := 0) (g.symm z)))) f
  have h5 : g (cliffBottSplitL (k := k) (l := 0) (g.symm z)) = cliffBottSplitL (k := k) (l := 0) z
      := by
    rw [cliffBottSplitL_zero, cliffBottSplitL_zero]
    exact g.apply_symm_apply z
  have h6 : cliffBottSplitR (k := k) (l := 0) (g.symm z) = cliffBottSplitR (k := k) (l := 0) z :=
      cliffBott_V_zero_eq _ _
  have h7 : cliffBottSumHom (g (cliffBottSplitL (k := k) (l := 0) (g.symm z)))
      (cliffBottFiber Θ (cliffBottSplitR (k := k) (l := 0) (g.symm z))) f =
      cliffBottSumHom (cliffBottSplitL (k := k) (l := 0) z) (cliffBottFiber Θ (cliffBottSplitR (k
          := k) (l := 0) z)) f := by
    rw [h5, h6]
  exact h1.trans (h3.symm.trans (congrArg (cliffBottSumTensor A (H ⊗ᴴ[A] A) k 0).conj
    (h4.trans h7)))

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 4 (second part): for a `0`-family
`Θ` and a graded ⋆-homomorphism `ψ : A → A'`, `ψ_♯(β^k Θ) = β^k(ψ_♯ Θ)`. -/
theorem cliffFamilyHom_cliffBottFamily (ψ : A →⋆ᵍ A') (Θ : CliffFamily H A 0) :
    cliffFamilyHom ψ (cliffBottFamily k Θ) = cliffBottFamily k (cliffFamilyHom ψ Θ) := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun z => ?_
  apply GradedSubalgebra.incl_injective (S := cliffCompacts H A' (k + 0))
  have hφ : ∀ g, cliffBottFiber Θ (cliffBottSplitR (k := k) (l := 0) z) g ∈
      𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)) := fun g => (Θ g (cliffBottSplitR (k := k) (l := 0) z)).2.2
  have hφ' : ∀ g, cliffBottFiber (cliffFamilyHom ψ Θ) (cliffBottSplitR (k := k) (l := 0) z) g =
      (((coeffTwisted ψ H).tensorLeft (ExtH 0)).compacts
        ⟨cliffBottFiber Θ (cliffBottSplitR (k := k) (l := 0) z) g, hφ g⟩ :
          𝓛[A'](ExtH 0 ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))) := fun g =>
    incl_cliffCompactsHom ψ (Θ g (cliffBottSplitR (k := k) (l := 0) z))
  have h2 := cliffBott_compacts_sumHom (k := k) ((coeffTwisted ψ H).tensorLeft (ExtH 0))
    (cliffBottSplitL (k := k) (l := 0) z) _ hφ _ hφ' f
  have h1 := DFunLike.congr_fun (cliffBott_compacts_comp_sumTensor (k := k) (l := 0)
    (coeffTwisted ψ H)) ⟨cliffBottSumHom (cliffBottSplitL (k := k) (l := 0) z)
      (cliffBottFiber Θ (cliffBottSplitR (k := k) (l := 0) z)) f,
      cliffBottSumHom_mem_compacts _ _ hφ f⟩
  have hK : GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) (k + 0))
      𝒦[A](ExtH (k + 0) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffBottFamily k Θ f z) =
      (cliffBottSumTensor A (H ⊗ᴴ[A] A) k 0).toIsometry.embCompacts
        ⟨cliffBottSumHom (cliffBottSplitL (k := k) (l := 0) z)
          (cliffBottFiber Θ (cliffBottSplitR (k := k) (l := 0) z)) f,
          cliffBottSumHom_mem_compacts _ _ hφ f⟩ :=
    Subtype.ext (EvenUnitary.embCompacts_toIsometry (cliffBottSumTensor A (H ⊗ᴴ[A] A) k 0)
      ⟨cliffBottSumHom (cliffBottSplitL (k := k) (l := 0) z)
        (cliffBottFiber Θ (cliffBottSplitR (k := k) (l := 0) z)) f,
        cliffBottSumHom_mem_compacts _ _ hφ f⟩).symm
  refine (incl_cliffCompactsHom ψ (cliffBottFamily k Θ f z)).trans ?_
  refine (congrArg (fun K => (cliffCompactsPsi ψ H (k + 0) K :
    𝓛[A'](ExtH (k + 0) ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')))) hK).trans ?_
  refine (congrArg Subtype.val h1).trans ?_
  exact (EvenUnitary.embCompacts_toIsometry _ _).trans
    (congrArg (cliffBottSumTensor A' (H ⊗ᴴ[A'] A') k 0).conj h2)

end CoefficientBott

end IndexTheory.Bott
