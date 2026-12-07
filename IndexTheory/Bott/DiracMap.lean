/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.DiracConstruction
public import IndexTheory.Bott.BottDiracLeftInverse

@[expose] public section

/-!
# The Dirac map `α^k_{l,A} : K_{k+l}(A) → K_l(A)`

Vault: `definitions/clifford_dirac_map.md`, `statements/clifford_dirac_map_well_defined.md`, with
the proof `proofs/clifford_dirac_map_well_defined_proof.md` ("The remaining Clifford degrees").
Plain (complex) version only.

## Main definitions and statements

* `familyAlphaClass_conj` (unitaries) and `familyAlphaClass_sum` (sums): the descent hypotheses
  `h1`, `h3` of `cliffFamilyClass_descent` for `J = familyAlphaClass` (the hypotheses `h2`, `h0`
  are `familyAlphaClass_eq_of_homotopy`, `familyAlphaClass_zero` of `Bott/DiracConstruction.lean`).
* `existsUnique_diracMap`: vault `clifford_dirac_map_well_defined`.
* `diracMap k l A : K(𝒞_{k+l} ⊗̂ A) →+ K(𝒞_l ⊗̂ A)` (vault `clifford_dirac_map`, `α^k_{l,A}`),
  `diracMap_cliffFamilyClass` (`α[Ψ]_{k+l} = J(Ψ)`), `diracMap_unique`, and the vault's formula
  `diracMap_cliffFamilyClass_alphaHat` (`α[Ψ]_{k+l} = [α̂(χ_t)]_l` for every lift and every `t`).

## Proof ingredients

* Unitaries (`familyAlphaClass_conj`): for `w : H ≅ H'` the unitary `W = (1 ⊗ w) ⊗ 1` on
  `F = E ⊗ C_Y` conjugates `δ`, `G` and `Ψ^♮` into the data of `Ad(1 ⊗ (w ⊗ 1)) Ψ`
  (`dm_diracSystem_map`, `dm_coeffForm_conj`), hence `Ad(1 ⊗ W)` maps `K^G → K'^G` (`dmKappa`) and
  intertwines the asymptotic graded sums (`dm_map_dmKappa_diracSumKG`); `α̂` turns it into
  `Ad(1 ⊗ (w' ⊗ 1))`, `w' = 1 ⊗ (1 ⊗ w)` (`dm_alphaHatHom_dmKappa`, via the naturality of `𝖺`, `Π`
  and `𝗏 = 𝖺 (dcShuffle ⊗ 1)`: `dm_dcShuffle_natural`, `dm_dcV_natural`). The class is then
  compared through a lift at one time (`dm_alphaClass_eq_of_hom`) and `cliffFamilyClass_conj`.
* Sums (`familyAlphaClass_sum`): every structural map is natural for even *isometries*
  `j : H → H''` (`dm_dcShuffle_iso`, `dm_dcV_iso`, `dm_dcAssocL_iso`, `dm_dcAssoc_symm_iso`,
  `dm_alphaHatK_iso`; `1 ⊗ j` is `liOneTensorIso`, and the naturality of `Π` and of the Clifford
  bridge are `li_piFam_isometryTensor`, `li_cliffBridge_iso` of `Bott/BottDiracLeftInverse.lean`).
  With `ι₁, ι₂` the inclusions into `H ⊕ H'` and the distributivity unitary `P_F`
  (`dmPF`): `(Ψ ⊕ Ψ')^♮ = P_F⁻¹ (Ψ^♮ ⊕ Ψ'^♮) P_F` (`dm_PF_conj_coeffForm`), so by
  `dirac_class_properties`, item 4 (`map_sumU_conj_comp_diracSum`),
  `σ^{(Ψ ⊕ Ψ')^♮} = 𝔄(φ₁) σ^{Ψ^♮} + 𝔄(φ₂) σ^{Ψ'^♮}` with `φ_i = Ad(1 ⊗ ((1 ⊗ ι_i) ⊗ 1))`
  (`dm_diracSumKG_sum`), and `Θ⁻¹ α̂ φ_i = Ad((1 ⊗ (1 ⊗ ι_i)) ⊗ 1) Θ⁻¹ α̂`
  (`dm_alphaBridge_phi1/2`); additivity of Cayley classes (`dm_cayleyClass_sum`) concludes.

## Deviations

* `K_l(A)` is `K(𝒞_l ⊗̂ A) = K (cliffCoeffAlg A l)` for every `l ≥ 0` (convention of
  `Bott/CliffordFamilies.lean`), so the vault's separate treatment of `l = 0` (via the Dirac
  morphism) is replaced by the uniform descent argument; `k = 0` is allowed.
* The vault's "`t` large" is "every `t : Ray`" (`cliffFamilyClass_alphaHat`).
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra HilbTensor
open Analysis.Exterior (V stdVec appendVec)

section Generic

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {K K' K₁ K₂ K₃ K₄ : Type*}
  [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]
  [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K'] [CStarModule ℂᵐᵒᵖ K']
  [CompleteSpace K'] [GradedHilbertModule ℂ K']
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]
  [NormedAddCommGroup K₃] [NormedSpace ℂ K₃] [SMul ℂᵐᵒᵖ K₃] [CStarModule ℂᵐᵒᵖ K₃]
  [CompleteSpace K₃] [GradedHilbertModule ℂ K₃]
  [NormedAddCommGroup K₄] [NormedSpace ℂ K₄] [SMul ℂᵐᵒᵖ K₄] [CStarModule ℂᵐᵒᵖ K₄]
  [CompleteSpace K₄] [GradedHilbertModule ℂ K₄]
variable {F F' F₁ F₂ F₃ F₄ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Bᵐᵒᵖ F'] [CStarModule Bᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule B F']
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
  [CompleteSpace F₁] [GradedHilbertModule B F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
  [CompleteSpace F₂] [GradedHilbertModule B F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [SMul Bᵐᵒᵖ F₃] [CStarModule Bᵐᵒᵖ F₃]
  [CompleteSpace F₃] [GradedHilbertModule B F₃]
  [NormedAddCommGroup F₄] [NormedSpace ℂ F₄] [SMul Bᵐᵒᵖ F₄] [CStarModule Bᵐᵒᵖ F₄]
  [CompleteSpace F₄] [GradedHilbertModule B F₄]

/-- A commuting square of Hilbert-space unitaries stays commuting after `⊗ 1`. -/
lemma dm_unitaryTensor_comm (U : EvenUnitary ℂ K₁ K₂) (V : EvenUnitary ℂ K₂ K₄)
    (V' : EvenUnitary ℂ K₁ K₃) (U' : EvenUnitary ℂ K₃ K₄) (h : ∀ e, V (U e) = U' (V' e))
    (z : K₁ ⊗ᴴ[B] F) :
    InteriorTensor.unitaryTensor (scalarHom B F) V
        (InteriorTensor.unitaryTensor (scalarHom B F) U z) =
      InteriorTensor.unitaryTensor (scalarHom B F) U'
        (InteriorTensor.unitaryTensor (scalarHom B F) V' z) :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.unitaryTensor (scalarHom B F) V
        (InteriorTensor.unitaryTensor (scalarHom B F) U z))
    (g := fun z => InteriorTensor.unitaryTensor (scalarHom B F) U'
        (InteriorTensor.unitaryTensor (scalarHom B F) V' z))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ x => by simp only [InteriorTensor.unitaryTensor_tmul, h]) z

/-- A commuting square of module unitaries stays commuting after `1 ⊗`. -/
lemma dm_moduleUnitary_comm (U : EvenUnitary B F₁ F₂) (V : EvenUnitary B F₂ F₄)
    (V' : EvenUnitary B F₁ F₃) (U' : EvenUnitary B F₃ F₄) (h : ∀ e, V (U e) = U' (V' e))
    (z : K ⊗ᴴ[B] F₁) :
    moduleUnitary B K V (moduleUnitary B K U z) = moduleUnitary B K U' (moduleUnitary B K V' z) :=
  InteriorTensor.eq_of_tmul (scalarHom B F₁)
    (f := fun z => moduleUnitary B K V (moduleUnitary B K U z))
    (g := fun z => moduleUnitary B K U' (moduleUnitary B K V' z))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ x => by simp only [moduleUnitary_tmul, h]) z

/-- `(U ⊗ 1)(1 ⊗ W) = (1 ⊗ W)(U ⊗ 1)`. -/
lemma dm_unitaryTensor_moduleUnitary (U : EvenUnitary ℂ K K') (W : EvenUnitary B F F')
    (z : K ⊗ᴴ[B] F) :
    InteriorTensor.unitaryTensor (scalarHom B F') U (moduleUnitary B K W z) =
      moduleUnitary B K' W (InteriorTensor.unitaryTensor (scalarHom B F) U z) :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.unitaryTensor (scalarHom B F') U (moduleUnitary B K W z))
    (g := fun z => moduleUnitary B K' W (InteriorTensor.unitaryTensor (scalarHom B F) U z))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ x => by
      change InteriorTensor.unitaryTensor (scalarHom B F') U (moduleUnitary B K W (tmul B ξ x)) =
        moduleUnitary B K' W (InteriorTensor.unitaryTensor (scalarHom B F) U (tmul B ξ x))
      rw [moduleUnitary_tmul, InteriorTensor.unitaryTensor_tmul,
        InteriorTensor.unitaryTensor_tmul, moduleUnitary_tmul]) z

/-- `𝖺` is natural in the module slot: `𝖺 (1 ⊗ W) = (1 ⊗ (1 ⊗ W)) 𝖺`. -/
lemma dm_assoc_moduleUnitary (W : EvenUnitary B F F') (z : (K₁ ⊗ᴴ[ℂ] K₂) ⊗ᴴ[B] F) :
    assoc B K₁ K₂ F' (moduleUnitary B (K₁ ⊗ᴴ[ℂ] K₂) W z) =
      moduleUnitary B K₁ (moduleUnitary B K₂ W) (assoc B K₁ K₂ F z) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom ℂ K₂) (scalarHom B F)
    (f := fun z => assoc B K₁ K₂ F' (moduleUnitary B (K₁ ⊗ᴴ[ℂ] K₂) W z))
    (g := fun z => moduleUnitary B K₁ (moduleUnitary B K₂ W) (assoc B K₁ K₂ F z))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ η x => by
      change assoc B K₁ K₂ F' (moduleUnitary B (K₁ ⊗ᴴ[ℂ] K₂) W (tmul B (tmul ℂ ξ η) x)) =
        moduleUnitary B K₁ (moduleUnitary B K₂ W) (assoc B K₁ K₂ F (tmul B (tmul ℂ ξ η) x))
      rw [moduleUnitary_tmul, assoc_tmul_tmul, assoc_tmul_tmul, moduleUnitary_tmul,
        moduleUnitary_tmul]) z

/-- `𝖺` is natural in the middle slot: `𝖺 ((1 ⊗ w) ⊗ 1) = (1 ⊗ (w ⊗ 1)) 𝖺`. -/
lemma dm_assoc_unitaryTensor (w : EvenUnitary ℂ K₂ K₃) (z : (K₁ ⊗ᴴ[ℂ] K₂) ⊗ᴴ[B] F) :
    assoc B K₁ K₃ F (InteriorTensor.unitaryTensor (scalarHom B F) (moduleUnitary ℂ K₁ w) z) =
      moduleUnitary B K₁ (InteriorTensor.unitaryTensor (scalarHom B F) w) (assoc B K₁ K₂ F z) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom ℂ K₂) (scalarHom B F)
    (f := fun z => assoc B K₁ K₃ F
      (InteriorTensor.unitaryTensor (scalarHom B F) (moduleUnitary ℂ K₁ w) z))
    (g := fun z => moduleUnitary B K₁ (InteriorTensor.unitaryTensor (scalarHom B F) w)
      (assoc B K₁ K₂ F z))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ η x => by
      change assoc B K₁ K₃ F (InteriorTensor.unitaryTensor (scalarHom B F) (moduleUnitary ℂ K₁ w)
          (tmul B (tmul ℂ ξ η) x)) =
        moduleUnitary B K₁ (InteriorTensor.unitaryTensor (scalarHom B F) w)
          (assoc B K₁ K₂ F (tmul B (tmul ℂ ξ η) x))
      rw [InteriorTensor.unitaryTensor_tmul, moduleUnitary_tmul, assoc_tmul_tmul,
        assoc_tmul_tmul, moduleUnitary_tmul]
      exact congrArg (tmul B ξ) (InteriorTensor.unitaryTensor_tmul _ w η x).symm) z

/-- The flip is natural in the module slot: `𝗌 (1 ⊗ (1 ⊗ W)) = (1 ⊗ (1 ⊗ W)) 𝗌`. -/
lemma dm_flip_moduleUnitary (W : EvenUnitary B F F') (z : K₁ ⊗ᴴ[B] (K₂ ⊗ᴴ[B] F)) :
    flipUnitary B K₁ K₂ F' (moduleUnitary B K₁ (moduleUnitary B K₂ W) z) =
      moduleUnitary B K₂ (moduleUnitary B K₁ W) (flipUnitary B K₁ K₂ F z) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom B F) (scalarHom B (K₂ ⊗ᴴ[B] F))
    (f := fun z => flipUnitary B K₁ K₂ F' (moduleUnitary B K₁ (moduleUnitary B K₂ W) z))
    (g := fun z => moduleUnitary B K₂ (moduleUnitary B K₁ W) (flipUnitary B K₁ K₂ F z))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ η x => by
      change flipUnitary B K₁ K₂ F' (moduleUnitary B K₁ (moduleUnitary B K₂ W)
          (tmul B ξ (tmul B η x))) =
        moduleUnitary B K₂ (moduleUnitary B K₁ W) (flipUnitary B K₁ K₂ F (tmul B ξ (tmul B η x)))
      rw [moduleUnitary_tmul, moduleUnitary_tmul, flip_tmul, flip_tmul, EvenUnitary.map_add,
        moduleUnitary_tmul, moduleUnitary_tmul, moduleUnitary_tmul, moduleUnitary_tmul]) z

/-- `(1 ⊗ W)(X ⊗ 1)(1 ⊗ W)⁻¹ = X ⊗ 1`. -/
lemma dm_moduleUnitary_conj_tensorOne (W : EvenUnitary B F F') (X : 𝓛[ℂ](K)) :
    (moduleUnitary B K W).conj (tensorOne B K F X) = tensorOne B K F' X :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    change moduleUnitary B K W (tensorOne B K F X (tmul B ξ x)) =
      tensorOne B K F' X (moduleUnitary B K W (tmul B ξ x))
    rw [tensorOne_tmul, moduleUnitary_tmul, moduleUnitary_tmul, tensorOne_tmul]

end Generic
section Shuffle

variable {k l : ℕ} {H H' : GHilb ℂ}

variable (k l) in
/-- `1 ⊗ w : Λ_{k+l} ⊗ H → Λ_{k+l} ⊗ H'`. -/
abbrev dmWE (w : EvenUnitary ℂ H H') : EvenUnitary ℂ (dcE k l H) (dcE k l H') :=
  moduleUnitary ℂ (ExtH (k + l)) w

variable (k) in
/-- `w' = 1 ⊗ (1 ⊗ w) : H' → H''` (vault `clifford_dirac_map_well_defined_proof`). -/
abbrev dmWH (w : EvenUnitary ℂ H H') : EvenUnitary ℂ (dcH' k H) (dcH' k H') :=
  moduleUnitary ℂ (L2H k) (moduleUnitary ℂ (ExtH k) w)

/-- The reshuffling unitary is natural in `H`. -/
theorem dm_dcShuffle_natural (w : EvenUnitary ℂ H H') (e : dcE' k l H) :
    dcShuffle k l H' (moduleUnitary ℂ (L2H k) (dmWE k l w) e) =
      moduleUnitary ℂ (ExtH l) (dmWH k w) (dcShuffle k l H e) := by
  have h1 := dm_moduleUnitary_comm (K := L2H k) (dmWE k l w)
    (InteriorTensor.unitaryTensor (scalarHom ℂ H') (extSumUnitary k l).symm)
    (InteriorTensor.unitaryTensor (scalarHom ℂ H) (extSumUnitary k l).symm)
    (moduleUnitary ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) w)
    (fun x => dm_unitaryTensor_moduleUnitary _ w x) e
  have h2 := dm_moduleUnitary_comm (K := L2H k) (moduleUnitary ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) w)
    (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H') (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)
    (moduleUnitary ℂ (ExtH k) (moduleUnitary ℂ (ExtH l) w))
    (fun x => dm_assoc_moduleUnitary w x)
    (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
      (extSumUnitary k l).symm) e)
  have h3 := dm_moduleUnitary_comm (K := L2H k)
    (moduleUnitary ℂ (ExtH k) (moduleUnitary ℂ (ExtH l) w))
    (flipUnitary ℂ (ExtH k) (ExtH l) H') (flipUnitary ℂ (ExtH k) (ExtH l) H)
    (moduleUnitary ℂ (ExtH l) (moduleUnitary ℂ (ExtH k) w))
    (fun x => dm_flip_moduleUnitary w x)
    (moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)
      (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
        (extSumUnitary k l).symm) e))
  have h4 := dm_flip_moduleUnitary (K₁ := L2H k) (K₂ := ExtH l)
    (moduleUnitary ℂ (ExtH k) w)
    (moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H)
      (moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)
        (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
          (extSumUnitary k l).symm) e)))
  exact ((congrArg (fun z => flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H')
    (moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H')
      (moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H') z))) h1).trans
    (congrArg (fun z => flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H')
      (moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H') z)) h2)).trans
    ((congrArg (fun z => flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H') z) h3).trans h4)

end Shuffle
section Squares

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E₁ E₂ E₃ E₄ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
  [CompleteSpace E₁] [GradedHilbertModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
  [CompleteSpace E₂] [GradedHilbertModule B E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul Bᵐᵒᵖ E₃] [CStarModule Bᵐᵒᵖ E₃]
  [CompleteSpace E₃] [GradedHilbertModule B E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] [SMul Bᵐᵒᵖ E₄] [CStarModule Bᵐᵒᵖ E₄]
  [CompleteSpace E₄] [GradedHilbertModule B E₄]

/-- Inverting the horizontal sides of a commuting square of unitaries. -/
lemma dm_symm_comm (P : EvenUnitary B E₁ E₂) (P' : EvenUnitary B E₃ E₄)
    (U : EvenUnitary B E₁ E₃) (M : EvenUnitary B E₂ E₄) (h : ∀ z, P' (U z) = M (P z))
    (u : E₂) : P'.symm (M u) = U (P.symm u) := by
  rw [← P.apply_symm_apply u, ← h, EvenUnitary.symm_apply_apply, EvenUnitary.symm_apply_apply]

end Squares

/-- Clifford systems with the same operators are equal. -/
lemma dm_cliffordSystem_ext {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    {δ δ' : CliffordSystem k C F} (h : ∀ j, δ.δ j = δ'.δ j) : δ = δ' := by
  obtain ⟨d, _, _, _⟩ := δ
  obtain ⟨d', _, _, _⟩ := δ'
  obtain rfl : d = d' := funext h
  rfl

/-- `σ^Ψ` only depends on `δ` and `Ψ` (not on the commutation proof). -/
lemma dm_diracSum_congr {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    {δ δ' : CliffordSystem k C F} (hδ : δ = δ') {Ψ Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ = Ψ')
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant) :
    δ.diracSum Ψ hc = δ'.diracSum Ψ' hc' := by
  subst hδ hΨ
  rfl

section Conj

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

variable (k l A Y) in
/-- `W = (1 ⊗ w) ⊗ 1 : E ⊗ C_Y → E' ⊗ C_Y`. -/
abbrev dmWF (w : EvenUnitary ℂ H H') : EvenUnitary C₀(Y, A) (dcF k l A H Y) (dcF k l A H' Y) :=
  InteriorTensor.unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A)) (dmWE k l w)

/-- `W ((X ⊗ 1) ⊗ 1) W⁻¹ = (X ⊗ 1) ⊗ 1`. -/
lemma dm_dcRho_conj (w : EvenUnitary ℂ H H') (X : 𝓛[ℂ](ExtH (k + l))) :
    (dmWF k l A Y w).conj (dcRho k l A H Y X) = dcRho k l A H' Y X :=
  (unitaryTensor_conj_tensorOne C₀(Y, A) _ _).trans
    (congrArg _ (dm_moduleUnitary_conj_tensorOne w X))

/-- `W δ W⁻¹ = δ'`. -/
lemma dm_diracSystem_map (w : EvenUnitary ℂ H H') :
    (diracSystem k l A H Y).map (dmWF k l A Y w).conj (EvenUnitary.conj_one' _) =
      diracSystem k l A H' Y :=
  dm_cliffordSystem_ext fun j => dm_dcRho_conj w (dcCliff k l j)

variable (k l) in
/-- The Clifford datum `Ad(1 ⊗ (w ⊗ 1)) ∘ Ψ` on `H'`. -/
def dmDatumConj (w : EvenUnitary ℂ H H') (Ψ : CliffDatum k l A H Y) : CliffDatum k l A H' Y :=
  (C0.map (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w) (k + l))).comp Ψ

/-- `𝖺'⁻¹ (1 ⊗ (w ⊗ 1)) 𝖺 = ((1 ⊗ w) ⊗ 1)` on values. -/
lemma dm_coeffVal_conj (w : EvenUnitary ℂ H H') (Z : (cliffCompacts H A (k + l)).Carrier) :
    coeffVal k l A H' (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w) (k + l) Z) =
      (InteriorTensor.unitaryTensor (scalarHom A A) (dmWE k l w)).toIsometry.embCompacts
        (coeffVal k l A H Z) := by
  refine Subtype.ext ((coe_coeffVal _).trans ?_)
  refine ((congrArg (dcAssoc k l A H').symm.conj (incl_cliffConjHom _ Z)).trans ?_).trans
    (EvenUnitary.embCompacts_toIsometry _ _).symm
  refine (evenUnitary_conj_conj_of_comm _ _ _ _ (dm_symm_comm _ _ _ _
    (fun z => dm_assoc_unitaryTensor w z)) _).trans ?_
  exact congrArg _ (coe_coeffVal Z).symm

/-- Naturality of the coefficient form: `(Ad(1 ⊗ (w ⊗ 1)) Ψ)^♮ = Ad W ∘ Ψ^♮`. -/
theorem dm_coeffForm_conj (w : EvenUnitary ℂ H H') (Ψ : CliffDatum k l A H Y) :
    (C0.map (dmWF k l A Y w).conj).comp (coeffForm Ψ) = coeffForm (dmDatumConj k l w Ψ) := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => ?_
  change (dmWF k l A Y w).conj ((piFamInv (dcE k l H)
      (C0.map (coeffVal k l A H) (C0curry (Ψ f) x)) : 𝓛[C₀(Y, A)](dcF k l A H Y))) =
    ((piFamInv (dcE k l H') (C0.map (coeffVal k l A H')
      (C0curry (dmDatumConj k l w Ψ f) x)) : 𝓛[C₀(Y, A)](dcF k l A H' Y)))
  refine (EvenUnitary.embCompacts_toIsometry _ _).symm.trans (congrArg Subtype.val ?_)
  refine piFam_injective (K := dcE k l H') ?_
  refine (famInv_stdUnitary_unitaryTensor (dmWE k l w) _).trans ?_
  refine ((congrArg (C0.map _) (piFam_piFamInv (C0.map (coeffVal k l A H)
    (C0curry (Ψ f) x)))).trans ?_).trans (piFam_piFamInv _).symm
  exact ZeroAtInftyContinuousMap.ext fun y => (dm_coeffVal_conj w (Ψ f (x, y))).symm
/-- `(1 ⊗ W) (1 ⊗ S) (1 ⊗ W)⁻¹ = 1 ⊗ S'` for `S ∈ G`, `S' ∈ G'`: membership in `K^G`. -/
theorem dm_conj_mem_dcKG (w : EvenUnitary ℂ H H') (X : (dcKG k l A H Y).Carrier) :
    (ampU k (dmWF k l A Y w)).conj ((dcKG k l A H Y).incl X) ∈ dcKG k l A H' Y := by
  have hX := mem_compactCommutant.1 X.2
  refine mem_compactCommutant.2 ⟨fun S hS => ?_, EvenUnitary.conj_mem_compacts _ hX.2⟩
  have key : ∀ S₀ ∈ cliffG k l A H Y, GradedCommutesWith
      ((ampU k (dmWF k l A Y w)).conj ((dcKG k l A H Y).incl X))
      (idT (k := k) ((dmWF k l A Y w).conj S₀)) := fun S₀ hS₀ =>
    (congrArg (GradedCommutesWith ((ampU k (dmWF k l A Y w)).conj ((dcKG k l A H Y).incl X)))
      (ampU_conj_idT (dmWF k l A Y w) S₀)).mp ((hX.1 S₀ hS₀).map (ampU k (dmWF k l A Y w)).conj)
  obtain ⟨j, rfl | rfl⟩ := hS
  · exact (congrArg (fun S => GradedCommutesWith
      ((ampU k (dmWF k l A Y w)).conj ((dcKG k l A H Y).incl X)) (idT (k := k) S))
      (dm_dcRho_conj w _)).mp (key _ ⟨j, Or.inl rfl⟩)
  · exact (congrArg (fun S => GradedCommutesWith
      ((ampU k (dmWF k l A Y w)).conj ((dcKG k l A H Y).incl X)) (idT (k := k) S))
      ((map_neg (dmWF k l A Y w).conj _).trans (congrArg Neg.neg (dm_dcRho_conj w _)))).mp
      (key _ ⟨j, Or.inr rfl⟩)

variable (k l A Y) in
/-- Conjugation by `1 ⊗ W` as a graded ⋆-homomorphism `K^G → K'^G`. -/
def dmKappa (w : EvenUnitary ℂ H H') : (dcKG k l A H Y).Carrier →⋆ᵍ (dcKG k l A H' Y).Carrier :=
  (dcKG k l A H' Y).lift (((ampU k (dmWF k l A Y w)).conj).comp (dcKG k l A H Y).incl)
    (dm_conj_mem_dcKG w)

/-- `𝔄(Ad(1 ⊗ W)) ∘ σ^{Ψ^♮} = σ^{(Ad(1 ⊗ (w ⊗ 1)) Ψ)^♮}` in `𝔄(K'^G)`. -/
theorem dm_map_dmKappa_diracSumKG (w : EvenUnitary ℂ H H') (Ψ : CliffDatum k l A H (V l)) :
    (AsymptoticAlgebra.map (dmKappa k l A (V l) w)).comp (diracSumKG Ψ) =
      diracSumKG (dmDatumConj k l w Ψ) := by
  refine map_comp_injective _ GradedSubalgebra.incl_injective ?_
  refine ((congrArg (fun r => r.comp (diracSumKG Ψ))
    (AsymptoticAlgebra.map_comp_map (dcKG k l A H' (V l)).incl (dmKappa k l A (V l) w))).trans
    ?_).trans (map_incl_comp_diracSumKG _).symm
  refine ((congrArg (fun r => r.comp (diracSumKG Ψ))
    (AsymptoticAlgebra.map_comp_map (ampU k (dmWF k l A (V l) w)).conj
      (dcKG k l A H (V l)).incl).symm).trans ?_)
  refine (congrArg (GradedHom.comp (AsymptoticAlgebra.map (ampU k (dmWF k l A (V l) w)).conj))
    (map_incl_comp_diracSumKG Ψ)).trans ?_
  refine (map_ampU_conj_comp_diracSum _ _ _ _ fun f x =>
    conj_comp_mem_commutant _ _ (coeffForm_mem_commutant Ψ) f x).trans ?_
  exact dm_diracSum_congr (dm_diracSystem_map w) (dm_coeffForm_conj w Ψ) _ _

/-- Naturality of `𝗏`: `𝗏' ((1 ⊗ (1 ⊗ w)) ⊗ 1) = (1 ⊗ (w' ⊗ 1)) 𝗏`. -/
theorem dm_dcV_natural (w : EvenUnitary ℂ H H') (z : dcE' k l H ⊗ᴴ[A] A) :
    dcV k l A H' (InteriorTensor.unitaryTensor (scalarHom A A)
        (moduleUnitary ℂ (L2H k) (dmWE k l w)) z) =
      moduleUnitary A (ExtH l) (InteriorTensor.unitaryTensor (scalarHom A A) (dmWH k w))
        (dcV k l A H z) :=
  (congrArg (HilbTensor.assoc A (ExtH l) (dcH' k H') A)
    (dm_unitaryTensor_comm _ _ _ _ (fun e => dm_dcShuffle_natural w e) z)).trans
    (dm_assoc_unitaryTensor (dmWH k w) _)

/-- Naturality of `α̂`: `α̂(Ad(1 ⊗ W) X) = Ad(1 ⊗ (w' ⊗ 1)) α̂(X)`, `w' = 1 ⊗ (1 ⊗ w)`. -/
theorem dm_alphaHatHom_dmKappa (w : EvenUnitary ℂ H H') (X : (dcKG k l A H Y).Carrier) :
    alphaHatHom k l A H' Y (dmKappa k l A Y w X) =
      C0.map (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) (dmWH k w)) l)
        (alphaHatHom k l A H Y X) := by
  refine ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext ?_
  have h1 : (dcAssocL k l A H' Y).toIsometry.embCompacts
      (dcKGToCompacts k l A H' Y (dmKappa k l A Y w X)) =
      (InteriorTensor.unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A))
        (moduleUnitary ℂ (L2H k) (dmWE k l w))).toIsometry.embCompacts
        ((dcAssocL k l A H Y).toIsometry.embCompacts (dcKGToCompacts k l A H Y X)) := by
    refine Subtype.ext ((EvenUnitary.embCompacts_toIsometry _ _).trans
      (Eq.trans ?_ (EvenUnitary.embCompacts_toIsometry _ _).symm))
    refine (evenUnitary_conj_conj_of_comm (ampU k (dmWF k l A Y w)) (dcAssocL k l A H' Y)
      (dcAssocL k l A H Y) (InteriorTensor.unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A))
        (moduleUnitary ℂ (L2H k) (dmWE k l w))) (dm_symm_comm _ _ _ _
      (fun z => dm_assoc_unitaryTensor (dmWE k l w) z)) ((dcKG k l A H Y).incl X)).trans ?_
    exact congrArg _ (EvenUnitary.embCompacts_toIsometry (dcAssocL k l A H Y)
      (dcKGToCompacts k l A H Y X)).symm
  have h2 := DFunLike.congr_fun (famInv_stdUnitary_unitaryTensor
    (moduleUnitary ℂ (L2H k) (dmWE k l w))
    ((dcAssocL k l A H Y).toIsometry.embCompacts (dcKGToCompacts k l A H Y X))) y
  refine (coe_alphaHatK_apply _ y).trans ?_
  refine ((congrArg (fun T : 𝒦[C₀(Y, A)](dcE' k l H' ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) =>
    (dcV k l A H').conj (piFam (dcE' k l H') T y : 𝓛[A](dcE' k l H' ⊗ᴴ[A] A))) h1).trans
      ?_).trans (incl_cliffConjHom _ _).symm
  refine (congrArg (fun T : 𝒦[A](dcE' k l H' ⊗ᴴ[A] A) =>
    (dcV k l A H').conj (T : 𝓛[A](dcE' k l H' ⊗ᴴ[A] A))) h2).trans ?_
  refine (congrArg (dcV k l A H').conj (EvenUnitary.embCompacts_toIsometry _ _)).trans ?_
  exact (evenUnitary_conj_conj_of_comm (InteriorTensor.unitaryTensor (scalarHom A A)
    (moduleUnitary ℂ (L2H k) (dmWE k l w))) (dcV k l A H') (dcV k l A H)
    (moduleUnitary A (ExtH l) (InteriorTensor.unitaryTensor (scalarHom A A) (dmWH k w)))
    (dm_dcV_natural w) _).trans (congrArg _ (coe_alphaHatK_apply _ y).symm)

end Conj

/-- Transport of the class `[α̂(χ_t)]_l` along a homomorphism `κ : K^G → K'^G` intertwining the
asymptotic graded sums and, through `α̂`, conjugation by `1 ⊗ (w' ⊗ 1)`. -/
theorem dm_alphaClass_eq_of_hom {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Grading A] {H H' : GHilb ℂ}
    (Ψ : CliffDatum k l A H (V l)) (Ψ' : CliffDatum k l A H' (V l))
    (w' : EvenUnitary ℂ (dcH' k H) (dcH' k H'))
    (κ : (dcKG k l A H (V l)).Carrier →⋆ᵍ (dcKG k l A H' (V l)).Carrier)
    (hσ : (AsymptoticAlgebra.map κ).comp (diracSumKG Ψ) = diracSumKG Ψ')
    (hα : ∀ X, alphaHatHom k l A H' (V l) (κ X) =
      C0.map (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w') l)
        (alphaHatHom k l A H (V l) X)) :
    alphaClass Ψ' = alphaClass Ψ := by
  obtain ⟨χt, hχ⟩ := exists_isLift_dcKG Ψ
  have h1 : IsLift ((BoundedPath.map κ).comp χt) (diracSumKG Ψ') :=
    (congrArg (IsLift ((BoundedPath.map κ).comp χt)) hσ).mp
      (((isLift_dcKG_iff Ψ χt).1 hχ).map κ)
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  have e : alphaHat ((BoundedPath.eval t).comp ((BoundedPath.map κ).comp χt)) =
      cliffFamilyConj w' (alphaHat ((BoundedPath.eval t).comp χt)) :=
    GradedHom.ext fun f => hα (χt f t)
  refine (cliffFamilyClass_alphaHat Ψ' ((isLift_dcKG_iff Ψ' _).2 h1) t).symm.trans ?_
  refine ((congrArg cliffFamilyClass e).trans (cliffFamilyClass_conj _ _)).trans ?_
  exact cliffFamilyClass_alphaHat Ψ hχ t

section GenericIso

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {K K' K₁ K₂ K₃ K₄ : Type*}
  [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]
  [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K'] [CStarModule ℂᵐᵒᵖ K']
  [CompleteSpace K'] [GradedHilbertModule ℂ K']
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]
  [NormedAddCommGroup K₃] [NormedSpace ℂ K₃] [SMul ℂᵐᵒᵖ K₃] [CStarModule ℂᵐᵒᵖ K₃]
  [CompleteSpace K₃] [GradedHilbertModule ℂ K₃]
  [NormedAddCommGroup K₄] [NormedSpace ℂ K₄] [SMul ℂᵐᵒᵖ K₄] [CStarModule ℂᵐᵒᵖ K₄]
  [CompleteSpace K₄] [GradedHilbertModule ℂ K₄]
variable {F F' F₁ F₂ F₃ F₄ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Bᵐᵒᵖ F'] [CStarModule Bᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule B F']
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
  [CompleteSpace F₁] [GradedHilbertModule B F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
  [CompleteSpace F₂] [GradedHilbertModule B F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [SMul Bᵐᵒᵖ F₃] [CStarModule Bᵐᵒᵖ F₃]
  [CompleteSpace F₃] [GradedHilbertModule B F₃]
  [NormedAddCommGroup F₄] [NormedSpace ℂ F₄] [SMul Bᵐᵒᵖ F₄] [CStarModule Bᵐᵒᵖ F₄]
  [CompleteSpace F₄] [GradedHilbertModule B F₄]


/-! #### `1 ⊗ J` for an even isometry `J` -/

section ModuleIsometry

variable (B) (K) in
/-- The even isometry `1 ⊗ J : K ⊗ F → K ⊗ F'` (`liOneTensorIso`). -/
abbrev dmModIso (J : EvenIsometry B F F') : EvenIsometry B (K ⊗ᴴ[B] F) (K ⊗ᴴ[B] F') :=
  liOneTensorIso K J

lemma dmModIso_tmul (J : EvenIsometry B F F') (ξ : K) (x : F) :
    dmModIso B K J (tmul B ξ x) = tmul B ξ (J x) :=
  liOneTensorIso_tmul K J ξ x

end ModuleIsometry

/-! #### Naturality squares for isometries -/

/-- `V ∘ J = J' ∘ V'` gives `(V ⊗ 1)(J ⊗ 1) = (J' ⊗ 1)(V' ⊗ 1)`. -/
lemma dm_isoT_comm (J : EvenIsometry ℂ K₁ K₂) (V : EvenUnitary ℂ K₂ K₄)
    (V' : EvenUnitary ℂ K₁ K₃) (J' : EvenIsometry ℂ K₃ K₄) (h : ∀ e, V (J e) = J' (V' e))
    (z : K₁ ⊗ᴴ[B] F) :
    InteriorTensor.unitaryTensor (scalarHom B F) V (isometryTensor B F J z) =
      isometryTensor B F J' (InteriorTensor.unitaryTensor (scalarHom B F) V' z) :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.unitaryTensor (scalarHom B F) V (isometryTensor B F J z))
    (g := fun z => isometryTensor B F J' (InteriorTensor.unitaryTensor (scalarHom B F) V' z))
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    ((EvenIsometry.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun ξ x => by
      change InteriorTensor.unitaryTensor (scalarHom B F) V (isometryTensor B F J (tmul B ξ x)) =
        isometryTensor B F J' (InteriorTensor.unitaryTensor (scalarHom B F) V' (tmul B ξ x))
      rw [isometryTensor_tmul, InteriorTensor.unitaryTensor_tmul,
        InteriorTensor.unitaryTensor_tmul, isometryTensor_tmul, h]) z

/-- `V ∘ J = J' ∘ V'` gives `(1 ⊗ V)(1 ⊗ J) = (1 ⊗ J')(1 ⊗ V')`. -/
lemma dm_modIso_comm (J : EvenIsometry B F₁ F₂) (V : EvenUnitary B F₂ F₄)
    (V' : EvenUnitary B F₁ F₃) (J' : EvenIsometry B F₃ F₄) (h : ∀ e, V (J e) = J' (V' e))
    (z : K ⊗ᴴ[B] F₁) :
    moduleUnitary B K V (dmModIso B K J z) = dmModIso B K J' (moduleUnitary B K V' z) :=
  InteriorTensor.eq_of_tmul (scalarHom B F₁)
    (f := fun z => moduleUnitary B K V (dmModIso B K J z))
    (g := fun z => dmModIso B K J' (moduleUnitary B K V' z))
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    ((EvenIsometry.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun ξ x => by simp only [moduleUnitary_tmul, dmModIso_tmul, h]) z

/-- `(U ⊗ 1)(1 ⊗ J) = (1 ⊗ J)(U ⊗ 1)`. -/
lemma dm_unitaryTensor_modIso (U : EvenUnitary ℂ K K') (J : EvenIsometry B F F')
    (z : K ⊗ᴴ[B] F) :
    InteriorTensor.unitaryTensor (scalarHom B F') U (dmModIso B K J z) =
      dmModIso B K' J (InteriorTensor.unitaryTensor (scalarHom B F) U z) :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.unitaryTensor (scalarHom B F') U (dmModIso B K J z))
    (g := fun z => dmModIso B K' J (InteriorTensor.unitaryTensor (scalarHom B F) U z))
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    ((EvenIsometry.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun ξ x => by
      change InteriorTensor.unitaryTensor (scalarHom B F') U (dmModIso B K J (tmul B ξ x)) =
        dmModIso B K' J (InteriorTensor.unitaryTensor (scalarHom B F) U (tmul B ξ x))
      rw [dmModIso_tmul, InteriorTensor.unitaryTensor_tmul,
        InteriorTensor.unitaryTensor_tmul, dmModIso_tmul]) z

/-- `𝖺 (1 ⊗ J) = (1 ⊗ (1 ⊗ J)) 𝖺`. -/
lemma dm_assoc_modIso (J : EvenIsometry B F F') (z : (K₁ ⊗ᴴ[ℂ] K₂) ⊗ᴴ[B] F) :
    assoc B K₁ K₂ F' (dmModIso B (K₁ ⊗ᴴ[ℂ] K₂) J z) =
      dmModIso B K₁ (dmModIso B K₂ J) (assoc B K₁ K₂ F z) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom ℂ K₂) (scalarHom B F)
    (f := fun z => assoc B K₁ K₂ F' (dmModIso B (K₁ ⊗ᴴ[ℂ] K₂) J z))
    (g := fun z => dmModIso B K₁ (dmModIso B K₂ J) (assoc B K₁ K₂ F z))
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    ((EvenIsometry.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun ξ η x => by
      change assoc B K₁ K₂ F' (dmModIso B (K₁ ⊗ᴴ[ℂ] K₂) J (tmul B (tmul ℂ ξ η) x)) =
        dmModIso B K₁ (dmModIso B K₂ J) (assoc B K₁ K₂ F (tmul B (tmul ℂ ξ η) x))
      rw [dmModIso_tmul, assoc_tmul_tmul, assoc_tmul_tmul, dmModIso_tmul, dmModIso_tmul]) z

/-- `𝖺 ((1 ⊗ j) ⊗ 1) = (1 ⊗ (j ⊗ 1)) 𝖺`. -/
lemma dm_assoc_isoT (j : EvenIsometry ℂ K₂ K₃) (z : (K₁ ⊗ᴴ[ℂ] K₂) ⊗ᴴ[B] F) :
    assoc B K₁ K₃ F (isometryTensor B F (dmModIso ℂ K₁ j) z) =
      dmModIso B K₁ (isometryTensor B F j) (assoc B K₁ K₂ F z) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom ℂ K₂) (scalarHom B F)
    (f := fun z => assoc B K₁ K₃ F (isometryTensor B F (dmModIso ℂ K₁ j) z))
    (g := fun z => dmModIso B K₁ (isometryTensor B F j) (assoc B K₁ K₂ F z))
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    ((EvenIsometry.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun ξ η x => by
      change assoc B K₁ K₃ F (isometryTensor B F (dmModIso ℂ K₁ j) (tmul B (tmul ℂ ξ η) x)) =
        dmModIso B K₁ (isometryTensor B F j) (assoc B K₁ K₂ F (tmul B (tmul ℂ ξ η) x))
      rw [isometryTensor_tmul, dmModIso_tmul, assoc_tmul_tmul, assoc_tmul_tmul, dmModIso_tmul,
        isometryTensor_tmul]) z

/-- `𝗌 (1 ⊗ (1 ⊗ J)) = (1 ⊗ (1 ⊗ J)) 𝗌`. -/
lemma dm_flip_modIso (J : EvenIsometry B F F') (z : K₁ ⊗ᴴ[B] (K₂ ⊗ᴴ[B] F)) :
    flipUnitary B K₁ K₂ F' (dmModIso B K₁ (dmModIso B K₂ J) z) =
      dmModIso B K₂ (dmModIso B K₁ J) (flipUnitary B K₁ K₂ F z) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom B F) (scalarHom B (K₂ ⊗ᴴ[B] F))
    (f := fun z => flipUnitary B K₁ K₂ F' (dmModIso B K₁ (dmModIso B K₂ J) z))
    (g := fun z => dmModIso B K₂ (dmModIso B K₁ J) (flipUnitary B K₁ K₂ F z))
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    ((EvenIsometry.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun ξ η x => by
      change flipUnitary B K₁ K₂ F' (dmModIso B K₁ (dmModIso B K₂ J) (tmul B ξ (tmul B η x))) =
        dmModIso B K₂ (dmModIso B K₁ J) (flipUnitary B K₁ K₂ F (tmul B ξ (tmul B η x)))
      rw [dmModIso_tmul, dmModIso_tmul, flip_tmul, flip_tmul, EvenIsometry.map_add,
        dmModIso_tmul, dmModIso_tmul, dmModIso_tmul, dmModIso_tmul]) z

end GenericIso
section EmbSquares

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E₁ E₂ E₃ E₄ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
  [CompleteSpace E₁] [GradedHilbertModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
  [CompleteSpace E₂] [GradedHilbertModule B E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul Bᵐᵒᵖ E₃] [CStarModule Bᵐᵒᵖ E₃]
  [CompleteSpace E₃] [GradedHilbertModule B E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] [SMul Bᵐᵒᵖ E₄] [CStarModule Bᵐᵒᵖ E₄]
  [CompleteSpace E₄] [GradedHilbertModule B E₄]

/-- Transports along a commuting square of even isometries agree. -/
lemma dm_emb_comm (a : EvenIsometry B E₁ E₂) (b : EvenIsometry B E₂ E₄)
    (c : EvenIsometry B E₁ E₃) (d : EvenIsometry B E₃ E₄) (h : ∀ z, b (a z) = d (c z))
    (K : 𝒦[B](E₁)) : b.embCompacts (a.embCompacts K) = d.embCompacts (c.embCompacts K) := by
  have e : b.comp a = d.comp c := EvenIsometry.ext fun z => h z
  have h1 := DFunLike.congr_fun (EvenIsometry.embCompacts_comp b a) K
  have h2 := DFunLike.congr_fun (EvenIsometry.embCompacts_comp d c) K
  exact h1.symm.trans ((congrArg (fun j => j.embCompacts K) e).trans h2)

/-- Inverting the horizontal (unitary) sides of a commuting square with isometric vertical
sides. -/
lemma dm_symm_comm_iso (P : EvenUnitary B E₁ E₂) (P' : EvenUnitary B E₃ E₄)
    (U : EvenIsometry B E₁ E₃) (M : EvenIsometry B E₂ E₄) (h : ∀ z, P' (U z) = M (P z))
    (u : E₂) : P'.symm (M u) = U (P.symm u) := by
  rw [← P.apply_symm_apply u, ← h, EvenUnitary.symm_apply_apply, EvenUnitary.symm_apply_apply]

end EmbSquares

section IsoShuffle

variable {k l : ℕ} {H H' : GHilb ℂ}

/-- The reshuffling unitary is natural for even isometries `j : H → H'`. -/
theorem dm_dcShuffle_iso (j : EvenIsometry ℂ H H') (e : dcE' k l H) :
    dcShuffle k l H' (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH (k + l)) j) e) =
      dmModIso ℂ (ExtH l) (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH k) j)) (dcShuffle k l H e) := by
  have h1 := dm_modIso_comm (K := L2H k) (dmModIso ℂ (ExtH (k + l)) j)
    (InteriorTensor.unitaryTensor (scalarHom ℂ H') (extSumUnitary k l).symm)
    (InteriorTensor.unitaryTensor (scalarHom ℂ H) (extSumUnitary k l).symm)
    (dmModIso ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) j)
    (fun x => dm_unitaryTensor_modIso _ j x) e
  have h2 := dm_modIso_comm (K := L2H k) (dmModIso ℂ (ExtH k ⊗ᴴ[ℂ] ExtH l) j)
    (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H') (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)
    (dmModIso ℂ (ExtH k) (dmModIso ℂ (ExtH l) j))
    (fun x => dm_assoc_modIso j x)
    (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
      (extSumUnitary k l).symm) e)
  have h3 := dm_modIso_comm (K := L2H k)
    (dmModIso ℂ (ExtH k) (dmModIso ℂ (ExtH l) j))
    (flipUnitary ℂ (ExtH k) (ExtH l) H') (flipUnitary ℂ (ExtH k) (ExtH l) H)
    (dmModIso ℂ (ExtH l) (dmModIso ℂ (ExtH k) j))
    (fun x => dm_flip_modIso j x)
    (moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)
      (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
        (extSumUnitary k l).symm) e))
  have h4 := dm_flip_modIso (K₁ := L2H k) (K₂ := ExtH l)
    (dmModIso ℂ (ExtH k) j)
    (moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H)
      (moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H)
        (moduleUnitary ℂ (L2H k) (InteriorTensor.unitaryTensor (scalarHom ℂ H)
          (extSumUnitary k l).symm) e)))
  exact ((congrArg (fun z => flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H')
    (moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H')
      (moduleUnitary ℂ (L2H k) (HilbTensor.assoc ℂ (ExtH k) (ExtH l) H') z))) h1).trans
    (congrArg (fun z => flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H')
      (moduleUnitary ℂ (L2H k) (flipUnitary ℂ (ExtH k) (ExtH l) H') z)) h2)).trans
    ((congrArg (fun z => flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H') z) h3).trans h4)

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- Naturality of `𝗏` for even isometries. -/
theorem dm_dcV_iso (j : EvenIsometry ℂ H H') (z : dcE' k l H ⊗ᴴ[A] A) :
    dcV k l A H' (isometryTensor A A (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH (k + l)) j)) z) =
      dmModIso A (ExtH l) (isometryTensor A A (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH k) j)))
        (dcV k l A H z) :=
  (congrArg (HilbTensor.assoc A (ExtH l) (dcH' k H') A)
    (dm_isoT_comm _ _ _ _ (fun e => dm_dcShuffle_iso j e) z)).trans
    (dm_assoc_isoT (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH k) j)) _)

/-- Naturality of `𝖺'` for even isometries. -/
theorem dm_dcAssocL_iso (j : EvenIsometry ℂ H H') (x : L2F C₀(Y, A) (dcF k l A H Y) k) :
    dcAssocL k l A H' Y (dmModIso C₀(Y, A) (L2H k) (isometryTensor C₀(Y, A) C₀(Y, A)
        (dmModIso ℂ (ExtH (k + l)) j)) x) =
      isometryTensor C₀(Y, A) C₀(Y, A) (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH (k + l)) j))
        (dcAssocL k l A H Y x) :=
  dm_symm_comm_iso _ _ _ _ (fun z => dm_assoc_isoT (dmModIso ℂ (ExtH (k + l)) j) z) x

/-- Naturality of `𝖺⁻¹ : Λ_{k+l} ⊗ (H ⊗ A) → E ⊗ A` for even isometries. -/
theorem dm_dcAssoc_symm_iso (j : EvenIsometry ℂ H H')
    (u : ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :
    (dcAssoc k l A H').symm (dmModIso A (ExtH (k + l)) (isometryTensor A A j) u) =
      isometryTensor A A (dmModIso ℂ (ExtH (k + l)) j) ((dcAssoc k l A H).symm u) :=
  dm_symm_comm_iso _ _ _ _ (fun z => dm_assoc_isoT j z) u

end IsoShuffle
section SumGenericB

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {K Ks K₁ K₂ : Type*}
  [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]
  [NormedAddCommGroup Ks] [NormedSpace ℂ Ks] [SMul ℂᵐᵒᵖ Ks] [CStarModule ℂᵐᵒᵖ Ks]
  [CompleteSpace Ks] [GradedHilbertModule ℂ Ks]
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]
variable {F F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
  [CompleteSpace F₁] [GradedHilbertModule B F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
  [CompleteSpace F₂] [GradedHilbertModule B F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [SMul Bᵐᵒᵖ F₃] [CStarModule Bᵐᵒᵖ F₃]
  [CompleteSpace F₃] [GradedHilbertModule B F₃]

/-- If `p J = ι₁` then `(1 ⊗ p)` followed by distributivity maps `1 ⊗ J` to `ι₁`. -/
lemma dm_tensorSumUnitary'_modIso (p : EvenUnitary B F (F₁ ⊕[B] F₂)) (J : EvenIsometry B F₁ F)
    (hJ : ∀ e, p (J e) = EvenIsometry.inl B F₁ F₂ e) (z : K ⊗ᴴ[B] F₁) :
    tensorSumUnitary' K p (dmModIso B K J z) =
      EvenIsometry.inl B (K ⊗ᴴ[B] F₁) (K ⊗ᴴ[B] F₂) z :=
  InteriorTensor.eq_of_tmul (scalarHom B F₁)
    (f := fun z => tensorSumUnitary' K p (dmModIso B K J z))
    (g := fun z => EvenIsometry.inl B (K ⊗ᴴ[B] F₁) (K ⊗ᴴ[B] F₂) z)
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    (EvenIsometry.continuous _)
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => EvenIsometry.map_add _ u v)
    (fun ξ x => by
      change tensorSumUnitary' K p (dmModIso B K J (tmul B ξ x)) =
        EvenIsometry.inl B (K ⊗ᴴ[B] F₁) (K ⊗ᴴ[B] F₂) (tmul B ξ x)
      simp only [tensorSumUnitary', EvenUnitary.trans_apply, dmModIso_tmul, moduleUnitary_tmul,
        hJ, sumUnitaryRight_tmul]
      exact HilbertModules.DirectSum.ext rfl (tmul_zero_right B ξ)) z

/-- If `p J = ι₁` (Hilbert spaces) then `U₃ (p ⊗ 1)(J ⊗ 1) = ι₁`. -/
lemma dm_sumUnitary_isoT (p : EvenUnitary ℂ Ks (K₁ ⊕[ℂ] K₂)) (J : EvenIsometry ℂ K₁ Ks)
    (hJ : ∀ e, p (J e) = EvenIsometry.inl ℂ K₁ K₂ e) (z : K₁ ⊗ᴴ[B] F) :
    InteriorTensor.sumUnitary (scalarHom B F)
        (InteriorTensor.unitaryTensor (scalarHom B F) p (isometryTensor B F J z)) =
      EvenIsometry.inl B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.sumUnitary (scalarHom B F)
        (InteriorTensor.unitaryTensor (scalarHom B F) p (isometryTensor B F J z)))
    (g := fun z => EvenIsometry.inl B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z)
    ((EvenUnitary.continuous_coe _).comp ((EvenUnitary.continuous_coe _).comp
      (EvenIsometry.continuous _)))
    (EvenIsometry.continuous _)
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => EvenIsometry.map_add _ u v)
    (fun ξ x => by
      change InteriorTensor.sumUnitary (scalarHom B F)
          (InteriorTensor.unitaryTensor (scalarHom B F) p (isometryTensor B F J (tmul B ξ x))) =
        EvenIsometry.inl B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) (tmul B ξ x)
      rw [isometryTensor_tmul, InteriorTensor.unitaryTensor_tmul, hJ, sumUnitary_tmul']
      exact HilbertModules.DirectSum.ext rfl (InteriorTensor.tmul_zero_left _ x)) z

end SumGenericB
section SumGenericInr

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {K Ks K₁ K₂ : Type*}
  [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]
  [NormedAddCommGroup Ks] [NormedSpace ℂ Ks] [SMul ℂᵐᵒᵖ Ks] [CStarModule ℂᵐᵒᵖ Ks]
  [CompleteSpace Ks] [GradedHilbertModule ℂ Ks]
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]
variable {F F₁ F₂ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
  [CompleteSpace F₁] [GradedHilbertModule B F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
  [CompleteSpace F₂] [GradedHilbertModule B F₂]

/-- If `p J = ι₂` then `(1 ⊗ p)` followed by distributivity maps `1 ⊗ J` to `ι₂`. -/
lemma dm_tensorSumUnitary'_modIso_inr (p : EvenUnitary B F (F₁ ⊕[B] F₂))
    (J : EvenIsometry B F₂ F) (hJ : ∀ e, p (J e) = EvenIsometry.inr B F₁ F₂ e)
    (z : K ⊗ᴴ[B] F₂) :
    tensorSumUnitary' K p (dmModIso B K J z) =
      EvenIsometry.inr B (K ⊗ᴴ[B] F₁) (K ⊗ᴴ[B] F₂) z :=
  InteriorTensor.eq_of_tmul (scalarHom B F₂)
    (f := fun z => tensorSumUnitary' K p (dmModIso B K J z))
    (g := fun z => EvenIsometry.inr B (K ⊗ᴴ[B] F₁) (K ⊗ᴴ[B] F₂) z)
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    (EvenIsometry.continuous _)
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => EvenIsometry.map_add _ u v)
    (fun ξ x => by
      change tensorSumUnitary' K p (dmModIso B K J (tmul B ξ x)) =
        EvenIsometry.inr B (K ⊗ᴴ[B] F₁) (K ⊗ᴴ[B] F₂) (tmul B ξ x)
      simp only [tensorSumUnitary', EvenUnitary.trans_apply, dmModIso_tmul, moduleUnitary_tmul,
        hJ, sumUnitaryRight_tmul]
      exact HilbertModules.DirectSum.ext (tmul_zero_right B ξ) rfl) z

/-- If `p J = ι₂` (Hilbert spaces) then `U₃ (p ⊗ 1)(J ⊗ 1) = ι₂`. -/
lemma dm_sumUnitary_isoT_inr (p : EvenUnitary ℂ Ks (K₁ ⊕[ℂ] K₂)) (J : EvenIsometry ℂ K₂ Ks)
    (hJ : ∀ e, p (J e) = EvenIsometry.inr ℂ K₁ K₂ e) (z : K₂ ⊗ᴴ[B] F) :
    InteriorTensor.sumUnitary (scalarHom B F)
        (InteriorTensor.unitaryTensor (scalarHom B F) p (isometryTensor B F J z)) =
      EvenIsometry.inr B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.sumUnitary (scalarHom B F)
        (InteriorTensor.unitaryTensor (scalarHom B F) p (isometryTensor B F J z)))
    (g := fun z => EvenIsometry.inr B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z)
    ((EvenUnitary.continuous_coe _).comp ((EvenUnitary.continuous_coe _).comp
      (EvenIsometry.continuous _)))
    (EvenIsometry.continuous _)
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => EvenIsometry.map_add _ u v)
    (fun ξ x => by
      change InteriorTensor.sumUnitary (scalarHom B F)
          (InteriorTensor.unitaryTensor (scalarHom B F) p (isometryTensor B F J (tmul B ξ x))) =
        EvenIsometry.inr B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) (tmul B ξ x)
      rw [isometryTensor_tmul, InteriorTensor.unitaryTensor_tmul, hJ, sumUnitary_tmul']
      exact HilbertModules.DirectSum.ext (InteriorTensor.tmul_zero_left _ x) rfl) z

end SumGenericInr

/-- Graded commutation in a product algebra, componentwise. -/
lemma dm_gradedCommutesWith_prod {L L' : Type*} [NonUnitalCStarAlgebra L] [Grading L]
    [NonUnitalCStarAlgebra L'] [Grading L'] {x a : L} {y b : L'}
    (h : GradedCommutesWith x a) (h' : GradedCommutesWith y b) :
    GradedCommutesWith ((x, y) : L × L') (a, b) :=
  ⟨Prod.ext h.1 h'.1, Prod.ext h.2 h'.2⟩

/-- `0` graded-commutes with everything. -/
lemma dm_gradedCommutesWith_zero {L : Type*} [NonUnitalCStarAlgebra L] [Grading L] (a : L) :
    GradedCommutesWith (0 : L) a := by
  refine ⟨?_, ?_⟩ <;> simp [Grading.evenPart, Grading.oddPart]

section AlphaIso

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- Naturality of `α̂` (on all compact operators) for an even isometry `j : H → H_s` admitting a
unitary `p : H_s ≅ H ⊕ H₂` with `p j = ι₁`. -/
theorem dm_alphaHatK_iso {H Hs : GHilb ℂ} (j : EvenIsometry ℂ H Hs)
    (X : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) (y : Y) :
    alphaHatK k l A Hs Y ((dmModIso C₀(Y, A) (L2H k) (isometryTensor C₀(Y, A) C₀(Y, A)
        (dmModIso ℂ (ExtH (k + l)) j))).embCompacts X) y =
      (dmModIso A (ExtH l) (isometryTensor A A (dmModIso ℂ (L2H k)
        (dmModIso ℂ (ExtH k) j)))).embCompacts (alphaHatK k l A H Y X y) := by
  have h1 := dm_emb_comm _ (dcAssocL k l A Hs Y).toIsometry (dcAssocL k l A H Y).toIsometry
    (isometryTensor C₀(Y, A) C₀(Y, A) (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH (k + l)) j)))
    (dm_dcAssocL_iso j) X
  have h2 := li_piFam_isometryTensor (Y := Y) (D := A)
    (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH (k + l)) j))
    ((dcAssocL k l A H Y).toIsometry.embCompacts X) y
  have h3 := dm_emb_comm _ (dcV k l A Hs).toIsometry (dcV k l A H).toIsometry
    (dmModIso A (ExtH l) (isometryTensor A A (dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH k) j))))
    (dm_dcV_iso j) (piFam (dcE' k l H) ((dcAssocL k l A H Y).toIsometry.embCompacts X) y)
  exact (congrArg (dcV k l A Hs).toIsometry.embCompacts
    ((congrArg (fun T : 𝒦[C₀(Y, A)](dcE' k l Hs ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) =>
      piFam (dcE' k l Hs) T y) h1).trans h2)).trans h3

end AlphaIso
section EmbConj

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E₁ E₂ E₃ E₄ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
  [CompleteSpace E₁] [GradedHilbertModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
  [CompleteSpace E₂] [GradedHilbertModule B E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul Bᵐᵒᵖ E₃] [CStarModule Bᵐᵒᵖ E₃]
  [CompleteSpace E₃] [GradedHilbertModule B E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] [SMul Bᵐᵒᵖ E₄] [CStarModule Bᵐᵒᵖ E₄]
  [CompleteSpace E₄] [GradedHilbertModule B E₄]

/-- `U (j K j⋆) U⁻¹ = (U j) K (U j)⋆`. -/
lemma dm_conj_emb (U : EvenUnitary B E₂ E₃) (j : EvenIsometry B E₁ E₂) (K : 𝒦[B](E₁)) :
    U.conj (j.embCompacts K : 𝓛[B](E₂)) = ((U.toIsometry.comp j).embCompacts K : 𝓛[B](E₃)) :=
  (EvenUnitary.embCompacts_toIsometry U _).symm.trans
    (congrArg Subtype.val
      (DFunLike.congr_fun (EvenIsometry.embCompacts_comp U.toIsometry j) K).symm)

/-- Graded commutation can be checked after conjugation by an even unitary. -/
lemma dm_gcw_of_conj (U : EvenUnitary B E₁ E₂) {Y S : 𝓛[B](E₁)}
    (h : GradedCommutesWith (U.conj Y) (U.conj S)) : GradedCommutesWith Y S :=
  (congrArg₂ GradedCommutesWith (EvenUnitary.conj_symm_conj U Y)
    (EvenUnitary.conj_symm_conj U S)).mp (h.map U.symm.conj)

/-- Conjugation by an even unitary is injective. -/
lemma dm_conj_injective (U : EvenUnitary B E₁ E₂) : Function.Injective U.conj := fun a b h =>
  (EvenUnitary.conj_symm_conj U a).symm.trans ((congrArg U.symm.conj h).trans
    (EvenUnitary.conj_symm_conj U b))

end EmbConj

section SumInl0

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {K₁ K₂ : Type*}
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]
variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]

/-- `U₃ (ι₁ ⊗ 1) = ι₁`. -/
lemma dm_sumUnitary_isoT_inl (z : K₁ ⊗ᴴ[B] F) :
    InteriorTensor.sumUnitary (E := K₁) (E' := K₂) (scalarHom B F)
        (isometryTensor B F (EvenIsometry.inl ℂ K₁ K₂) z) =
      EvenIsometry.inl B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.sumUnitary (E := K₁) (E' := K₂) (scalarHom B F)
        (isometryTensor B F (EvenIsometry.inl ℂ K₁ K₂) z))
    (g := fun z => EvenIsometry.inl B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z)
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    (EvenIsometry.continuous _)
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => EvenIsometry.map_add _ u v)
    (fun ξ x => by
      change InteriorTensor.sumUnitary (scalarHom B F)
          (isometryTensor B F (EvenIsometry.inl ℂ K₁ K₂) (tmul B ξ x)) =
        EvenIsometry.inl B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) (tmul B ξ x)
      rw [isometryTensor_tmul, sumUnitary_tmul']
      exact HilbertModules.DirectSum.ext rfl (InteriorTensor.tmul_zero_left _ x)) z

/-- `U₃ (ι₂ ⊗ 1) = ι₂`. -/
lemma dm_sumUnitary_isoT_inr0 (z : K₂ ⊗ᴴ[B] F) :
    InteriorTensor.sumUnitary (E := K₁) (E' := K₂) (scalarHom B F)
        (isometryTensor B F (EvenIsometry.inr ℂ K₁ K₂) z) =
      EvenIsometry.inr B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun z => InteriorTensor.sumUnitary (E := K₁) (E' := K₂) (scalarHom B F)
        (isometryTensor B F (EvenIsometry.inr ℂ K₁ K₂) z))
    (g := fun z => EvenIsometry.inr B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) z)
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    (EvenIsometry.continuous _)
    (fun u v => by simp only [EvenUnitary.map_add, EvenIsometry.map_add])
    (fun u v => EvenIsometry.map_add _ u v)
    (fun ξ x => by
      change InteriorTensor.sumUnitary (scalarHom B F)
          (isometryTensor B F (EvenIsometry.inr ℂ K₁ K₂) (tmul B ξ x)) =
        EvenIsometry.inr B (K₁ ⊗ᴴ[B] F) (K₂ ⊗ᴴ[B] F) (tmul B ξ x)
      rw [isometryTensor_tmul, sumUnitary_tmul']
      exact HilbertModules.DirectSum.ext (InteriorTensor.tmul_zero_left _ x) rfl) z

end SumInl0

section SumCase

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

variable (k l H H') in
/-- `P_E : Λ_{k+l} ⊗ (H ⊕ H') ≅ (Λ_{k+l} ⊗ H) ⊕ (Λ_{k+l} ⊗ H')`. -/
abbrev dmPE : EvenUnitary ℂ (dcE k l (H.sum H')) (dcE k l H ⊕[ℂ] dcE k l H') :=
  tensorSumUnitary' (ExtH (k + l)) (EvenUnitary.refl ℂ (H ⊕[ℂ] H'))

variable (k l A H H' Y) in
/-- `P_F : (Λ_{k+l} ⊗ (H ⊕ H')) ⊗ C_Y ≅ F_H ⊕ F_{H'}`. -/
abbrev dmPF : EvenUnitary C₀(Y, A) (dcF k l A (H.sum H') Y)
    (dcF k l A H Y ⊕[C₀(Y, A)] dcF k l A H' Y) :=
  (InteriorTensor.unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A)) (dmPE k l H H')).trans
    (InteriorTensor.sumUnitary (scalarHom C₀(Y, A) C₀(Y, A)))

variable (k l H H') in
/-- `1 ⊗ ι₁ : Λ_{k+l} ⊗ H → Λ_{k+l} ⊗ (H ⊕ H')`. -/
abbrev dmJE1 : EvenIsometry ℂ (dcE k l H) (dcE k l (H.sum H')) :=
  dmModIso ℂ (ExtH (k + l)) (EvenIsometry.inl ℂ H H')

variable (k l H H') in
/-- `1 ⊗ ι₂ : Λ_{k+l} ⊗ H' → Λ_{k+l} ⊗ (H ⊕ H')`. -/
abbrev dmJE2 : EvenIsometry ℂ (dcE k l H') (dcE k l (H.sum H')) :=
  dmModIso ℂ (ExtH (k + l)) (EvenIsometry.inr ℂ H H')

lemma dm_PF_JF1 (z : dcF k l A H Y) :
    dmPF k l A H H' Y (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE1 k l H H') z) =
      EvenIsometry.inl C₀(Y, A) _ _ z :=
  dm_sumUnitary_isoT _ _ (fun e => dm_tensorSumUnitary'_modIso _ _ (fun _ => rfl) e) z

lemma dm_PF_JF2 (z : dcF k l A H' Y) :
    dmPF k l A H H' Y (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE2 k l H H') z) =
      EvenIsometry.inr C₀(Y, A) _ _ z :=
  dm_sumUnitary_isoT_inr _ _ (fun e => dm_tensorSumUnitary'_modIso_inr _ _ (fun _ => rfl) e) z

/-- `P_F ((X ⊗ 1) ⊗ 1) P_F⁻¹ = ((X ⊗ 1) ⊗ 1) ⊕ ((X ⊗ 1) ⊗ 1)`. -/
lemma dm_PF_conj_dcRho (X : 𝓛[ℂ](ExtH (k + l))) :
    (dmPF k l A H H' Y).conj (dcRho k l A (H.sum H') Y X) =
      blockDiagHom C₀(Y, A) (dcF k l A H Y) (dcF k l A H' Y)
        (dcRho k l A H Y X, dcRho k l A H' Y X) :=
  (EvenUnitary.conj_trans _ _ _).trans ((congrArg
    (InteriorTensor.sumUnitary (E := dcE k l H) (E' := dcE k l H')
      (scalarHom C₀(Y, A) C₀(Y, A))).conj
    ((unitaryTensor_conj_tensorOne C₀(Y, A) _ _).trans
      (congrArg _ (tensorSumUnitary'_conj_tensorOne _ X)))).trans
    ((EvenUnitary.conj_eq_iff _).2 fun u => InteriorTensor.sumUnitary_tensorOne _ _ _ u))

end SumCase
/-- An element of `𝒦^K_{m,A}` as a compact operator. -/
abbrev dmCK {K : GHilb ℂ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] {m : ℕ} (Z : (cliffCompacts K A m).Carrier) :
    𝒦[A](ExtH m ⊗ᴴ[A] (K ⊗ᴴ[A] A)) :=
  GradedSubalgebra.infIdealToIdeal (cliffCommutant A (K ⊗ᴴ[A] A) m)
    𝒦[A](ExtH m ⊗ᴴ[A] (K ⊗ᴴ[A] A)) Z

section SumCase2

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- `𝖺⁻¹ J⁻¹ ι₁ = ((1 ⊗ ι₁) ⊗ 1) 𝖺⁻¹` on `Λ_{k+l} ⊗ (H ⊗ A)`. -/
lemma dm_coeffVal_square1 (u : ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :
    (dcAssoc k l A (H.sum H')).symm ((cliffSumUnitary H H' A (k + l)).symm
      (EvenIsometry.inl A _ (ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A)) u)) =
      isometryTensor A A (dmJE1 k l H H') ((dcAssoc k l A H).symm u) := by
  have h : cliffSumUnitary H H' A (k + l) (dmModIso A (ExtH (k + l))
      (isometryTensor A A (EvenIsometry.inl ℂ H H')) u) =
      EvenIsometry.inl A _ (ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A)) u :=
    dm_tensorSumUnitary'_modIso _ _ (fun e => dm_sumUnitary_isoT_inl e) u
  exact (congrArg (fun v => (dcAssoc k l A (H.sum H')).symm v)
    ((congrArg (cliffSumUnitary H H' A (k + l)).symm h.symm).trans
      (EvenUnitary.symm_apply_apply _ _))).trans (dm_dcAssoc_symm_iso _ u)

/-- `𝖺⁻¹ J⁻¹ ι₂ = ((1 ⊗ ι₂) ⊗ 1) 𝖺⁻¹` on `Λ_{k+l} ⊗ (H' ⊗ A)`. -/
lemma dm_coeffVal_square2 (u : ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A)) :
    (dcAssoc k l A (H.sum H')).symm ((cliffSumUnitary H H' A (k + l)).symm
      (EvenIsometry.inr A (ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) _ u)) =
      isometryTensor A A (dmJE2 k l H H') ((dcAssoc k l A H').symm u) := by
  have h : cliffSumUnitary H H' A (k + l) (dmModIso A (ExtH (k + l))
      (isometryTensor A A (EvenIsometry.inr ℂ H H')) u) =
      EvenIsometry.inr A (ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) _ u :=
    dm_tensorSumUnitary'_modIso_inr _ _ (fun e => dm_sumUnitary_isoT_inr0 e) u
  exact (congrArg (fun v => (dcAssoc k l A (H.sum H')).symm v)
    ((congrArg (cliffSumUnitary H H' A (k + l)).symm h.symm).trans
      (EvenUnitary.symm_apply_apply _ _))).trans (dm_dcAssoc_symm_iso _ u)

/-- `𝖺⁻¹ (Z ⊕ Z') 𝖺 = (ι₁ ⊗ 1) 𝖺⁻¹ Z 𝖺 (ι₁ ⊗ 1)⋆ + (ι₂ ⊗ 1) 𝖺⁻¹ Z' 𝖺 (ι₂ ⊗ 1)⋆`. -/
theorem dm_coeffVal_sum (Z : (cliffCompacts H A (k + l)).Carrier)
    (Z' : (cliffCompacts H' A (k + l)).Carrier) :
    coeffVal k l A (H.sum H') (cliffSumHom H H' A (k + l) (Z, Z')) =
      (isometryTensor A A (dmJE1 k l H H')).embCompacts (coeffVal k l A H Z) +
        (isometryTensor A A (dmJE2 k l H H')).embCompacts (coeffVal k l A H' Z') := by
  have hb : ((cliffCompacts H A (k + l)).incl Z).blockDiag ((cliffCompacts H' A (k + l)).incl Z') =
      ((EvenIsometry.inl A _ (ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A))).embCompacts (dmCK Z) :
        𝓛[A](_)) +
        ((EvenIsometry.inr A (ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) _).embCompacts (dmCK Z') :
          𝓛[A](_)) :=
    (blockDiagHom_eq_add _ _).trans (congrArg₂ (· + ·)
      (EvenIsometry.embCompacts_eq_of_isEmb
        (EvenIsometry.isEmb_inl (F := ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A))
          ((cliffCompacts H A (k + l)).incl Z))).symm
      (EvenIsometry.embCompacts_eq_of_isEmb
        (EvenIsometry.isEmb_inr (E := ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A))
          ((cliffCompacts H' A (k + l)).incl Z'))).symm)
  have e1 : ((dcAssoc k l A (H.sum H')).symm.toIsometry.comp
      ((cliffSumUnitary H H' A (k + l)).symm.toIsometry.comp
        (EvenIsometry.inl A _ (ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A))))) =
      (isometryTensor A A (dmJE1 k l H H')).comp (dcAssoc k l A H).symm.toIsometry :=
    EvenIsometry.ext fun u => ((EvenIsometry.comp_apply _ _ u).trans
      ((congrArg _ (EvenIsometry.comp_apply _ _ u)).trans (dm_coeffVal_square1 u))).trans
      (EvenIsometry.comp_apply _ _ u).symm
  have e2 : ((dcAssoc k l A (H.sum H')).symm.toIsometry.comp
      ((cliffSumUnitary H H' A (k + l)).symm.toIsometry.comp
        (EvenIsometry.inr A (ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) _))) =
      (isometryTensor A A (dmJE2 k l H H')).comp (dcAssoc k l A H').symm.toIsometry :=
    EvenIsometry.ext fun u => ((EvenIsometry.comp_apply _ _ u).trans
      ((congrArg _ (EvenIsometry.comp_apply _ _ u)).trans (dm_coeffVal_square2 u))).trans
      (EvenIsometry.comp_apply _ _ u).symm
  have hW : (dcAssoc k l A H).symm.toIsometry.embCompacts (dmCK Z) = coeffVal k l A H Z :=
    Subtype.ext ((EvenUnitary.embCompacts_toIsometry _ _).trans (coe_coeffVal Z).symm)
  have hW' : (dcAssoc k l A H').symm.toIsometry.embCompacts (dmCK Z') = coeffVal k l A H' Z' :=
    Subtype.ext ((EvenUnitary.embCompacts_toIsometry _ _).trans (coe_coeffVal Z').symm)
  refine Subtype.ext ((coe_coeffVal _).trans ?_)
  refine (congrArg (dcAssoc k l A (H.sum H')).symm.conj (incl_cliffSumHom (Z, Z'))).trans ?_
  refine (congrArg (fun T => (dcAssoc k l A (H.sum H')).symm.conj
    ((cliffSumUnitary H H' A (k + l)).symm.conj T)) hb).trans ?_
  have h1 : (dcAssoc k l A (H.sum H')).symm.conj ((cliffSumUnitary H H' A (k + l)).symm.conj
      ((EvenIsometry.inl A _ (ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A))).embCompacts (dmCK Z) :
        𝓛[A](_))) =
      ((isometryTensor A A (dmJE1 k l H H')).embCompacts (coeffVal k l A H Z) :
        𝓛[A](dcE k l (H.sum H') ⊗ᴴ[A] A)) :=
    (congrArg (dcAssoc k l A (H.sum H')).symm.conj (dm_conj_emb _ _ (dmCK Z))).trans
      ((dm_conj_emb _ _ (dmCK Z)).trans ((congrArg (fun j : EvenIsometry A
          (ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (dcE k l (H.sum H') ⊗ᴴ[A] A) =>
            (j.embCompacts (dmCK Z) : 𝓛[A](dcE k l (H.sum H') ⊗ᴴ[A] A))) e1).trans
        (congrArg Subtype.val ((DFunLike.congr_fun (EvenIsometry.embCompacts_comp _ _)
          (dmCK Z)).trans (congrArg (isometryTensor A A (dmJE1 k l H H')).embCompacts hW)))))
  have h2 : (dcAssoc k l A (H.sum H')).symm.conj ((cliffSumUnitary H H' A (k + l)).symm.conj
      ((EvenIsometry.inr A (ExtH (k + l) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) _).embCompacts (dmCK Z') :
        𝓛[A](_))) =
      ((isometryTensor A A (dmJE2 k l H H')).embCompacts (coeffVal k l A H' Z') :
        𝓛[A](dcE k l (H.sum H') ⊗ᴴ[A] A)) :=
    (congrArg (dcAssoc k l A (H.sum H')).symm.conj (dm_conj_emb _ _ (dmCK Z'))).trans
      ((dm_conj_emb _ _ (dmCK Z')).trans ((congrArg (fun j : EvenIsometry A
          (ExtH (k + l) ⊗ᴴ[A] (H' ⊗ᴴ[A] A)) (dcE k l (H.sum H') ⊗ᴴ[A] A) =>
            (j.embCompacts (dmCK Z') : 𝓛[A](dcE k l (H.sum H') ⊗ᴴ[A] A))) e2).trans
        (congrArg Subtype.val ((DFunLike.congr_fun (EvenIsometry.embCompacts_comp _ _)
          (dmCK Z')).trans (congrArg (isometryTensor A A (dmJE2 k l H H')).embCompacts hW')))))
  exact (congrArg (dcAssoc k l A (H.sum H')).symm.conj (map_add _ _ _)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) h1 h2))

end SumCase2
section SumCase3

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- The coefficient form of a direct-sum datum, `Π_E⁻¹` of the values. -/
theorem dm_piFamInv_sum (D : CliffDatum k l A H Y) (D' : CliffDatum k l A H' Y)
    (Ds : CliffDatum k l A (H.sum H') Y)
    (hDs : ∀ f p, Ds f p = cliffSumHom H H' A (k + l) (D f p, D' f p)) (f : 𝒮) (x : Rk k) :
    piFamInv (dcE k l (H.sum H')) (C0.map (coeffVal k l A (H.sum H')) (C0curry (Ds f) x)) =
      (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE1 k l H H')).embCompacts
          (piFamInv (dcE k l H) (C0.map (coeffVal k l A H) (C0curry (D f) x))) +
        (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE2 k l H H')).embCompacts
          (piFamInv (dcE k l H') (C0.map (coeffVal k l A H') (C0curry (D' f) x))) := by
  refine piFam_injective (K := dcE k l (H.sum H')) (ZeroAtInftyContinuousMap.ext fun y => ?_)
  refine (DFunLike.congr_fun (piFam_piFamInv _) y).trans ?_
  refine Eq.trans ?_ (DFunLike.congr_fun (map_add (piFam (Y := Y) (D := A)
    (dcE k l (H.sum H'))) _ _) y).symm
  refine ((congrArg (coeffVal k l A (H.sum H')) (hDs f (x, y))).trans
    (dm_coeffVal_sum _ _)).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (congrArg (isometryTensor A A (dmJE1 k l H H')).embCompacts
      (piFam_coeffForm_apply D f x y).symm).trans
      (li_piFam_isometryTensor (dmJE1 k l H H') _ y).symm
  · exact (congrArg (isometryTensor A A (dmJE2 k l H H')).embCompacts
      (piFam_coeffForm_apply D' f x y).symm).trans
      (li_piFam_isometryTensor (dmJE2 k l H H') _ y).symm

end SumCase3
section SumCase4

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- `P_F (Ψ ⊕ Ψ')^♮ P_F⁻¹ = Ψ^♮ ⊕ Ψ'^♮`. -/
theorem dm_PF_conj_coeffForm (D : CliffDatum k l A H Y) (D' : CliffDatum k l A H' Y)
    (Ds : CliffDatum k l A (H.sum H') Y)
    (hDs : ∀ f p, Ds f p = cliffSumHom H H' A (k + l) (D f p, D' f p)) (f : 𝒮) (x : Rk k) :
    (dmPF k l A H H' Y).conj (coeffForm Ds f x) =
      blockDiagHom C₀(Y, A) (dcF k l A H Y) (dcF k l A H' Y)
        (coeffForm D f x, coeffForm D' f x) := by
  have e1 : (dmPF k l A H H' Y).toIsometry.comp
      (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE1 k l H H')) =
      EvenIsometry.inl C₀(Y, A) (dcF k l A H Y) (dcF k l A H' Y) :=
    EvenIsometry.ext fun z => (EvenIsometry.comp_apply _ _ z).trans (dm_PF_JF1 z)
  have e2 : (dmPF k l A H H' Y).toIsometry.comp
      (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE2 k l H H')) =
      EvenIsometry.inr C₀(Y, A) (dcF k l A H Y) (dcF k l A H' Y) :=
    EvenIsometry.ext fun z => (EvenIsometry.comp_apply _ _ z).trans (dm_PF_JF2 z)
  refine (congrArg (fun T : 𝒦[C₀(Y, A)](dcF k l A (H.sum H') Y) =>
    (dmPF k l A H H' Y).conj (T : 𝓛[C₀(Y, A)](dcF k l A (H.sum H') Y)))
    (dm_piFamInv_sum D D' Ds hDs f x)).trans ?_
  refine (map_add _ _ _).trans ?_
  refine Eq.trans ?_ (blockDiagHom_eq_add _ _).symm
  refine congrArg₂ (· + ·) ((dm_conj_emb _ _ _).trans ?_) ((dm_conj_emb _ _ _).trans ?_)
  · exact (congrArg (fun j : EvenIsometry C₀(Y, A) (dcF k l A H Y)
        (dcF k l A H Y ⊕[C₀(Y, A)] dcF k l A H' Y) => (j.embCompacts
          (piFamInv (dcE k l H) (C0.map (coeffVal k l A H) (C0curry (D f) x))) :
            𝓛[C₀(Y, A)](dcF k l A H Y ⊕[C₀(Y, A)] dcF k l A H' Y))) e1).trans
      (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inl _))
  · exact (congrArg (fun j : EvenIsometry C₀(Y, A) (dcF k l A H' Y)
        (dcF k l A H Y ⊕[C₀(Y, A)] dcF k l A H' Y) => (j.embCompacts
          (piFamInv (dcE k l H') (C0.map (coeffVal k l A H') (C0curry (D' f) x))) :
            𝓛[C₀(Y, A)](dcF k l A H Y ⊕[C₀(Y, A)] dcF k l A H' Y))) e2).trans
      (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inr _))

/-- `P_F δ_{H ⊕ H'} P_F⁻¹ = δ_H ⊕ δ_{H'}`. -/
lemma dm_diracSystem_sum :
    (diracSystem k l A (H.sum H') Y).map (dmPF k l A H H' Y).conj (EvenUnitary.conj_one' _) =
      (diracSystem k l A H Y).sum (diracSystem k l A H' Y) :=
  dm_cliffordSystem_ext fun j => dm_PF_conj_dcRho (dcCliff k l j)

variable (k l A H H' Y) in
/-- `Γ = U₃ ∘ (1 ⊗ P_F) : L²(ℝᵏ) ⊗ F_{H ⊕ H'} ≅ (L²(ℝᵏ) ⊗ F_H) ⊕ (L²(ℝᵏ) ⊗ F_{H'})`. -/
abbrev dmGam : EvenUnitary C₀(Y, A) (L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)
    (L2F C₀(Y, A) (dcF k l A H Y) k ⊕[C₀(Y, A)] L2F C₀(Y, A) (dcF k l A H' Y) k) :=
  (ampU k (dmPF k l A H H' Y)).trans (sumU k (dcF k l A H Y) (dcF k l A H' Y))

variable (k l A H H' Y) in
/-- `1 ⊗ ((1 ⊗ ι₁) ⊗ 1)` on `L²(ℝᵏ) ⊗ F_H`. -/
abbrev dmJL1 : EvenIsometry C₀(Y, A) (L2F C₀(Y, A) (dcF k l A H Y) k)
    (L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k) :=
  dmModIso C₀(Y, A) (L2H k) (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE1 k l H H'))

variable (k l A H H' Y) in
/-- `1 ⊗ ((1 ⊗ ι₂) ⊗ 1)` on `L²(ℝᵏ) ⊗ F_{H'}`. -/
abbrev dmJL2 : EvenIsometry C₀(Y, A) (L2F C₀(Y, A) (dcF k l A H' Y) k)
    (L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k) :=
  dmModIso C₀(Y, A) (L2H k) (isometryTensor C₀(Y, A) C₀(Y, A) (dmJE2 k l H H'))

lemma dm_Gam_JL1 :
    (dmGam k l A H H' Y).toIsometry.comp (dmJL1 k l A H H' Y) =
      EvenIsometry.inl C₀(Y, A) _ (L2F C₀(Y, A) (dcF k l A H' Y) k) :=
  EvenIsometry.ext fun z => (EvenIsometry.comp_apply _ _ z).trans
    (dm_tensorSumUnitary'_modIso (K := L2H k) (dmPF k l A H H' Y) _ dm_PF_JF1 z)

lemma dm_Gam_JL2 :
    (dmGam k l A H H' Y).toIsometry.comp (dmJL2 k l A H H' Y) =
      EvenIsometry.inr C₀(Y, A) (L2F C₀(Y, A) (dcF k l A H Y) k) _ :=
  EvenIsometry.ext fun z => (EvenIsometry.comp_apply _ _ z).trans
    (dm_tensorSumUnitary'_modIso_inr (K := L2H k) (dmPF k l A H H' Y) _ dm_PF_JF2 z)

lemma dm_Gam_conj_idT (j : Fin l) :
    (dmGam k l A H H' Y).conj (idT (k := k) (gOp k l A (H.sum H') Y j)) =
      blockDiagHom C₀(Y, A) (L2F C₀(Y, A) (dcF k l A H Y) k) (L2F C₀(Y, A) (dcF k l A H' Y) k)
        (idT (gOp k l A H Y j), idT (gOp k l A H' Y j)) :=
  (EvenUnitary.conj_trans _ _ _).trans ((congrArg (sumU k (dcF k l A H Y) (dcF k l A H' Y)).conj
    ((ampU_conj_idT _ _).trans (congrArg idT (dm_PF_conj_dcRho _)))).trans (sumU_conj_idT _ _))

end SumCase4
section SumCase5

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

lemma dm_Gam_conj_JL1 (X : (dcKG k l A H Y).Carrier) :
    (dmGam k l A H H' Y).conj (((dmJL1 k l A H H' Y).embCompacts
      (dcKGToCompacts k l A H Y X) : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) =
      blockDiagHom C₀(Y, A) _ (L2F C₀(Y, A) (dcF k l A H' Y) k) ((dcKG k l A H Y).incl X, 0) :=
  (dm_conj_emb _ _ _).trans ((congrArg (fun j : EvenIsometry C₀(Y, A)
    (L2F C₀(Y, A) (dcF k l A H Y) k)
    (L2F C₀(Y, A) (dcF k l A H Y) k ⊕[C₀(Y, A)] L2F C₀(Y, A) (dcF k l A H' Y) k) =>
      (j.embCompacts (dcKGToCompacts k l A H Y X) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k ⊕[C₀(Y, A)] L2F C₀(Y, A) (dcF k l A H' Y) k)))
    dm_Gam_JL1).trans (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inl _)))

lemma dm_Gam_conj_JL2 (X : (dcKG k l A H' Y).Carrier) :
    (dmGam k l A H H' Y).conj (((dmJL2 k l A H H' Y).embCompacts
      (dcKGToCompacts k l A H' Y X) : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) =
      blockDiagHom C₀(Y, A) (L2F C₀(Y, A) (dcF k l A H Y) k) _ (0, (dcKG k l A H' Y).incl X) :=
  (dm_conj_emb _ _ _).trans ((congrArg (fun j : EvenIsometry C₀(Y, A)
    (L2F C₀(Y, A) (dcF k l A H' Y) k)
    (L2F C₀(Y, A) (dcF k l A H Y) k ⊕[C₀(Y, A)] L2F C₀(Y, A) (dcF k l A H' Y) k) =>
      (j.embCompacts (dcKGToCompacts k l A H' Y X) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k ⊕[C₀(Y, A)] L2F C₀(Y, A) (dcF k l A H' Y) k)))
    dm_Gam_JL2).trans (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inr _)))

lemma dm_JL1_mem (X : (dcKG k l A H Y).Carrier) :
    (((dmJL1 k l A H H' Y).embCompacts (dcKGToCompacts k l A H Y X) :
      𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) ∈ dcKG k l A (H.sum H') Y := by
  have hX := mem_compactCommutant.1 X.2
  have key : ∀ j, GradedCommutesWith (((dmJL1 k l A H H' Y).embCompacts
      (dcKGToCompacts k l A H Y X) : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k))
      (idT (k := k) (gOp k l A (H.sum H') Y j)) := fun j =>
    dm_gcw_of_conj (dmGam k l A H H' Y) ((congrArg₂ GradedCommutesWith (dm_Gam_conj_JL1 X)
      (dm_Gam_conj_idT j)).mpr ((dm_gradedCommutesWith_prod (hX.1 _ ⟨j, Or.inl rfl⟩)
        (dm_gradedCommutesWith_zero _)).map (blockDiagHom C₀(Y, A) _ _)))
  refine mem_compactCommutant.2 ⟨fun S hS => ?_, (EvenIsometry.embCompacts _ _).2⟩
  obtain ⟨j, rfl | rfl⟩ := hS
  · exact key j
  · exact (congrArg (GradedCommutesWith _) (idT_neg _)).mpr (key j).neg_right

lemma dm_JL2_mem (X : (dcKG k l A H' Y).Carrier) :
    (((dmJL2 k l A H H' Y).embCompacts (dcKGToCompacts k l A H' Y X) :
      𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) ∈ dcKG k l A (H.sum H') Y := by
  have hX := mem_compactCommutant.1 X.2
  have key : ∀ j, GradedCommutesWith (((dmJL2 k l A H H' Y).embCompacts
      (dcKGToCompacts k l A H' Y X) : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)) :
        𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k))
      (idT (k := k) (gOp k l A (H.sum H') Y j)) := fun j =>
    dm_gcw_of_conj (dmGam k l A H H' Y) ((congrArg₂ GradedCommutesWith (dm_Gam_conj_JL2 X)
      (dm_Gam_conj_idT j)).mpr ((dm_gradedCommutesWith_prod (dm_gradedCommutesWith_zero _)
        (hX.1 _ ⟨j, Or.inl rfl⟩)).map (blockDiagHom C₀(Y, A) _ _)))
  refine mem_compactCommutant.2 ⟨fun S hS => ?_, (EvenIsometry.embCompacts _ _).2⟩
  obtain ⟨j, rfl | rfl⟩ := hS
  · exact key j
  · exact (congrArg (GradedCommutesWith _) (idT_neg _)).mpr (key j).neg_right

variable (k l A H H' Y) in
/-- `X ↦ (1 ⊗ ((1 ⊗ ι₁) ⊗ 1)) X (…)⋆`, `K^G_H → K^G_{H ⊕ H'}`. -/
def dmPhi1 : (dcKG k l A H Y).Carrier →⋆ᵍ (dcKG k l A (H.sum H') Y).Carrier :=
  (dcKG k l A (H.sum H') Y).lift
    ((𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)).incl.comp
      ((dmJL1 k l A H H' Y).embCompacts.comp (dcKGToCompacts k l A H Y))) dm_JL1_mem

variable (k l A H H' Y) in
/-- `X ↦ (1 ⊗ ((1 ⊗ ι₂) ⊗ 1)) X (…)⋆`, `K^G_{H'} → K^G_{H ⊕ H'}`. -/
def dmPhi2 : (dcKG k l A H' Y).Carrier →⋆ᵍ (dcKG k l A (H.sum H') Y).Carrier :=
  (dcKG k l A (H.sum H') Y).lift
    ((𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A (H.sum H') Y) k)).incl.comp
      ((dmJL2 k l A H H' Y).embCompacts.comp (dcKGToCompacts k l A H' Y))) dm_JL2_mem

end SumCase5
section SumCase6

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

set_option maxHeartbeats 400000 in
-- a long chain of identities in `𝔄` of operators on the big module types
/-- Vault `clifford_dirac_map_well_defined_proof` ("Sums", via `dirac_class_properties`, item 4):
`σ^{(Ψ ⊕ Ψ')^♮} = 𝔄(φ₁) σ^{Ψ^♮} + 𝔄(φ₂) σ^{Ψ'^♮}` in `𝔄(K^G_{H ⊕ H'})`. -/
theorem dm_diracSumKG_sum (D : CliffDatum k l A H Y) (D' : CliffDatum k l A H' Y)
    (Ds : CliffDatum k l A (H.sum H') Y)
    (hDs : ∀ f p, Ds f p = cliffSumHom H H' A (k + l) (D f p, D' f p)) (f : 𝒮) :
    diracSumKG Ds f = AsymptoticAlgebra.map (dmPhi1 k l A H H' Y) (diracSumKG D f) +
      AsymptoticAlgebra.map (dmPhi2 k l A H H' Y) (diracSumKG D' f) := by
  have hinj : Function.Injective ((dmGam k l A H H' Y).conj.comp
      (dcKG k l A (H.sum H') Y).incl) :=
    (dm_conj_injective _).comp GradedSubalgebra.incl_injective
  refine AsymptoticAlgebra.map_injective _ hinj ?_
  have hcs := sumC0_mem_commutant (diracSystem k l A H Y) (diracSystem k l A H' Y)
    (coeffForm_mem_commutant D) (coeffForm_mem_commutant D')
  have hΨ : (C0.map (dmPF k l A H H' Y).conj).comp (coeffForm Ds) =
      sumC0 (coeffForm D) (coeffForm D') :=
    GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x =>
      dm_PF_conj_coeffForm D D' Ds hDs f x
  have hδ : (diracSystem k l A (H.sum H') Y).map (dmPF k l A H H' Y).conj
      (EvenUnitary.conj_one' _) = (diracSystem k l A H Y).sum (diracSystem k l A H' Y) :=
    dm_diracSystem_sum
  have key1 : (AsymptoticAlgebra.map (ampU k (dmPF k l A H H' Y)).conj).comp
      ((diracSystem k l A (H.sum H') Y).diracSum (coeffForm Ds) (coeffForm_mem_commutant Ds)) =
      ((diracSystem k l A H Y).sum (diracSystem k l A H' Y)).diracSum
        (sumC0 (coeffForm D) (coeffForm D')) hcs :=
    (map_ampU_conj_comp_diracSum _ _ _ _ fun f x =>
      conj_comp_mem_commutant _ _ (coeffForm_mem_commutant Ds) f x).trans
      (dm_diracSum_congr hδ hΨ _ _)
  have key2 := map_sumU_conj_comp_diracSum (diracSystem k l A H Y) (diracSystem k l A H' Y)
    (coeffForm_mem_commutant D) (coeffForm_mem_commutant D') hcs
  have hG : (dmGam k l A H H' Y).conj =
      (sumU (C := C₀(Y, A)) k (dcF k l A H Y) (dcF k l A H' Y)).conj.comp
      (ampU k (dmPF k l A H H' Y)).conj := GradedHom.ext fun T => EvenUnitary.conj_trans _ _ T
  have hL : AsymptoticAlgebra.map ((dmGam k l A H H' Y).conj.comp
      (dcKG k l A (H.sum H') Y).incl) (diracSumKG Ds f) =
      AsymptoticAlgebra.map (inlHom C₀(Y, A) _ _)
        ((diracSystem k l A H Y).diracSum (coeffForm D) (coeffForm_mem_commutant D) f) +
      AsymptoticAlgebra.map (inrHom C₀(Y, A) _ _)
        ((diracSystem k l A H' Y).diracSum (coeffForm D') (coeffForm_mem_commutant D') f) := by
    refine (AsymptoticAlgebra.map_map _ _ _).symm.trans ?_
    refine (congrArg (AsymptoticAlgebra.map (dmGam k l A H H' Y).conj)
      (DFunLike.congr_fun (map_incl_comp_diracSumKG Ds) f)).trans ?_
    refine (congrArg (fun r => AsymptoticAlgebra.map r
      ((diracSystem k l A (H.sum H') Y).diracSum (coeffForm Ds) (coeffForm_mem_commutant Ds) f))
      hG).trans ?_
    refine (AsymptoticAlgebra.map_map _ _ _).symm.trans ?_
    refine (congrArg (AsymptoticAlgebra.map
      (sumU (C := C₀(Y, A)) k (dcF k l A H Y) (dcF k l A H' Y)).conj)
      (DFunLike.congr_fun key1 f)).trans ?_
    refine (DFunLike.congr_fun key2 f).trans ((map_blockDiagHom_eq _).trans ?_)
    exact congrArg₂ (· + ·)
      (congrArg _ (DFunLike.congr_fun (fst_comp_diracSumPair _ _ _ _) f))
      (congrArg _ (DFunLike.congr_fun (snd_comp_diracSumPair _ _ _ _) f))
  have h1 : (dmGam k l A H H' Y).conj.comp ((dcKG k l A (H.sum H') Y).incl.comp
      (dmPhi1 k l A H H' Y)) = (inlHom C₀(Y, A) _ _).comp (dcKG k l A H Y).incl :=
    GradedHom.ext fun X => dm_Gam_conj_JL1 X
  have h2 : (dmGam k l A H H' Y).conj.comp ((dcKG k l A (H.sum H') Y).incl.comp
      (dmPhi2 k l A H H' Y)) = (inrHom C₀(Y, A) _ _).comp (dcKG k l A H' Y).incl :=
    GradedHom.ext fun X => dm_Gam_conj_JL2 X
  refine hL.trans (Eq.trans ?_ (map_add _ _ _).symm)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Eq.trans ?_ (AsymptoticAlgebra.map_map _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun r => AsymptoticAlgebra.map r (diracSumKG D f)) h1).symm
    refine Eq.trans ?_ (AsymptoticAlgebra.map_map _ _ _)
    exact congrArg _ (DFunLike.congr_fun (map_incl_comp_diracSumKG D) f).symm
  · refine Eq.trans ?_ (AsymptoticAlgebra.map_map _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun r => AsymptoticAlgebra.map r (diracSumKG D' f)) h2).symm
    refine Eq.trans ?_ (AsymptoticAlgebra.map_map _ _ _)
    exact congrArg _ (DFunLike.congr_fun (map_incl_comp_diracSumKG D') f).symm

end SumCase6
/-- The hom-level identity behind `dm_cayleyClass_sum`: transported by `T`, `βs ∘ σs` is the
orthogonal sum of `β ∘ σ` and `β' ∘ σ'`. -/
theorem dm_map_embCompacts_sum {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] {G G' Gs : GHilb B} {D D' Ds : Type*}
    [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D'] [Grading D']
    [NonUnitalCStarAlgebra Ds] [Grading Ds]
    (σ : 𝒮 →⋆ᵍ 𝔄 D) (σ' : 𝒮 →⋆ᵍ 𝔄 D') (σs : 𝒮 →⋆ᵍ 𝔄 Ds) (β : D →⋆ᵍ 𝒦[B](G))
    (β' : D' →⋆ᵍ 𝒦[B](G')) (βs : Ds →⋆ᵍ 𝒦[B](Gs)) (φ₁ : D →⋆ᵍ Ds) (φ₂ : D' →⋆ᵍ Ds)
    (T : EvenUnitary B Gs (G.sum G'))
    (hσ : ∀ f, σs f = AsymptoticAlgebra.map φ₁ (σ f) + AsymptoticAlgebra.map φ₂ (σ' f))
    (h₁ : ∀ X, T.toIsometry.embCompacts (βs (φ₁ X)) =
      (EvenIsometry.inl B G G').embCompacts (β X))
    (h₂ : ∀ X, T.toIsometry.embCompacts (βs (φ₂ X)) =
      (EvenIsometry.inr B G G').embCompacts (β' X)) (f : 𝒮) :
    AsymptoticAlgebra.map T.toIsometry.embCompacts (AsymptoticAlgebra.map βs (σs f)) =
      AsymptoticAlgebra.map (EvenIsometry.inl B G G').embCompacts (AsymptoticAlgebra.map β (σ f)) +
        AsymptoticAlgebra.map (EvenIsometry.inr B G G').embCompacts
          (AsymptoticAlgebra.map β' (σ' f)) := by
  have e₁ : T.toIsometry.embCompacts.comp (βs.comp φ₁) =
      (EvenIsometry.inl B G G').embCompacts.comp β := GradedHom.ext h₁
  have e₂ : T.toIsometry.embCompacts.comp (βs.comp φ₂) =
      (EvenIsometry.inr B G G').embCompacts.comp β' := GradedHom.ext h₂
  have q₁ : AsymptoticAlgebra.map T.toIsometry.embCompacts
      (AsymptoticAlgebra.map βs (AsymptoticAlgebra.map φ₁ (σ f))) =
      AsymptoticAlgebra.map (EvenIsometry.inl B G G').embCompacts (AsymptoticAlgebra.map β (σ f)) :=
    (congrArg (AsymptoticAlgebra.map T.toIsometry.embCompacts)
      (AsymptoticAlgebra.map_map βs φ₁ _)).trans ((AsymptoticAlgebra.map_map _ _ _).trans
        ((congrArg (fun r => AsymptoticAlgebra.map r (σ f)) e₁).trans
          (AsymptoticAlgebra.map_map _ _ _).symm))
  have q₂ : AsymptoticAlgebra.map T.toIsometry.embCompacts
      (AsymptoticAlgebra.map βs (AsymptoticAlgebra.map φ₂ (σ' f))) =
      AsymptoticAlgebra.map (EvenIsometry.inr B G G').embCompacts
        (AsymptoticAlgebra.map β' (σ' f)) :=
    (congrArg (AsymptoticAlgebra.map T.toIsometry.embCompacts)
      (AsymptoticAlgebra.map_map βs φ₂ _)).trans ((AsymptoticAlgebra.map_map _ _ _).trans
        ((congrArg (fun r => AsymptoticAlgebra.map r (σ' f)) e₂).trans
          (AsymptoticAlgebra.map_map _ _ _).symm))
  exact (congrArg (fun z => AsymptoticAlgebra.map T.toIsometry.embCompacts
    (AsymptoticAlgebra.map βs z)) (hσ f)).trans
    ((congrArg (AsymptoticAlgebra.map T.toIsometry.embCompacts) (map_add _ _ _)).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) q₁ q₂)))

/-- Additivity of Cayley classes along orthogonal transports (abstract form of the sum step). -/
theorem dm_cayleyClass_sum {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] {G G' Gs : GHilb B} {D D' Ds : Type*}
    [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D'] [Grading D']
    [NonUnitalCStarAlgebra Ds] [Grading Ds]
    (σ : 𝒮 →⋆ᵍ 𝔄 D) (σ' : 𝒮 →⋆ᵍ 𝔄 D') (σs : 𝒮 →⋆ᵍ 𝔄 Ds) (β : D →⋆ᵍ 𝒦[B](G))
    (β' : D' →⋆ᵍ 𝒦[B](G')) (βs : Ds →⋆ᵍ 𝒦[B](Gs)) (φ₁ : D →⋆ᵍ Ds) (φ₂ : D' →⋆ᵍ Ds)
    (T : EvenUnitary B Gs (G.sum G'))
    (hσ : ∀ f, σs f = AsymptoticAlgebra.map φ₁ (σ f) + AsymptoticAlgebra.map φ₂ (σ' f))
    (h₁ : ∀ X, T.toIsometry.embCompacts (βs (φ₁ X)) =
      (EvenIsometry.inl B G G').embCompacts (β X))
    (h₂ : ∀ X, T.toIsometry.embCompacts (βs (φ₂ X)) =
      (EvenIsometry.inr B G G').embCompacts (β' X)) :
    cayleyClass Gs ((AsymptoticAlgebra.map βs).comp σs) =
      cayleyClass G ((AsymptoticAlgebra.map β).comp σ) +
        cayleyClass G' ((AsymptoticAlgebra.map β').comp σ') :=
  (cayleyClass_embCompacts T.toIsometry _).symm.trans (cayleyClass_add _ _ _
    (dm_map_embCompacts_sum σ σ' σs β β' βs φ₁ φ₂ T hσ h₁ h₂))

section SumCase7

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H H' : GHilb ℂ}

variable (k H H') in
/-- `s : L²(ℝᵏ) ⊗ (Λ_k ⊗ (H ⊕ H')) ≅ H'_H ⊕ H'_{H'}`. -/
abbrev dmS : EvenUnitary ℂ (dcH' k (H.sum H')) (dcH' k H ⊕[ℂ] dcH' k H') :=
  tensorSumUnitary' (L2H k) (tensorSumUnitary' (ExtH k) (EvenUnitary.refl ℂ (H ⊕[ℂ] H')))

variable (k H H') in
/-- `1 ⊗ (1 ⊗ ι₁) : H'_H → H'_{H ⊕ H'}`. -/
abbrev dmJH1 : EvenIsometry ℂ (dcH' k H) (dcH' k (H.sum H')) :=
  dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH k) (EvenIsometry.inl ℂ H H'))

variable (k H H') in
/-- `1 ⊗ (1 ⊗ ι₂) : H'_{H'} → H'_{H ⊕ H'}`. -/
abbrev dmJH2 : EvenIsometry ℂ (dcH' k H') (dcH' k (H.sum H')) :=
  dmModIso ℂ (L2H k) (dmModIso ℂ (ExtH k) (EvenIsometry.inr ℂ H H'))

variable (k l A H H') in
/-- `T : H'_{H ⊕ H'} ⊗ B ≅ (H'_H ⊗ B) ⊕ (H'_{H'} ⊗ B)`, `B = 𝒞_l ⊗̂ A`. -/
abbrev dmT : EvenUnitary (cliffCoeffAlg A l) (dcG k l A (H.sum H'))
    ((dcG k l A H).sum (dcG k l A H')) :=
  (InteriorTensor.unitaryTensor (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l))
    (dmS k H H')).trans (InteriorTensor.sumUnitary (scalarHom (cliffCoeffAlg A l)
      (cliffCoeffAlg A l)))

lemma dm_T_JH1 : (dmT k l A H H').toIsometry.comp
    (isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l) (dmJH1 k H H')) =
      EvenIsometry.inl (cliffCoeffAlg A l) (dcG k l A H) (dcG k l A H') :=
  EvenIsometry.ext fun z => (EvenIsometry.comp_apply _ _ z).trans (dm_sumUnitary_isoT _ _
    (fun e => dm_tensorSumUnitary'_modIso _ _ (fun e' => dm_tensorSumUnitary'_modIso _ _
      (fun _ => rfl) e') e) z)

lemma dm_T_JH2 : (dmT k l A H H').toIsometry.comp
    (isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l) (dmJH2 k H H')) =
      EvenIsometry.inr (cliffCoeffAlg A l) (dcG k l A H) (dcG k l A H') :=
  EvenIsometry.ext fun z => (EvenIsometry.comp_apply _ _ z).trans (dm_sumUnitary_isoT_inr _ _
    (fun e => dm_tensorSumUnitary'_modIso_inr _ _ (fun e' => dm_tensorSumUnitary'_modIso_inr _ _
      (fun _ => rfl) e') e) z)

/-- `Θ⁻¹ α̂ φ₁ = Ad((1 ⊗ (1 ⊗ ι₁)) ⊗ 1) Θ⁻¹ α̂`. -/
theorem dm_alphaBridge_phi1 (X : (dcKG k l A H (V l)).Carrier) :
    alphaBridge k l A (H.sum H') (dmPhi1 k l A H H' (V l) X) =
      (isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l) (dmJH1 k H H')).embCompacts
        (alphaBridge k l A H X) := by
  have h : alphaHatHom k l A (H.sum H') (V l) (dmPhi1 k l A H H' (V l) X) =
      cliffBridge (dcH' k (H.sum H')) A l
        ((isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l) (dmJH1 k H H')).embCompacts
          (alphaBridge k l A H X)) := by
    have hinj : Function.Injective (GradedSubalgebra.infIdealToIdeal
        (cliffCommutant A (dcH' k (H.sum H') ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A))) := fun a b hab =>
      Subtype.ext (congrArg (fun K : 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A)) =>
        (K : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A)))) hab)
    have hD : dcKGToCompacts k l A (H.sum H') (V l) (dmPhi1 k l A H H' (V l) X) =
        (dmJL1 k l A H H' (V l)).embCompacts (dcKGToCompacts k l A H (V l) X) := Subtype.ext rfl
    refine ZeroAtInftyContinuousMap.ext fun y => hinj ?_
    have hL : GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k (H.sum H') ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A))
          (alphaHatHom k l A (H.sum H') (V l) (dmPhi1 k l A H H' (V l) X) y) =
        alphaHatK k l A (H.sum H') (V l)
          (dcKGToCompacts k l A (H.sum H') (V l) (dmPhi1 k l A H H' (V l) X)) y := rfl
    refine (hL.trans (congrArg (fun K => alphaHatK k l A (H.sum H') (V l) K y) hD)).trans ?_
    refine (dm_alphaHatK_iso (Hs := H.sum H') (EvenIsometry.inl ℂ H H')
      (dcKGToCompacts k l A H (V l) X) y).trans ?_
    refine Eq.trans ?_ (li_cliffBridge_iso (dmJH1 k H H') (alphaBridge k l A H X) y).symm
    exact congrArg _ (congrArg (fun F : C₀(V l, (cliffCompacts (dcH' k H) A l).Carrier) =>
      GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)) (F y))
      (cliffBridge_cliffBridgeInv (alphaHatHom k l A H (V l) X))).symm
  exact (congrArg (cliffBridgeInv (dcH' k (H.sum H')) A l) h).trans
    (cliffBridgeInv_cliffBridge _)

/-- `Θ⁻¹ α̂ φ₂ = Ad((1 ⊗ (1 ⊗ ι₂)) ⊗ 1) Θ⁻¹ α̂`. -/
theorem dm_alphaBridge_phi2 (X : (dcKG k l A H' (V l)).Carrier) :
    alphaBridge k l A (H.sum H') (dmPhi2 k l A H H' (V l) X) =
      (isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l) (dmJH2 k H H')).embCompacts
        (alphaBridge k l A H' X) := by
  have h : alphaHatHom k l A (H.sum H') (V l) (dmPhi2 k l A H H' (V l) X) =
      cliffBridge (dcH' k (H.sum H')) A l
        ((isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l) (dmJH2 k H H')).embCompacts
          (alphaBridge k l A H' X)) := by
    have hinj : Function.Injective (GradedSubalgebra.infIdealToIdeal
        (cliffCommutant A (dcH' k (H.sum H') ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A))) := fun a b hab =>
      Subtype.ext (congrArg (fun K : 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A)) =>
        (K : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A)))) hab)
    have hD : dcKGToCompacts k l A (H.sum H') (V l) (dmPhi2 k l A H H' (V l) X) =
        (dmJL2 k l A H H' (V l)).embCompacts (dcKGToCompacts k l A H' (V l) X) := Subtype.ext rfl
    refine ZeroAtInftyContinuousMap.ext fun y => hinj ?_
    have hL : GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k (H.sum H') ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k (H.sum H') ⊗ᴴ[A] A))
          (alphaHatHom k l A (H.sum H') (V l) (dmPhi2 k l A H H' (V l) X) y) =
        alphaHatK k l A (H.sum H') (V l)
          (dcKGToCompacts k l A (H.sum H') (V l) (dmPhi2 k l A H H' (V l) X)) y := rfl
    refine (hL.trans (congrArg (fun K => alphaHatK k l A (H.sum H') (V l) K y) hD)).trans ?_
    refine (dm_alphaHatK_iso (Hs := H.sum H') (EvenIsometry.inr ℂ H H')
      (dcKGToCompacts k l A H' (V l) X) y).trans ?_
    refine Eq.trans ?_ (li_cliffBridge_iso (dmJH2 k H H') (alphaBridge k l A H' X) y).symm
    exact congrArg _ (congrArg (fun F : C₀(V l, (cliffCompacts (dcH' k H') A l).Carrier) =>
      GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k H' ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H' ⊗ᴴ[A] A)) (F y))
      (cliffBridge_cliffBridgeInv (alphaHatHom k l A H' (V l) X))).symm
  exact (congrArg (cliffBridgeInv (dcH' k (H.sum H')) A l) h).trans
    (cliffBridgeInv_cliffBridge _)

/-- `T (Θ⁻¹ α̂ φ₁) T⁻¹ = ι₁ (Θ⁻¹ α̂) ι₁⋆`. -/
theorem dm_T_alphaBridge_phi1 (X : (dcKG k l A H (V l)).Carrier) :
    (dmT k l A H H').toIsometry.embCompacts
        (alphaBridge k l A (H.sum H') (dmPhi1 k l A H H' (V l) X)) =
      (EvenIsometry.inl (cliffCoeffAlg A l) (dcG k l A H) (dcG k l A H')).embCompacts
        (alphaBridge k l A H X) :=
  (congrArg (dmT k l A H H').toIsometry.embCompacts (dm_alphaBridge_phi1 X)).trans
    ((DFunLike.congr_fun (EvenIsometry.embCompacts_comp _ _) _).symm.trans
      (congrArg (fun j : EvenIsometry (cliffCoeffAlg A l) (dcG k l A H)
        ((dcG k l A H).sum (dcG k l A H')) => j.embCompacts (alphaBridge k l A H X)) dm_T_JH1))

/-- `T (Θ⁻¹ α̂ φ₂) T⁻¹ = ι₂ (Θ⁻¹ α̂) ι₂⋆`. -/
theorem dm_T_alphaBridge_phi2 (X : (dcKG k l A H' (V l)).Carrier) :
    (dmT k l A H H').toIsometry.embCompacts
        (alphaBridge k l A (H.sum H') (dmPhi2 k l A H H' (V l) X)) =
      (EvenIsometry.inr (cliffCoeffAlg A l) (dcG k l A H) (dcG k l A H')).embCompacts
        (alphaBridge k l A H' X) :=
  (congrArg (dmT k l A H H').toIsometry.embCompacts (dm_alphaBridge_phi2 X)).trans
    ((DFunLike.congr_fun (EvenIsometry.embCompacts_comp _ _) _).symm.trans
      (congrArg (fun j : EvenIsometry (cliffCoeffAlg A l) (dcG k l A H')
        ((dcG k l A H).sum (dcG k l A H')) => j.embCompacts (alphaBridge k l A H' X)) dm_T_JH2))

/-- Vault `clifford_dirac_map_well_defined_proof` ("Sums"): `J(Ψ ⊕ Ψ') = J(Ψ) + J(Ψ')`. -/
theorem dm_familyAlphaClass_sum (Ψ : CliffFamily H A (k + l)) (Ψ' : CliffFamily H' A (k + l)) :
    familyAlphaClass (cliffFamilySum Ψ Ψ') = familyAlphaClass Ψ + familyAlphaClass Ψ' :=
  dm_cayleyClass_sum (diracSumKG (famDatum Ψ)) (diracSumKG (famDatum Ψ'))
    (diracSumKG (famDatum (cliffFamilySum Ψ Ψ'))) (alphaBridge k l A H) (alphaBridge k l A H')
    (alphaBridge k l A (H.sum H')) (dmPhi1 k l A H H' (V l)) (dmPhi2 k l A H H' (V l))
    (dmT k l A H H') (dm_diracSumKG_sum _ _ _ fun _ _ => rfl) dm_T_alphaBridge_phi1
    dm_T_alphaBridge_phi2

end SumCase7

section DiracMap

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A]

/-- Vault `clifford_dirac_map_well_defined_proof` ("Unitaries"): `J(Ad(1 ⊗ (w ⊗ 1)) Ψ) = J(Ψ)`
(descent hypothesis `h1`). -/
theorem familyAlphaClass_conj {H H' : GHilb ℂ} (w : EvenUnitary ℂ H H')
    (Ψ : CliffFamily H A (k + l)) :
    familyAlphaClass (cliffFamilyConj w Ψ) = familyAlphaClass Ψ :=
  (congrArg alphaClass (GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl :
    famDatum (cliffFamilyConj w Ψ) = dmDatumConj k l w (famDatum Ψ))).trans
    (dm_alphaClass_eq_of_hom _ _ (dmWH k w) (dmKappa k l A (V l) w)
      (dm_map_dmKappa_diracSumKG w _) (dm_alphaHatHom_dmKappa w))

/-- Vault `clifford_dirac_map_well_defined_proof` ("Sums"): `J(Ψ ⊕ Ψ') = J(Ψ) + J(Ψ')`
(descent hypothesis `h3`). -/
theorem familyAlphaClass_sum {H H' : GHilb ℂ} (Ψ : CliffFamily H A (k + l))
    (Ψ' : CliffFamily H' A (k + l)) :
    familyAlphaClass (cliffFamilySum Ψ Ψ') = familyAlphaClass Ψ + familyAlphaClass Ψ' :=
  dm_familyAlphaClass_sum Ψ Ψ'

variable (k l A) in
/-- Vault `clifford_dirac_map_well_defined`: there is a unique group homomorphism
`α : K_{k+l}(A) → K_l(A)` with `α[Ψ]_{k+l} = J(Ψ) = [α̂(χ_t)]_l` for every `(k+l)`-family `Ψ` on a
separable graded Hilbert space. -/
theorem existsUnique_diracMap :
    ∃! α : K (cliffCoeffAlg A (k + l)) →+ K (cliffCoeffAlg A l),
      ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H] (Ψ : CliffFamily H A (k + l)),
        α (cliffFamilyClass Ψ) = familyAlphaClass Ψ :=
  cliffFamilyClass_descent (fun _ _ Ψ => familyAlphaClass (k := k) (l := l) Ψ)
    (fun _ _ _ _ w Ψ => familyAlphaClass_conj w Ψ)
    (fun _ _ Ψ hΨ => familyAlphaClass_eq_of_homotopy Ψ hΨ)
    (fun _ _ _ _ _ Ψ Ψ' => familyAlphaClass_sum Ψ Ψ')
    (fun _ _ => familyAlphaClass_zero)

variable (k l A) in
/-- Vault `clifford_dirac_map`: the **Dirac map** `α^k_{l,A} : K_{k+l}(A) → K_l(A)`, the unique
group homomorphism with `α^k_{l,A}[Ψ]_{k+l} = [α̂(χ_t)]_l` (`diracMap_cliffFamilyClass`,
`diracMap_cliffFamilyClass_alphaHat`). -/
def diracMap : K (cliffCoeffAlg A (k + l)) →+ K (cliffCoeffAlg A l) :=
  (existsUnique_diracMap k l A).exists.choose

/-- The defining property of the Dirac map: `α^k_{l,A}[Ψ]_{k+l} = J(Ψ)`. -/
theorem diracMap_cliffFamilyClass {H : GHilb ℂ} [TopologicalSpace.SeparableSpace H]
    (Ψ : CliffFamily H A (k + l)) :
    diracMap k l A (cliffFamilyClass Ψ) = familyAlphaClass Ψ :=
  (existsUnique_diracMap k l A).exists.choose_spec H Ψ

/-- Uniqueness of the Dirac map. -/
theorem diracMap_unique (α : K (cliffCoeffAlg A (k + l)) →+ K (cliffCoeffAlg A l))
    (hα : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H] (Ψ : CliffFamily H A (k + l)),
      α (cliffFamilyClass Ψ) = familyAlphaClass Ψ) :
    α = diracMap k l A :=
  (existsUnique_diracMap k l A).unique hα
    (fun H _ Ψ => diracMap_cliffFamilyClass (H := H) Ψ)

/-- Vault `clifford_dirac_map`: `α^k_{l,A}[Ψ]_{k+l} = [α̂(χ_t)]_l` for every lift `(χ_t)` of the
asymptotic graded sum `σ^{Ψ^♮}` (with `Y = ℝˡ`) with values in `K^G` and every `t`. -/
theorem diracMap_cliffFamilyClass_alphaHat {H : GHilb ℂ} [TopologicalSpace.SeparableSpace H]
    (Ψ : CliffFamily H A (k + l))
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG k l A H (V l)).Carrier)}
    (h : IsLift ((BoundedPath.map (dcKG k l A H (V l)).incl).comp χt)
      ((diracSystem k l A H (V l)).diracSum (coeffForm (famDatum Ψ))
        (coeffForm_mem_commutant (famDatum Ψ))))
    (t : Ray) :
    diracMap k l A (cliffFamilyClass Ψ) =
      cliffFamilyClass (alphaHat ((BoundedPath.eval t).comp χt)) :=
  (diracMap_cliffFamilyClass Ψ).trans (cliffFamilyClass_alphaHat (famDatum Ψ) h t).symm

end DiracMap

end IndexTheory.Bott
