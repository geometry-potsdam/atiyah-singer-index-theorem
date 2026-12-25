/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.DiracConstruction
public import IndexTheory.Bott.BottFamily
public import IndexTheory.Bott.DiracBottIdentity
public import IndexTheory.Bott.OscillatorCollapse

@[expose] public section

/-!
# The Dirac map is a left inverse of the Bott map (family form)

Vault: `statements/bott_dirac_left_inverse.md` (plain version), with the proof
`proofs/bott_dirac_left_inverse_proof.md`. The statement formalized here is the family form
`familyAlphaClass_cliffBottFamily`: for an `l`-family `Θ` on `H`, `J(β^k Θ) = [Θ]_l` in
`K(𝒞_l ⊗̂ A)` (`J = familyAlphaClass`, `β^k = cliffBottFamily`); `α^k_{l,A} β^k_{l,A} = id` follows
in `Bott/Periodicity.lean` from `diracMap_cliffFamilyClass` and `cliffBottHom_cliffFamilyClass`.

## Proof

* Step 1 (Bott datum): `C = C₀(ℝˡ, A)`, `F' = (Λ_l ⊗ H) ⊗ C` (`liF`), `Θ' = Π⁻¹(y ↦ 𝖺⁻¹ Θ(·)(y) 𝖺)`
  (`liTheta`), and the even unitary `𝖻⁻¹ = (𝗃_H ⊗ 1) ∘ 𝖺⁻¹ : Λ_k ⊗ F' ≅ F` (`liW`). Then
  `𝖻⁻¹ δ'_j 𝖻 = δ_j` (`li_map_cliffSystemOf`), `𝖻⁻¹ Ψ^{Θ'} 𝖻 = Ψ^♮` for `Ψ = β^k Θ`
  (`li_coeffForm_eq`; evaluation at `y` is the twisted pushforward along `ev_y`,
  `li_famInv_eq_coeffCompacts`, and `cliffBott_compacts_sumHom` moves it through the graded sum),
  and `𝖻⁻¹ (1 ⊗̂ S₀) 𝖻 = (ĉ(e_{k+j}) ⊗ 1) ⊗ 1` (`liW_conj_oneTensor`).
* Step 2 (lift): `χ_t = 𝕎 𝖺⁻¹ η_t 𝖺 𝕎⁻¹` (`liEtaK`, `liLift`, `𝕎 = 1 ⊗ 𝖻⁻¹`) with
  `η_t = α^B_t ⋆ β_B` of `Bott/OscillatorCollapse.lean`; it takes values in `K^G` for every real `t`
  (`li_mem_dcKG`) and lifts `σ^{Ψ^♮}` (`li_isLift`, from `isLift_bottLift` and
  `map_ampU_conj_comp_diracSum`). By `cliffFamilyClass_alphaHat` (any lift, any time),
  `J(β^k Θ) = [H' ⊗ B, φ_1]`, `φ_s = Θ_{H'}⁻¹ ∘ α̂ ∘ χ_s` (`liPhiS`).
* Step 3 (collapse): `s ↦ φ_s`, `s ∈ [0, 1]`, is a homotopy of cycles over `B = 𝒞_l ⊗̂ A`
  (`li_homotopy`); this replaces both the vault's homotopy in `t` and its family-level homotopy
  `η_s`.
* Step 4 (identification): `η_0 = j_* Θ'` with `j = γ_k ⊗ ·` (`eta_zero_eq_embCompacts`); following
  the isometries on simple tensors (`li_iota`, `li_J`, with `γ_k = g ⊗ e_∅`, `li_gaussH_eq`) gives
  `φ_0 = (i ⊗ 1)_* ∘ Θ_H⁻¹ ∘ Θ` for the even isometry `i : H → H'`, `h ↦ g ⊗ (e_∅ ⊗ h)` (`liIH`,
  `li_phi_zero`), using naturality of the Clifford bridge under Hilbert-space isometries
  (`li_cliffBridge_iso`); `K.mk_embCompacts` finishes.

## Deviations

* The vault's Step 2 homotopy in `t` is not needed (`cliffFamilyClass_alphaHat` holds for every
  lift and time); Steps 3–4 are carried out on cycles over `𝒞_l ⊗̂ A` (homotopy `s ↦ φ_s`,
  `s ∈ [0, 1]`,
  then the isometric transport `i ⊗ 1` and `K.mk_embCompacts`) instead of on families with the
  decomposition `H' = (γ_k ⊗ H) ⊕ (γ_k^⊥ ⊗ H)`.
* `SeparableSpace H` is not needed.
* New generic tools (prefixed `li`): `liTw`/`liIso`/`liOneTensorIso` (even isometries as twisted
  maps, `1 ⊗ W`), `li_famInv_eq_coeffCompacts` (evaluation `T ↦ T_y` is the pushforward along
  `ev_y`), naturality of pushforwards, of `κ` and of the Clifford bridge under `i ⊗ 1` for even
  isometries `i` (`li_coeffCompacts_isometryTensor`, `li_nondegKappa_iso`, `li_cliffKappaK_iso`,
  `li_cliffBridge_iso`), `li_extSum_eq` (`extSumUnitary = cliffBottSumUnitary`).
-/


open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V stdVec appendVec)

section IsoTwisted

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E']

/-- An even isometry, as a map twisted by `id_A`. -/
def liTw (W : EvenIsometry A E E') : TwistedIsometry E E' (GradedHom.id A) where
  toCLM := ⟨W.toLinearMap, W.continuous⟩
  hinner_map' x y := W.hinner_map x y
  map_gradingOp' x := W.map_gradingOp x
  map_smul_op' x a := W.map_smul_op x a

@[simp] lemma liTw_apply (W : EvenIsometry A E E') (x : E) : liTw W x = W x := rfl

/-- A map twisted by `id_A` is an even isometry. -/
def liIso (τ : TwistedIsometry E E' (GradedHom.id A)) : EvenIsometry A E E' where
  toLinearMap := τ.toCLM.toLinearMap
  map_smul_op' x a := τ.map_smul_op x a
  hinner_map' x y := τ.hinner_map x y
  map_gradingOp' x := τ.map_gradingOp' x

@[simp] lemma liIso_apply (τ : TwistedIsometry E E' (GradedHom.id A)) (x : E) :
    liIso τ x = τ x := rfl

/-- For an even isometry, the twisted pushforward is the transport `W_*`. -/
theorem liTw_compacts (W : EvenIsometry A E E') : (liTw W).compacts = W.embCompacts :=
  compacts_hom_ext fun x y => by
    rw [TwistedIsometry.compacts_θ']
    exact (Subtype.ext (EvenIsometry.embCompacts_θ W x y)).symm

variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `1 ⊗ W : K ⊗ E → K ⊗ E'` for an even isometry `W`. -/
def liOneTensorIso (W : EvenIsometry A E E') : EvenIsometry A (K ⊗ᴴ[A] E) (K ⊗ᴴ[A] E') :=
  liIso ((liTw W).tensorLeft K)

@[simp] lemma liOneTensorIso_tmul (W : EvenIsometry A E E') (ξ : K) (x : E) :
    liOneTensorIso K W (HilbTensor.tmul A ξ x) = HilbTensor.tmul A ξ (W x) :=
  TwistedIsometry.tensorLeft_tmul _ ξ x

end IsoTwisted

lemma liEvenProj {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℂ K₁]
    [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁] [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
    [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
    [CompleteSpace K₂] [GradedHilbertModule ℂ K₂] (w : EvenIsometry ℂ K₁ K₂) (ξ : K₁) :
    HilbTensor.evenProj K₂ (w ξ) = w (HilbTensor.evenProj K₁ ξ) ∧
      HilbTensor.oddProj K₂ (w ξ) = w (HilbTensor.oddProj K₁ ξ) := by
  have hs : ∀ a b : K₁, w (a - b) = w a - w b := fun a b => w.toLinearMap.map_sub a b
  have hsm : ∀ (c : ℂ) (a : K₁), w (c • a) = c • w a := fun c a => w.toLinearMap.map_smul c a
  refine ⟨?_, ?_⟩ <;> simp only [HilbTensor.evenProj_apply, HilbTensor.oddProj_apply,
    hsm, EvenIsometry.map_add, hs, EvenIsometry.map_gradingOp]

/-! ### Evaluation as a twisted pushforward -/

section Eval

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

lemma li_stdUnitary_apply (u : K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) (y : Y) :
    C0.stdUnitary (A := D) K u y = coeffMap (C0.ev D y) K u := by
  refine InteriorTensor.eq_of_tmul (scalarHom C₀(Y, D) C₀(Y, D))
    (f := fun u => C0.stdUnitary (A := D) K u y) (g := fun u => coeffMap (C0.ev D y) K u)
    ((continuous_C0_eval y).comp (C0.stdUnitary K).continuous_coe) (coeffMap _ K).continuous
    (fun u v => by simp only [EvenUnitary.map_add, _root_.add_apply])
    (fun u v => map_add _ u v) (fun ξ b => ?_) u
  change C0.stdUnitary (A := D) K (HilbTensor.tmul C₀(Y, D) ξ b) y =
    coeffMap (C0.ev D y) K (HilbTensor.tmul C₀(Y, D) ξ b)
  rw [C0.stdUnitary_tmul_apply, coeffMap_tmul, C0.ev_apply]

set_option maxHeartbeats 1000000 in
-- unification through the `C₀(Y, D)`-module structures is slow
/-- Evaluation at `y` of the family `T ↦ (T_y)` is the pushforward along `ev_y`. -/
theorem li_famInv_eq_coeffCompacts (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    C0.famInv ((C0.stdUnitary (A := D) K).toIsometry.embCompacts T) y =
      coeffCompacts (C0.ev D y) K T := by
  have key := compacts_hom_ext
    (f := (C0.ev _ y).comp (C0.famInv.comp (C0.stdUnitary (A := D) K).toIsometry.embCompacts))
    (g := coeffCompacts (C0.ev D y) K) fun u w => by
    have h3 : (C0.stdUnitary (A := D) K).toIsometry.embCompacts
        ⟨θ C₀(Y, D) u w, θ_mem_compacts _ _⟩ =
        ⟨θ C₀(Y, D) (C0.stdUnitary (A := D) K u) (C0.stdUnitary (A := D) K w),
          θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ _ _ _)
    have h1 : coeffCompacts (C0.ev D y) K ⟨θ C₀(Y, D) u w, θ_mem_compacts u w⟩ =
        ⟨θ D (coeffMap (C0.ev D y) K u) (coeffMap (C0.ev D y) K w), θ_mem_compacts _ _⟩ :=
      Subtype.ext (coeffCompacts_θ _ u w)
    simp only [GradedHom.comp_apply, C0.ev_apply]
    rw [h3, famInv_θ, h1, li_stdUnitary_apply, li_stdUnitary_apply]
  exact DFunLike.congr_fun key T

variable {K} {K' : Type*} [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K']
  [CStarModule ℂᵐᵒᵖ K'] [CompleteSpace K'] [GradedHilbertModule ℂ K']

/-- Naturality of the pushforward along `ψ` under Hilbert-space isometries `i ⊗ 1`. -/
theorem li_coeffCompacts_isometryTensor {B B' : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] [NonUnitalCStarAlgebra B'] [PartialOrder B']
    [StarOrderedRing B'] [Grading B'] (ψ : B →⋆ᵍ B') (i : EvenIsometry ℂ K K')
    (T : 𝒦[B](K ⊗ᴴ[B] B)) :
    coeffCompacts ψ K' ((HilbTensor.isometryTensor B B i).embCompacts T) =
      (HilbTensor.isometryTensor B' B' i).embCompacts (coeffCompacts ψ K T) := by
  have h : ∀ x, coeffTwisted ψ K' (HilbTensor.isometryTensor B B i x) =
      HilbTensor.isometryTensor B' B' i (coeffTwisted ψ K x) := fun x => by
    refine InteriorTensor.eq_of_tmul (scalarHom B B)
      (f := fun x => coeffTwisted ψ K' (HilbTensor.isometryTensor B B i x))
      (g := fun x => HilbTensor.isometryTensor B' B' i (coeffTwisted ψ K x))
      ((coeffTwisted ψ K').continuous.comp (HilbTensor.isometryTensor B B i).continuous)
      ((HilbTensor.isometryTensor B' B' i).continuous.comp (coeffTwisted ψ K).continuous)
      (fun u v => by simp only [EvenIsometry.map_add, map_add])
      (fun u v => by simp only [EvenIsometry.map_add, map_add]) (fun ξ b => ?_) x
    change coeffMap ψ K' (HilbTensor.isometryTensor B B i (HilbTensor.tmul B ξ b)) =
      HilbTensor.isometryTensor B' B' i (coeffMap ψ K (HilbTensor.tmul B ξ b))
    rw [HilbTensor.isometryTensor_tmul, coeffMap_tmul, coeffMap_tmul,
      HilbTensor.isometryTensor_tmul]
  exact DFunLike.congr_fun (twistedCompacts_comp_embCompacts (coeffTwisted ψ K)
    (coeffTwisted ψ K') (HilbTensor.isometryTensor B B i) (HilbTensor.isometryTensor B' B' i) h) T

end Eval

/-! ### Naturality of `κ` and of the Clifford bridge under Hilbert-space isometries -/

section KappaIso

variable {A D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable {K K' : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K]
  [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]
  [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K'] [CStarModule ℂᵐᵒᵖ K']
  [CompleteSpace K'] [GradedHilbertModule ℂ K']

/-- `R_{iξ, iη}(X) = (i ⊗ 1) R_{ξ,η}(X) (i ⊗ 1)⋆`. -/
lemma li_creationConj_iso (i : EvenIsometry ℂ K K') (ξ η : K) (X : 𝒦[A](G)) :
    creationConj K' (i ξ) (i η) X =
      (HilbTensor.isometryTensor A G i).embCompacts (creationConj K ξ η X) :=
  compacts_ext_of_θ (f := fun X => creationConj K' (i ξ) (i η) X)
    (g := fun X => (HilbTensor.isometryTensor A G i).embCompacts (creationConj K ξ η X))
    (continuous_creationConj _ _) ((gradedHom_continuous _).comp (continuous_creationConj ξ η))
    (fun X X' => creationConj_add _ _ _ _) (fun X X' => by rw [creationConj_add, map_add])
    (fun c X => creationConj_smul _ _ _ _) (fun c X => by rw [creationConj_smul, map_smul])
    (fun x y => by
      rw [creationConj_θ, creationConj_θ]
      exact Subtype.ext (by rw [EvenIsometry.embCompacts_θ, HilbTensor.isometryTensor_tmul,
        HilbTensor.isometryTensor_tmul])) X

variable (ι : D →⋆ᵍ 𝓛[A](G))
  (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
  (hιK : ∀ d, ι d ∈ 𝒦[A](G))

/-- Naturality of `κ : S ↦ U (S ⊗ 1) U⁻¹` under `i ⊗ 1` for an even isometry `i : K → K'`. -/
theorem li_nondegKappa_iso (i : EvenIsometry ℂ K K') (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    nondegKappa ι hι hιK K' ((HilbTensor.isometryTensor D D i).embCompacts S) =
      (HilbTensor.isometryTensor A G i).embCompacts (nondegKappa ι hι hιK K S) := by
  have key : (nondegKappa ι hι hιK K').comp (HilbTensor.isometryTensor D D i).embCompacts =
      (HilbTensor.isometryTensor A G i).embCompacts.comp (nondegKappa ι hι hιK K) :=
    compacts_hom_ext_tmul fun ξ η d d' => by
      have h1 : (HilbTensor.isometryTensor D D i).embCompacts
          ⟨θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d'), θ_mem_compacts _ _⟩ =
          ⟨θ D (HilbTensor.tmul D (i ξ) d) (HilbTensor.tmul D (i η) d'), θ_mem_compacts _ _⟩ :=
        Subtype.ext (by rw [EvenIsometry.embCompacts_θ, HilbTensor.isometryTensor_tmul,
          HilbTensor.isometryTensor_tmul])
      rw [GradedHom.comp_apply, GradedHom.comp_apply, h1, nondegKappa_θ_tmul',
        nondegKappa_θ_tmul', li_creationConj_iso]
  exact DFunLike.congr_fun key S

/-- Naturality of `κ_W` under `i ⊗ 1`, given `W' (i ⊗ 1) = J W`. -/
theorem li_nondegKappaW_iso (i : EvenIsometry ℂ K K') {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
    [GradedHilbertModule A E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E']
    [CStarModule Aᵐᵒᵖ E'] [CompleteSpace E'] [GradedHilbertModule A E']
    (W : EvenUnitary A (K ⊗ᴴ[A] G) E) (W' : EvenUnitary A (K' ⊗ᴴ[A] G) E')
    (J : EvenIsometry A E E') (hW : ∀ u, W' (HilbTensor.isometryTensor A G i u) = J (W u))
    (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    nondegKappaW ι hι hιK K' W' ((HilbTensor.isometryTensor D D i).embCompacts S) =
      J.embCompacts (nondegKappaW ι hι hιK K W S) := by
  have e3 : W'.toIsometry.comp (HilbTensor.isometryTensor A G i) = J.comp W.toIsometry :=
    EvenIsometry.ext fun u => hW u
  change W'.toIsometry.embCompacts (nondegKappa ι hι hιK K' _) =
    J.embCompacts (W.toIsometry.embCompacts (nondegKappa ι hι hιK K S))
  rw [li_nondegKappa_iso]
  exact (DFunLike.congr_fun (EvenIsometry.embCompacts_comp _ _) _).symm.trans
    ((congrArg (fun j : EvenIsometry A _ _ => j.embCompacts (nondegKappa ι hι hιK K S)) e3).trans
      (DFunLike.congr_fun (EvenIsometry.embCompacts_comp _ _) _))

end KappaIso

section FlipIso

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F]
variable {H₁ H₁' H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [SMul ℂᵐᵒᵖ H₁]
  [CStarModule ℂᵐᵒᵖ H₁] [CompleteSpace H₁] [GradedHilbertModule ℂ H₁]
  [NormedAddCommGroup H₁'] [NormedSpace ℂ H₁'] [SMul ℂᵐᵒᵖ H₁'] [CStarModule ℂᵐᵒᵖ H₁']
  [CompleteSpace H₁'] [GradedHilbertModule ℂ H₁']
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [SMul ℂᵐᵒᵖ H₂] [CStarModule ℂᵐᵒᵖ H₂]
  [CompleteSpace H₂] [GradedHilbertModule ℂ H₂]

/-- `𝗌' (i ⊗ 1) = (1 ⊗ (i ⊗ 1)) 𝗌` on `H₁ ⊗ (H₂ ⊗ F)`. -/
lemma li_flip_isometryTensor (i : EvenIsometry ℂ H₁ H₁') (u : H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F)) :
    HilbTensor.flipUnitary B H₁' H₂ F (HilbTensor.isometryTensor B (H₂ ⊗ᴴ[B] F) i u) =
      liOneTensorIso H₂ (HilbTensor.isometryTensor B F i)
        (HilbTensor.flipUnitary B H₁ H₂ F u) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom B F) (scalarHom B (H₂ ⊗ᴴ[B] F))
    (f := fun u => HilbTensor.flipUnitary B H₁' H₂ F
      (HilbTensor.isometryTensor B (H₂ ⊗ᴴ[B] F) i u))
    (g := fun u => liOneTensorIso H₂ (HilbTensor.isometryTensor B F i)
      (HilbTensor.flipUnitary B H₁ H₂ F u))
    ((EvenUnitary.continuous_coe _).comp (EvenIsometry.continuous _))
    ((EvenIsometry.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenIsometry.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [EvenIsometry.map_add, EvenUnitary.map_add])
    (fun ξ η a => by
      change HilbTensor.flipUnitary B H₁' H₂ F (HilbTensor.isometryTensor B (H₂ ⊗ᴴ[B] F) i
          (HilbTensor.tmul B ξ (HilbTensor.tmul B η a))) =
        liOneTensorIso H₂ (HilbTensor.isometryTensor B F i)
          (HilbTensor.flipUnitary B H₁ H₂ F (HilbTensor.tmul B ξ (HilbTensor.tmul B η a)))
      rw [HilbTensor.isometryTensor_tmul, HilbTensor.flip_tmul, HilbTensor.flip_tmul,
        EvenIsometry.map_add, liOneTensorIso_tmul, liOneTensorIso_tmul,
        HilbTensor.isometryTensor_tmul, HilbTensor.isometryTensor_tmul, (liEvenProj i ξ).1,
        (liEvenProj i ξ).2]) u

end FlipIso

section BridgeIso

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H H' : GHilb ℂ} {m : ℕ}

/-- Naturality of `κ_H` under `i ⊗ 1` for an even isometry `i : H → H'`. -/
theorem li_cliffKappaK_iso (i : EvenIsometry ℂ H H')
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    cliffKappaK H' A m ((HilbTensor.isometryTensor (cliffCoeff A m).Carrier
        (cliffCoeff A m).Carrier i).embCompacts S) =
      (liOneTensorIso (ExtH m) (HilbTensor.isometryTensor A A i)).embCompacts
        (cliffKappaK H A m S) :=
  li_nondegKappaW_iso (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)
    (cliffCoeff_incl_mem_compacts A m) i (HilbTensor.flipUnitary A H (ExtH m) A)
    (HilbTensor.flipUnitary A H' (ExtH m) A)
    (liOneTensorIso (ExtH m) (HilbTensor.isometryTensor A A i))
    (fun u => li_flip_isometryTensor i u) S

/-- Naturality of the Clifford bridge under `i ⊗ 1` for an even isometry `i : H → H'`:
`Θ_{H'}((i ⊗ 1) T (i ⊗ 1)⋆)(x) = (1 ⊗ (i ⊗ 1)) Θ_H(T)(x) (1 ⊗ (i ⊗ 1))⋆`. -/
theorem li_cliffBridge_iso (i : EvenIsometry ℂ H H')
    (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) (x : V m) :
    GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H' ⊗ᴴ[A] A) m)
        𝒦[A](ExtH m ⊗ᴴ[A] (H' ⊗ᴴ[A] A)) (cliffBridge H' A m
          ((HilbTensor.isometryTensor (cliffCoeffAlg A m) (cliffCoeffAlg A m) i).embCompacts T)
          x) =
      (liOneTensorIso (ExtH m) (HilbTensor.isometryTensor A A i)).embCompacts
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
          𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffBridge H A m T x)) := by
  have hstd : cliffStdFamily H' A m
      ((HilbTensor.isometryTensor (cliffCoeffAlg A m) (cliffCoeffAlg A m) i).embCompacts T) x =
      (HilbTensor.isometryTensor (cliffCoeff A m).Carrier (cliffCoeff A m).Carrier i).embCompacts
        (cliffStdFamily H A m T x) :=
    (li_famInv_eq_coeffCompacts (Y := V m) (D := (cliffCoeff A m).Carrier) (H' : Type)
      ((HilbTensor.isometryTensor (cliffCoeffAlg A m) (cliffCoeffAlg A m) i).embCompacts T)
      x).trans ((li_coeffCompacts_isometryTensor (C0.ev (cliffCoeff A m).Carrier x) i T).trans
        (congrArg _ (li_famInv_eq_coeffCompacts (Y := V m) (D := (cliffCoeff A m).Carrier)
          (H : Type) T x).symm))
  exact (congrArg (cliffKappaK H' A m) hstd).trans (li_cliffKappaK_iso i _)

end BridgeIso


/-! ### Generic small lemmas -/

/-- Conjugation by two even unitaries that agree pointwise. -/
lemma li_conj_congr {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Grading B] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
    [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule B E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
    [CompleteSpace E'] [GradedHilbertModule B E'] (U U' : EvenUnitary B E E')
    (h : ∀ x, U x = U' x) (T : 𝓛[B](E)) : U.conj T = U'.conj T :=
  (EvenUnitary.conj_eq_iff U).2 fun x => by rw [h, h, EvenUnitary.conj_apply_apply]

/-- The `σ` of a Clifford system depends only on the system and the family. -/
lemma li_diracSum_congr {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    {δ δ' : CliffordSystem k C F} (hδ : δ = δ') {Ψ Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ = Ψ')
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant) :
    δ.diracSum Ψ hc = δ'.diracSum Ψ' hc' := by
  subst hδ hΨ
  rfl

lemma li_sum_conj_tensorOne {k l : ℕ} (x : V k) :
    (cliffBottSumUnitary k l).conj (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l) (cliffOp k x)) =
      cliffOp (k + l) (appendVec x 0) := by
  have h := cliffBottSumUnitary_conj_cliffOp (k := k) (l := l) x 0
  rwa [show cliffOp l (0 : V l) = 0 from by rw [cliffOp, map_zero, map_zero], map_zero,
    add_zero] at h

lemma li_sum_conj_oneTensor {k l : ℕ} (y : V l) :
    (cliffBottSumUnitary k l).conj (HilbTensor.oneTensor ℂ (ExtH k) (ExtH l) (cliffOp l y)) =
      cliffOp (k + l) (appendVec 0 y) := by
  have h := cliffBottSumUnitary_conj_cliffOp (k := k) (l := l) 0 y
  rwa [show cliffOp k (0 : V k) = 0 from by rw [cliffOp, map_zero, map_zero], map_zero,
    zero_add] at h

/-! ### The Bott datum `(C, F', Θ')` and the unitary `𝖻` -/

section Datum

variable (k l : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] (H : GHilb ℂ)

/-- `K' = Λ_l ⊗ H`. -/
abbrev liK : Type := ExtH l ⊗ᴴ[ℂ] H

/-- `F' = (Λ_l ⊗ H) ⊗ C`, `C = C₀(ℝˡ, A)`. -/
abbrev liF : GHilb C₀(V l, A) := GHilb.of (liK l H ⊗ᴴ[C₀(V l, A)] C₀(V l, A))

/-- `T ↦ 𝖺⁻¹ T 𝖺`, `𝒦^H_{l,A} → 𝒦_A((Λ_l ⊗ H) ⊗ A)`. -/
def liVal : (cliffCompacts H A l).Carrier →⋆ᵍ 𝒦[A](liK l H ⊗ᴴ[A] A) :=
  (HilbTensor.assoc A (ExtH l) H A).symm.toIsometry.embCompacts.comp
    (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
      𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)))

/-- The unitary `𝖻⁻¹ : Λ_k ⊗ F' → F = (Λ_{k+l} ⊗ H) ⊗ C`. -/
abbrev liW : EvenUnitary C₀(V l, A) (ExtH k ⊗ᴴ[C₀(V l, A)] liF l A H) (dcF k l A H (V l)) :=
  (HilbTensor.assoc C₀(V l, A) (ExtH k) (liK l H) C₀(V l, A)).symm.trans
    (InteriorTensor.unitaryTensor (scalarHom C₀(V l, A) C₀(V l, A)) (cliffBottSumTensor ℂ H k l))

/-- The pointwise version `Λ_k ⊗ ((Λ_l ⊗ H) ⊗ A) → (Λ_{k+l} ⊗ H) ⊗ A`. -/
abbrev liWA : EvenUnitary A (ExtH k ⊗ᴴ[A] (liK l H ⊗ᴴ[A] A)) (dcE k l H ⊗ᴴ[A] A) :=
  (HilbTensor.assoc A (ExtH k) (liK l H) A).symm.trans
    (InteriorTensor.unitaryTensor (scalarHom A A) (cliffBottSumTensor ℂ H k l))

variable {k l A H}

/-- The Bott datum `Θ'(f) = Π⁻¹(y ↦ 𝖺⁻¹ Θ(f)(y) 𝖺)` of an `l`-family. -/
def liTheta (Θ : CliffFamily H A l) : 𝒮 →⋆ᵍ 𝒦[C₀(V l, A)](liF l A H) :=
  (piFamInv (liK l H)).comp ((C0.map (liVal l A H)).comp Θ)

lemma piFam_liTheta (Θ : CliffFamily H A l) (f : 𝒮) (y : V l) :
    piFam (liK l H) (liTheta Θ f) y = liVal l A H (Θ f y) :=
  DFunLike.congr_fun (piFam_piFamInv (Y := V l) (D := A) (K := liK l H)
    (C0.map (liVal l A H) (Θ f))) y

/-- `S₀ = (ĉ(e_j) ⊗ 1) ⊗ 1` on `F'`. -/
abbrev liS (j : Fin l) : 𝓛[C₀(V l, A)](liF l A H) :=
  HilbTensor.tensorOne C₀(V l, A) (liK l H) C₀(V l, A)
    (HilbTensor.tensorOne ℂ (ExtH l) H (cliffOp l (stdVec j)))

lemma li_gradedCommutesWith_theta (Θ : CliffFamily H A l) (j : Fin l) (f : 𝒮) :
    GradedCommutesWith ((liTheta Θ f : 𝒦[C₀(V l, A)](liF l A H)) :
      𝓛[C₀(V l, A)](liF l A H)) (liS (A := A) (H := H) j) := by
  refine (gradedCommutesWith_tensorOne_iff (liTheta Θ f)
    (Or.inr ((isOdd_cliffOp _).map (HilbTensor.tensorOne ℂ (ExtH l) H)))).2 fun y => ?_
  have e : (piFam (liK l H) (liTheta Θ f) y : 𝓛[A](liK l H ⊗ᴴ[A] A)) =
      (HilbTensor.assoc A (ExtH l) H A).symm.conj ((cliffCompacts H A l).incl (Θ f y)) :=
    (congrArg Subtype.val (piFam_liTheta Θ f y)).trans (EvenUnitary.embCompacts_toIsometry _ _)
  have e2 : (HilbTensor.assoc A (ExtH l) H A).symm.conj (cliffTensor A (H ⊗ᴴ[A] A) l (stdVec j)) =
      HilbTensor.tensorOne A (liK l H) A (HilbTensor.tensorOne ℂ (ExtH l) H
        (cliffOp l (stdVec j))) :=
    EvenUnitary.symm_conj_eq_of_conj_eq _ (HilbTensor.assoc_conj_tensorOne_tensorOne A _)
  rw [e, ← e2]
  exact GradedCommutesWith.map _ (mem_cliffCommutant_iff_gradedCommutesWith.1 (Θ f y).2.1 _)

lemma liW_tmul (e : ExtH k) (κ : liK l H) (c : C₀(V l, A)) :
    liW k l A H (HilbTensor.tmul C₀(V l, A) e (HilbTensor.tmul C₀(V l, A) κ c)) =
      HilbTensor.tmul C₀(V l, A) (cliffBottSumTensor ℂ H k l (HilbTensor.tmul ℂ e κ)) c := by
  rw [EvenUnitary.trans_apply, HilbTensor.assoc_symm_tmul_tmul,
    InteriorTensor.unitaryTensor_tmul]

lemma liWA_tmul (e : ExtH k) (κ : liK l H) (a : A) :
    liWA k l A H (HilbTensor.tmul A e (HilbTensor.tmul A κ a)) =
      HilbTensor.tmul A (cliffBottSumTensor ℂ H k l (HilbTensor.tmul ℂ e κ)) a := by
  rw [EvenUnitary.trans_apply, HilbTensor.assoc_symm_tmul_tmul,
    InteriorTensor.unitaryTensor_tmul]

/-- `𝖻⁻¹ (1 ⊗̂ S₀) 𝖻 = (ĉ(e_{k+j}) ⊗ 1) ⊗ 1`. -/
theorem liW_conj_oneTensor (j : Fin l) :
    (liW k l A H).conj (HilbTensor.oneTensor C₀(V l, A) (ExtH k) (liF l A H)
      (liS (A := A) (H := H) j)) = gOp k l A H (V l) j := by
  rw [EvenUnitary.conj_trans, EvenUnitary.symm_conj_eq_of_conj_eq _
      (HilbTensor.assoc_conj_tensorOne_oneTensor C₀(V l, A) _),
    HilbTensor.unitaryTensor_conj_tensorOne, cliffBottSumTensor_conj_oneTensor_tensorOne,
    li_sum_conj_oneTensor, dcAppendVec_zero_stdVec]
  rfl

/-- `𝖻⁻¹ (X ⊗ 1) 𝖻 = (𝗃 (X ⊗ 1) 𝗃⁻¹ ⊗ 1) ⊗ 1`. -/
theorem liW_conj_tensorOne (X : 𝓛[ℂ](ExtH k)) :
    (liW k l A H).conj (HilbTensor.tensorOne C₀(V l, A) (ExtH k) (liF l A H) X) =
      HilbTensor.tensorOne C₀(V l, A) (dcE k l H) C₀(V l, A)
        (HilbTensor.tensorOne ℂ (ExtH (k + l)) H
          ((cliffBottSumUnitary k l).conj (HilbTensor.tensorOne ℂ (ExtH k) (ExtH l) X))) := by
  rw [EvenUnitary.conj_trans, EvenUnitary.symm_conj_eq_of_conj_eq _
      (HilbTensor.assoc_conj_tensorOne_tensorOne C₀(V l, A) _),
    HilbTensor.unitaryTensor_conj_tensorOne, cliffBottSumTensor_conj_tensorOne]

lemma liW_conj_δ (j : Fin k) :
    (liW k l A H).conj ((cliffSystemOf k C₀(V l, A) (liF l A H)).δ j) =
      (diracSystem k l A H (V l)).δ j := by
  have h1 : (cliffSystemOf k C₀(V l, A) (liF l A H)).δ j =
      Complex.I • HilbTensor.tensorOne C₀(V l, A) (ExtH k) (liF l A H) (cliffOp k (stdVec j)) :=
    cliffSystemOf_δ j
  have h2 := liW_conj_tensorOne (A := A) (H := H) (l := l) (cliffOp k (stdVec j))
  rw [li_sum_conj_tensorOne, dcAppendVec_stdVec_zero] at h2
  exact (congrArg _ h1).trans ((map_smul (liW k l A H).conj Complex.I _).trans
    ((congrArg (Complex.I • ·) h2).trans
      (map_smul (dcRho k l A H (V l)) Complex.I (cliffOp (k + l) (stdVec (Fin.castAdd l j)))).symm))

/-- `𝖻⁻¹ δ'_j 𝖻 = δ_j`. -/
theorem li_map_cliffSystemOf :
    (cliffSystemOf k C₀(V l, A) (liF l A H)).map (liW k l A H).conj
      (EvenUnitary.conj_one' _) = diracSystem k l A H (V l) :=
  CliffordSystem.ext_δ (funext fun j => liW_conj_δ j)

end Datum

/-! ### Step 1: the coefficient form is (unitarily) the Bott family of `Θ'` -/

section CoeffForm

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H : GHilb ℂ}

lemma li_bottFamily_eq (Θ : CliffFamily H A l) (f : 𝒮) (x : V k) :
    bottFamily k (F' := liF l A H) (liTheta Θ) f x =
      cliffBottSumHom x ((𝒦[C₀(V l, A)](liF l A H)).incl.comp (liTheta Θ)) f :=
  DFunLike.congr_fun (gradedSum_congr _ _
    (GradedHom.ext fun g => bottAlpha_apply_eq_cliffBottLeft g x) rfl) f

lemma li_unitary_eq (u : ExtH k ⊗ᴴ[A] (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A))) :
    ((HilbTensor.moduleUnitary A (ExtH k) (HilbTensor.assoc A (ExtH l) H A).symm).trans
      (liWA k l A H)) u =
      ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).trans (dcAssoc k l A H).symm) u := by
  refine InteriorTensor.eq_of_tmul_tmul_right (scalarHom A (H ⊗ᴴ[A] A))
    (scalarHom A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
    (f := fun u => ((HilbTensor.moduleUnitary A (ExtH k)
      (HilbTensor.assoc A (ExtH l) H A).symm).trans (liWA k l A H)) u)
    (g := fun u => ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).trans (dcAssoc k l A H).symm) u)
    (EvenUnitary.continuous_coe _) (EvenUnitary.continuous_coe _)
    (fun u v => EvenUnitary.map_add _ u v) (fun u v => EvenUnitary.map_add _ u v)
    (fun e μ z => ?_) u
  refine InteriorTensor.eq_of_tmul (scalarHom A A)
    (f := fun z => ((HilbTensor.moduleUnitary A (ExtH k)
      (HilbTensor.assoc A (ExtH l) H A).symm).trans (liWA k l A H))
        (HilbTensor.tmul A e (HilbTensor.tmul A μ z)))
    (g := fun z => ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).trans (dcAssoc k l A H).symm)
        (HilbTensor.tmul A e (HilbTensor.tmul A μ z)))
    ((EvenUnitary.continuous_coe _).comp
      ((InteriorTensor.creation (scalarHom A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A))) e).continuous.comp
        (InteriorTensor.creation (scalarHom A (H ⊗ᴴ[A] A)) μ).continuous))
    ((EvenUnitary.continuous_coe _).comp
      ((InteriorTensor.creation (scalarHom A (ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A))) e).continuous.comp
        (InteriorTensor.creation (scalarHom A (H ⊗ᴴ[A] A)) μ).continuous))
    (fun z z' => by simp only [HilbTensor.tmul_add_right, EvenUnitary.map_add])
    (fun z z' => by simp only [HilbTensor.tmul_add_right, EvenUnitary.map_add])
    (fun h a => ?_) z
  change ((HilbTensor.moduleUnitary A (ExtH k) (HilbTensor.assoc A (ExtH l) H A).symm).trans
      (liWA k l A H)) (HilbTensor.tmul A e (HilbTensor.tmul A μ (HilbTensor.tmul A h a))) =
    ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).trans (dcAssoc k l A H).symm)
      (HilbTensor.tmul A e (HilbTensor.tmul A μ (HilbTensor.tmul A h a)))
  rw [EvenUnitary.trans_apply, HilbTensor.moduleUnitary_tmul, HilbTensor.assoc_symm_tmul_tmul,
    liWA_tmul, cliffBottSumTensor_tmul_tmul, EvenUnitary.trans_apply,
    cliffBottSumTensor_tmul_tmul, HilbTensor.assoc_symm_tmul_tmul]

lemma li_hW (y : V l) (u : ExtH k ⊗ᴴ[C₀(V l, A)] liF l A H) :
    coeffTwisted (C0.ev A y) (dcE k l H) ((liW k l A H).toIsometry u) =
      (liWA k l A H).toIsometry
        (((coeffTwisted (C0.ev A y) (liK l H)).tensorLeft (ExtH k)) u) := by
  rw [EvenUnitary.toIsometry_apply, EvenUnitary.toIsometry_apply]
  refine InteriorTensor.eq_of_tmul_tmul_right (scalarHom C₀(V l, A) C₀(V l, A))
    (scalarHom C₀(V l, A) (liK l H ⊗ᴴ[C₀(V l, A)] C₀(V l, A)))
    (f := fun u => coeffTwisted (C0.ev A y) (dcE k l H) (liW k l A H u))
    (g := fun u => liWA k l A H (((coeffTwisted (C0.ev A y) (liK l H)).tensorLeft (ExtH k)) u))
    ((coeffTwisted _ _).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (TwistedIsometry.continuous _))
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun u v => by simp only [EvenUnitary.map_add, map_add]) (fun e κ c => ?_) u
  change coeffMap (C0.ev A y) (dcE k l H) (liW k l A H (HilbTensor.tmul C₀(V l, A) e
      (HilbTensor.tmul C₀(V l, A) κ c))) =
    liWA k l A H (((coeffTwisted (C0.ev A y) (liK l H)).tensorLeft (ExtH k))
      (HilbTensor.tmul C₀(V l, A) e (HilbTensor.tmul C₀(V l, A) κ c)))
  rw [liW_tmul, coeffMap_tmul, TwistedIsometry.tensorLeft_tmul, coeffTwisted_apply,
    coeffMap_tmul, liWA_tmul]

/-- `y ↦ 𝖺⁻¹ Θ(·)(y) 𝖺` at a fixed `y`, as a homomorphism into `𝓛_A((Λ_l ⊗ H) ⊗ A)`. -/
abbrev liPhi (Θ : CliffFamily H A l) (y : V l) : 𝒮 →⋆ᵍ 𝓛[A](liK l H ⊗ᴴ[A] A) :=
  (𝒦[A](liK l H ⊗ᴴ[A] A)).incl.comp ((liVal l A H).comp ((C0.ev _ y).comp Θ))

lemma li_compacts_bottFamily (Θ : CliffFamily H A l) (f : 𝒮) (x : V k) (y : V l)
    (Z₀ : 𝒦[C₀(V l, A)](ExtH k ⊗ᴴ[C₀(V l, A)] liF l A H))
    (hZ₀ : (Z₀ : 𝓛[C₀(V l, A)](ExtH k ⊗ᴴ[C₀(V l, A)] liF l A H)) =
      bottFamily k (F' := liF l A H) (liTheta Θ) f x) :
    (((coeffTwisted (C0.ev A y) (liK l H)).tensorLeft (ExtH k)).compacts Z₀ :
      𝓛[A](ExtH k ⊗ᴴ[A] (liK l H ⊗ᴴ[A] A))) = cliffBottSumHom x (liPhi Θ y) f := by
  have hφ : ∀ g, ((𝒦[C₀(V l, A)](liF l A H)).incl.comp (liTheta Θ)) g ∈
      𝒦[C₀(V l, A)](liF l A H) := fun g => (liTheta Θ g).2
  have hφ' : ∀ g, liPhi Θ y g = ((coeffTwisted (C0.ev A y) (liK l H)).compacts
      ⟨((𝒦[C₀(V l, A)](liF l A H)).incl.comp (liTheta Θ)) g, hφ g⟩ :
        𝓛[A](liK l H ⊗ᴴ[A] A)) := fun g =>
    congrArg Subtype.val ((piFam_liTheta Θ g y).symm.trans
      (li_famInv_eq_coeffCompacts (Y := V l) (D := A) (liK l H) (liTheta Θ g) y))
  have hZ : Z₀ = ⟨cliffBottSumHom x ((𝒦[C₀(V l, A)](liF l A H)).incl.comp (liTheta Θ)) f,
      cliffBottSumHom_mem_compacts x _ hφ f⟩ :=
    Subtype.ext (hZ₀.trans (li_bottFamily_eq Θ f x))
  rw [hZ]
  exact cliffBott_compacts_sumHom (coeffTwisted (C0.ev A y) (liK l H)) x _ hφ (liPhi Θ y) hφ' f

set_option maxHeartbeats 1000000 in
-- unification through the `C₀(ℝˡ, A)`-module structures is slow
lemma li_piFam_W (Θ : CliffFamily H A l) (f : 𝒮) (x : V k) (y : V l)
    (Z₀ : 𝒦[C₀(V l, A)](ExtH k ⊗ᴴ[C₀(V l, A)] liF l A H))
    (hZ₀ : (Z₀ : 𝓛[C₀(V l, A)](ExtH k ⊗ᴴ[C₀(V l, A)] liF l A H)) =
      bottFamily k (F' := liF l A H) (liTheta Θ) f x) :
    piFam (dcE k l H) ((liW k l A H).toIsometry.embCompacts Z₀) y =
      coeffVal k l A H (cliffBottFamily k Θ f (appendVec x y)) := by
  have h1 : piFam (dcE k l H) ((liW k l A H).toIsometry.embCompacts Z₀) y =
      coeffCompacts (C0.ev A y) (dcE k l H) ((liW k l A H).toIsometry.embCompacts Z₀) :=
    li_famInv_eq_coeffCompacts (Y := V l) (D := A) (dcE k l H) _ y
  have h2 := DFunLike.congr_fun (twistedCompacts_comp_embCompacts
    ((coeffTwisted (C0.ev A y) (liK l H)).tensorLeft (ExtH k))
    (coeffTwisted (C0.ev A y) (dcE k l H)) (liW k l A H).toIsometry (liWA k l A H).toIsometry
    (li_hW y)) Z₀
  have h4 : liPhi Θ y = (HilbTensor.assoc A (ExtH l) H A).symm.conj.comp (cliffBottFiber Θ y) :=
    GradedHom.ext fun g => EvenUnitary.embCompacts_toIsometry _ _
  have h5 : cliffBottSumHom x (liPhi Θ y) f = (HilbTensor.moduleUnitary A (ExtH k)
      (HilbTensor.assoc A (ExtH l) H A).symm).conj (cliffBottSumHom x (cliffBottFiber Θ y) f) := by
    rw [h4]
    exact (DFunLike.congr_fun (cliffBottSumHom_conj _ x _) f).symm
  have hL : (piFam (dcE k l H) ((liW k l A H).toIsometry.embCompacts Z₀) y).val =
      (coeffVal k l A H (cliffBottFamily k Θ f (appendVec x y))).val := by
   calc (piFam (dcE k l H) ((liW k l A H).toIsometry.embCompacts Z₀) y).val
      = ((liWA k l A H).toIsometry.embCompacts
          (((coeffTwisted (C0.ev A y) (liK l H)).tensorLeft (ExtH k)).compacts Z₀) :
          𝓛[A](dcE k l H ⊗ᴴ[A] A)) := congrArg Subtype.val (h1.trans h2)
    _ = (liWA k l A H).conj (cliffBottSumHom x (liPhi Θ y) f) :=
        (EvenUnitary.embCompacts_toIsometry _ _).trans
          (congrArg _ (li_compacts_bottFamily Θ f x y Z₀ hZ₀))
    _ = (liWA k l A H).conj ((HilbTensor.moduleUnitary A (ExtH k)
          (HilbTensor.assoc A (ExtH l) H A).symm).conj
            (cliffBottSumHom x (cliffBottFiber Θ y) f)) := congrArg _ h5
    _ = ((HilbTensor.moduleUnitary A (ExtH k) (HilbTensor.assoc A (ExtH l) H A).symm).trans
          (liWA k l A H)).conj (cliffBottSumHom x (cliffBottFiber Θ y) f) :=
        (EvenUnitary.conj_trans _ _ _).symm
    _ = ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).trans (dcAssoc k l A H).symm).conj
          (cliffBottSumHom x (cliffBottFiber Θ y) f) := li_conj_congr _ _ li_unitary_eq _
    _ = (dcAssoc k l A H).symm.conj ((cliffBottSumTensor A (H ⊗ᴴ[A] A) k l).conj
          (cliffBottSumHom x (cliffBottFiber Θ y) f)) := EvenUnitary.conj_trans _ _ _
    _ = _ := by
        rw [coe_coeffVal, incl_cliffBottFamily_apply]
        rfl
  exact Subtype.ext hL

/-- Vault `bott_dirac_left_inverse_proof`, Step 1: `𝖻⁻¹ Ψ^{Θ'} 𝖻 = Ψ^♮` for `Ψ = β^k Θ`. -/
theorem li_coeffForm_eq (Θ : CliffFamily H A l) :
    (C0.map (liW k l A H).conj).comp (bottFamily k (F' := liF l A H) (liTheta Θ)) =
      coeffForm (famDatum (cliffBottFamily k Θ)) := by
  refine GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => ?_
  have key : (liW k l A H).toIsometry.embCompacts
      ⟨bottFamily k (F' := liF l A H) (liTheta Θ) f x, bottFamily_mem_compacts _ f x⟩ =
      piFamInv (dcE k l H) (C0.map (coeffVal k l A H)
        (C0curry (famDatum (cliffBottFamily k Θ) f) x)) :=
    piFam_injective (ZeroAtInftyContinuousMap.ext fun y =>
      (li_piFam_W Θ f x y _ rfl).trans (DFunLike.congr_fun (piFam_piFamInv (Y := V l) (D := A)
        (K := dcE k l H) (C0.map (coeffVal k l A H)
          (C0curry (famDatum (cliffBottFamily k Θ) f) x))) y).symm)
  exact (EvenUnitary.embCompacts_toIsometry _ _).symm.trans (congrArg Subtype.val key)

end CoeffForm

/-! ### Step 2: the explicit lift `𝖻⁻¹ 𝖺⁻¹ η_t 𝖺 𝖻` with values in `K^G` -/

section Lift

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H : GHilb ℂ}

lemma li_isOdd_liS (j : Fin l) : IsOdd (liS (A := A) (H := H) j) :=
  ((isOdd_cliffOp _).map (HilbTensor.tensorOne ℂ (ExtH l) H)).map
    (HilbTensor.tensorOne C₀(V l, A) (liK l H) C₀(V l, A))

/-- `𝕎 (1 ⊗ (1 ⊗̂ S₀)) 𝕎⁻¹ = 1 ⊗ S`. -/
lemma li_ampU_idT (j : Fin l) :
    (ampU k (liW k l A H)).conj (idT (k := k) (HilbTensor.oneTensor C₀(V l, A) (ExtH k)
      (liF l A H) (liS (A := A) (H := H) j))) = idT (k := k) (gOp k l A H (V l) j) :=
  (ampU_conj_idT _ _).trans (congrArg idT (liW_conj_oneTensor j))

/-- The transported values `𝖻⁻¹ 𝖺⁻¹ η_t(f) 𝖺 𝖻` lie in `K^G` (for every real `t`). -/
theorem li_mem_dcKG (Θ : CliffFamily H A l) (t : ℝ) (f : 𝒮) :
    (ampU k (liW k l A H)).conj ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm.conj
      (etaL k (F' := liF l A H) (liTheta Θ) t f)) ∈ dcKG k l A H (V l) := by
  have hg : ∀ j, GradedCommutesWith ((ampU k (liW k l A H)).conj
      ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm.conj
        (etaL k (F' := liF l A H) (liTheta Θ) t f))) (idT (k := k) (gOp k l A H (V l) j)) :=
    fun j => (congrArg (GradedCommutesWith _) (li_ampU_idT j)).mp
      ((gradedCommutesWith_conj_etaL (k := k) (C := C₀(V l, A)) (F' := liF l A H) (liTheta Θ)
        (S := liS (A := A) (H := H) j) (Or.inr (li_isOdd_liS j))
        (fun f => li_gradedCommutesWith_theta Θ j f) t f).map (ampU k (liW k l A H)).conj)
  refine mem_compactCommutant.2 ⟨fun S hS => ?_, EvenUnitary.conj_mem_compacts _
    (EvenUnitary.conj_mem_compacts _ (etaL_mem_compacts k (liTheta Θ) t f))⟩
  obtain ⟨j, rfl | rfl⟩ := hS
  · exact hg j
  · have e : idT (k := k) (-gOp k l A H (V l) j) = -idT (k := k) (gOp k l A H (V l) j) :=
      map_neg (HilbTensor.oneTensor C₀(V l, A) (L2H k) (dcF k l A H (V l))) _
    exact (congrArg (GradedCommutesWith _) e.symm).mp (hg j).neg_right

/-- `t ↦ 𝖻⁻¹ 𝖺⁻¹ η_t 𝖺 𝖻`, a graded ⋆-homomorphism `𝒮 → K^G` for each real `t`. -/
def liEtaK (Θ : CliffFamily H A l) (t : ℝ) : 𝒮 →⋆ᵍ (dcKG k l A H (V l)).Carrier :=
  (dcKG k l A H (V l)).lift ((ampU k (liW k l A H)).conj.comp
    ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm.conj.comp
      (etaL k (F' := liF l A H) (liTheta Θ) t))) (li_mem_dcKG Θ t)

lemma li_continuousOn_etaK (Θ : CliffFamily H A l) (f : 𝒮) :
    ContinuousOn (fun t => (dcKG k l A H (V l)).incl (liEtaK (k := k) Θ t f)) (Set.Ici 0) :=
  ((ampU k (liW k l A H)).conj.continuous.comp
    (bridgeUnitary C₀(V l, A) (liF l A H) k).symm.conj.continuous).comp_continuousOn
      (continuousOn_etaL k (liTheta Θ) f)

/-- The lift `χ_t = 𝖻⁻¹ 𝖺⁻¹ η_t 𝖺 𝖻`, `t ≥ 1`, with values in `K^G`. -/
def liLift (Θ : CliffFamily H A l) : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG k l A H (V l)).Carrier) :=
  BoundedPath.ofHomFamily (fun t : Ray => liEtaK (k := k) Θ t) fun f =>
    GradedSubalgebra.continuous_iff.2 ((li_continuousOn_etaK Θ f).comp_continuous
      continuous_subtypeVal fun t => le_trans zero_le_one t.2)

set_option maxHeartbeats 1000000 in
-- unification through the `C₀(ℝˡ, A)`-module structures is slow
/-- Vault `bott_dirac_left_inverse_proof`, Step 2: `(χ_t)` is a lift of `σ^{Ψ^♮}`,
`Ψ = β^k Θ`, with values in `K^G`. -/
theorem li_isLift (Θ : CliffFamily H A l) :
    IsLift ((BoundedPath.map (dcKG k l A H (V l)).incl).comp (liLift (k := k) Θ))
      ((diracSystem k l A H (V l)).diracSum (coeffForm (famDatum (cliffBottFamily k Θ)))
        (coeffForm_mem_commutant _)) := by
  have h := (isLift_bottLift (k := k) (F' := liF l A H) (liTheta Θ)).map
    (ampU k (liW k l A H)).conj
  have e1 : (BoundedPath.map (ampU k (liW k l A H)).conj).comp
      ((BoundedPath.map (𝒦[C₀(V l, A)](L2FG C₀(V l, A)
        (ExtH k ⊗ᴴ[C₀(V l, A)] liF l A H) k)).incl).comp
        (bottLift k (F' := liF l A H) (liTheta Θ))) =
      (BoundedPath.map (dcKG k l A H (V l)).incl).comp (liLift (k := k) Θ) :=
    GradedHom.ext fun f => BoundedContinuousFunction.ext fun t =>
      congrArg (ampU k (liW k l A H)).conj (bottLift_apply (liTheta Θ) f t)
  have e2 := map_ampU_conj_comp_diracSum (cliffSystemOf k C₀(V l, A) (liF l A H))
    (liW k l A H) (bottFamily k (F' := liF l A H) (liTheta Θ)) (bottFamily_mem_commutant _)
    (conj_comp_mem_commutant _ _ (bottFamily_mem_commutant _))
  have e3 := li_diracSum_congr (li_map_cliffSystemOf (k := k) (l := l) (A := A) (H := H))
    (li_coeffForm_eq Θ) (conj_comp_mem_commutant _ _ (bottFamily_mem_commutant _))
    (coeffForm_mem_commutant _)
  rw [e1, e2, e3] at h
  exact h

end Lift

/-! ### Creation isometries and the Gaussian -/

section Creation

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F]

/-- The even isometry `x ↦ ξ ⊗ x`, `F → K ⊗ F`, for an even unit vector `ξ`. -/
def liCreate (ξ : K) (h1 : ⟪ξ, ξ⟫_[ℂ] = 1) (he : gradingOp (A := ℂ) ξ = ξ) :
    EvenIsometry B F (K ⊗ᴴ[B] F) where
  toLinearMap := InteriorTensor.tmulₗ (scalarHom B F) ξ
  map_smul_op' e a := (InteriorTensor.tmul_smul_op _ _ _ _).symm
  hinner_map' e e' := by
    change ⟪InteriorTensor.tmul (scalarHom B F) ξ e, InteriorTensor.tmul (scalarHom B F) ξ e'⟫_[B] =
      ⟪e, e'⟫_[B]
    rw [InteriorTensor.hinner_tmul, h1, scalarHom_apply_apply, one_smul]
  map_gradingOp' e := by
    change InteriorTensor.tmul (scalarHom B F) ξ (gradingOp (A := B) e) =
      gradingOp (A := B) (InteriorTensor.tmul (scalarHom B F) ξ e)
    rw [InteriorTensor.gradingOp_tmul, he]

@[simp] lemma liCreate_apply (ξ : K) (h1 : ⟪ξ, ξ⟫_[ℂ] = 1) (he : gradingOp (A := ℂ) ξ = ξ)
    (e : F) : liCreate (B := B) ξ h1 he e = HilbTensor.tmul B ξ e := rfl

end Creation

section Gauss

variable (k : ℕ)

/-- The normalized Gaussian `g ∈ L²(ℝᵏ)` (the Hermite function `h_0`). -/
abbrev liG : L2H k := Analysis.Hermite.hermiteLp (n := k) 0

/-- `e_∅ ∈ Λ_k`. -/
abbrev liE : ExtH k := Analysis.Exterior.basisVec (n := k) ∅

/-- `γ_k = g ⊗ e_∅`. -/
theorem li_gaussH_eq : Analysis.Oscillator.gaussH k =
    Analysis.OscFactor.embL (Analysis.Exterior.basisVec ∅) (Analysis.Hermite.hermiteLp 0) := by
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [(Analysis.Oscillator.gaussVec k).coeFn_toLp two_ne_zero MeasureTheory.volume,
    Analysis.OscFactor.coeFn_embL (Analysis.Exterior.basisVec ∅)
      (Analysis.Hermite.hermiteLp (n := k) 0),
    (Analysis.Hermite.hermite (n := k) 0).coeFn_toLp two_ne_zero MeasureTheory.volume]
    with y h1 h2 h3
  rw [Analysis.Oscillator.gaussH, h1, h2, Analysis.Hermite.hermiteLp, h3]
  exact Analysis.Oscillator.hermiteVec_apply _ _ y

lemma li_inner_liE : ⟪liE k, liE k⟫_[ℂ] = 1 := by
  change inner ℂ (Analysis.Exterior.basisVec (n := k) ∅) (Analysis.Exterior.basisVec ∅) = 1
  simp [Analysis.Exterior.basisVec]

lemma li_inner_liG : ⟪liG k, liG k⟫_[ℂ] = 1 := by
  have h := inner_embL_embL (k := k) (Analysis.Exterior.basisVec ∅)
    (Analysis.Exterior.basisVec ∅) (Analysis.Hermite.hermiteLp 0)
    (Analysis.Hermite.hermiteLp 0)
  rw [← li_gaussH_eq, show inner ℂ (Analysis.Exterior.basisVec (n := k) ∅)
    (Analysis.Exterior.basisVec ∅) = 1 from li_inner_liE k, mul_one] at h
  exact h.symm.trans (hinner_gaussHk k)

lemma li_even_liE : gradingOp (A := ℂ) (liE k) = liE k := by
  rw [dcExterior_gradingOp]
  change Analysis.Exterior.grading k (Analysis.Exterior.basisVec ∅) = _
  rw [Analysis.Exterior.grading_basisVec]
  simp

lemma li_even_liG : gradingOp (A := ℂ) (liG k) = liG k := rfl

variable (l : ℕ) (H : GHilb ℂ)

/-- The isometry `i' : Λ_l ⊗ H → L²(ℝᵏ) ⊗ (Λ_{k+l} ⊗ H)`, `μ ⊗ h ↦ g ⊗ (𝗃(e_∅ ⊗ μ) ⊗ h)`. -/
def liI2 : EvenIsometry ℂ (liK l H) (dcE' k l H) :=
  (liCreate (liG k) (li_inner_liG k) (li_even_liG k)).comp
    ((cliffBottSumTensor ℂ H k l).toIsometry.comp
      (liCreate (liE k) (li_inner_liE k) (li_even_liE k)))

/-- The isometry `i : H → H' = L²(ℝᵏ) ⊗ (Λ_k ⊗ H)`, `h ↦ g ⊗ (e_∅ ⊗ h)`. -/
def liIH : EvenIsometry ℂ H (dcH' k H) :=
  (liCreate (liG k) (li_inner_liG k) (li_even_liG k)).comp
    (liCreate (liE k) (li_inner_liE k) (li_even_liE k))

end Gauss

/-! ### The isometries at `s = 0` -/

section Iso0

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H : GHilb ℂ}

/-- The two packagings `extSumUnitary`, `cliffBottSumUnitary` of `𝗃` agree. -/
lemma li_extSum_eq (z : ExtH k ⊗ᴴ[ℂ] ExtH l) : extSumUnitary k l z = cliffBottSumUnitary k l z := by
  refine InteriorTensor.eq_of_tmul (scalarHom ℂ (ExtH l)) (f := fun z => extSumUnitary k l z)
    (g := fun z => cliffBottSumUnitary k l z) (EvenUnitary.continuous_coe _)
    (EvenUnitary.continuous_coe _) (fun u v => EvenUnitary.map_add _ u v)
    (fun u v => EvenUnitary.map_add _ u v) (fun a b => ?_) z
  change extSumUnitary k l (HilbTensor.tmul ℂ a b) = cliffBottSumUnitary k l (HilbTensor.tmul ℂ a b)
  rw [extSumUnitary_tmul, cliffBottSumUnitary_tmul']
  rfl

lemma li_extSum_symm (z : ExtH k ⊗ᴴ[ℂ] ExtH l) :
    (extSumUnitary k l).symm (cliffBottSumUnitary k l z) = z := by
  rw [← li_extSum_eq, EvenUnitary.symm_apply_apply]

lemma li_bridge_symm_gauss (x : liF l A H) :
    (bridgeUnitary C₀(V l, A) (liF l A H) k).symm (HilbTensor.tmul C₀(V l, A) (gaussHk k) x) =
      HilbTensor.tmul C₀(V l, A) (liG k) (HilbTensor.tmul C₀(V l, A) (liE k) x) :=
  (congrArg (fun z => (bridgeUnitary C₀(V l, A) (liF l A H) k).symm
      (HilbTensor.tmul C₀(V l, A) (show L2ExtH k from z) x)) (li_gaussH_eq k)).trans
    ((congrArg (bridgeUnitary C₀(V l, A) (liF l A H) k).symm
      (bridgeUnitary_tmul_tmul (liG k) (liE k) x).symm).trans
      ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm_apply_apply _))

lemma liI2_tmul (μ : ExtH l) (h : H) : liI2 k l H (HilbTensor.tmul ℂ μ h) =
    HilbTensor.tmul ℂ (liG k) (cliffBottSumTensor ℂ H k l
      (HilbTensor.tmul ℂ (liE k) (HilbTensor.tmul ℂ μ h))) := rfl

lemma liIH_apply (h : H) : liIH k H h =
    HilbTensor.tmul ℂ (liG k) (HilbTensor.tmul ℂ (liE k) h) := rfl

/-- `𝖺' (1 ⊗ 𝖻⁻¹) 𝖺⁻¹ j = i' ⊗ 1` on `F' = (Λ_l ⊗ H) ⊗ C` (`j = γ_k ⊗ ·`). -/
theorem li_iota : (dcAssocL k l A H (V l)).toIsometry.comp ((ampU k (liW k l A H)).toIsometry.comp
    ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm.toIsometry.comp
      (gaussIsometry k (liF l A H)))) =
    HilbTensor.isometryTensor C₀(V l, A) C₀(V l, A) (liI2 k l H) := by
  refine EvenIsometry.ext fun u => ?_
  refine InteriorTensor.eq_of_tmul_tmul_left (scalarHom ℂ H) (scalarHom C₀(V l, A) C₀(V l, A))
    (f := fun u => (dcAssocL k l A H (V l)).toIsometry.comp ((ampU k (liW k l A H)).toIsometry.comp
      ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm.toIsometry.comp
        (gaussIsometry k (liF l A H)))) u)
    (g := fun u => HilbTensor.isometryTensor C₀(V l, A) C₀(V l, A) (liI2 k l H) u)
    (EvenIsometry.continuous _) (EvenIsometry.continuous _)
    (fun u v => EvenIsometry.map_add _ u v) (fun u v => EvenIsometry.map_add _ u v)
    (fun μ h c => ?_) u
  change (dcAssocL k l A H (V l)) ((ampU k (liW k l A H))
      ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm (gaussIsometry k (liF l A H)
        (HilbTensor.tmul C₀(V l, A) (HilbTensor.tmul ℂ μ h) c)))) =
    HilbTensor.isometryTensor C₀(V l, A) C₀(V l, A) (liI2 k l H)
      (HilbTensor.tmul C₀(V l, A) (HilbTensor.tmul ℂ μ h) c)
  exact (congrArg (fun z => dcAssocL k l A H (V l) (ampU k (liW k l A H) z))
    (li_bridge_symm_gauss (HilbTensor.tmul C₀(V l, A) (HilbTensor.tmul ℂ μ h) c))).trans
    ((congrArg (dcAssocL k l A H (V l)) (HilbTensor.moduleUnitary_tmul C₀(V l, A)
      (liW k l A H) (liG k) _)).trans
    ((congrArg (fun z => dcAssocL k l A H (V l) (HilbTensor.tmul C₀(V l, A) (liG k) z))
      (liW_tmul (liE k) (HilbTensor.tmul ℂ μ h) c)).trans
    ((HilbTensor.assoc_symm_tmul_tmul C₀(V l, A) _ _ _).trans
      (HilbTensor.isometryTensor_tmul (B := C₀(V l, A)) (F := C₀(V l, A)) (liI2 k l H) _ c).symm)))

/-- The reshuffling unitary on the simple tensors `g ⊗ (𝗃(e_∅ ⊗ μ) ⊗ h)`. -/
lemma li_dcShuffle_tmul (μ : ExtH l) (h : H) :
    dcShuffle k l H (HilbTensor.tmul ℂ (liG k) (HilbTensor.tmul ℂ
      (cliffBottSumUnitary k l (HilbTensor.tmul ℂ (liE k) μ)) h)) =
      HilbTensor.tmul ℂ μ (HilbTensor.tmul ℂ (liG k) (HilbTensor.tmul ℂ (liE k) h)) := by
  rw [dcShuffle, EvenUnitary.trans_apply, EvenUnitary.trans_apply, EvenUnitary.trans_apply,
    HilbTensor.moduleUnitary_tmul, InteriorTensor.unitaryTensor_tmul, li_extSum_symm,
    HilbTensor.moduleUnitary_tmul, HilbTensor.assoc_tmul_tmul, HilbTensor.moduleUnitary_tmul,
    HilbTensor.flip_tmul_of_even ℂ (li_even_liE k)]
  exact HilbTensor.flip_tmul_of_even ℂ (H₁ := L2H k) (li_even_liG k) _ _

/-- `𝗏 (i' ⊗ 1) 𝖺⁻¹ = 1 ⊗ (i ⊗ 1)` on `Λ_l ⊗ (H ⊗ A)`. -/
theorem li_J : (dcV k l A H).toIsometry.comp ((HilbTensor.isometryTensor A A (liI2 k l H)).comp
      (HilbTensor.assoc A (ExtH l) H A).symm.toIsometry) =
    liOneTensorIso (ExtH l) (HilbTensor.isometryTensor A A (liIH k H)) := by
  refine EvenIsometry.ext fun u => ?_
  refine InteriorTensor.eq_of_tmul_tmul_right (scalarHom A A) (scalarHom A (H ⊗ᴴ[A] A))
    (f := fun u => (dcV k l A H).toIsometry.comp ((HilbTensor.isometryTensor A A
      (liI2 k l H)).comp (HilbTensor.assoc A (ExtH l) H A).symm.toIsometry) u)
    (g := fun u => liOneTensorIso (ExtH l) (HilbTensor.isometryTensor A A (liIH k H)) u)
    (EvenIsometry.continuous _) (EvenIsometry.continuous _)
    (fun u v => EvenIsometry.map_add _ u v) (fun u v => EvenIsometry.map_add _ u v)
    (fun μ h a => ?_) u
  change (dcV k l A H) (HilbTensor.isometryTensor A A (liI2 k l H)
      ((HilbTensor.assoc A (ExtH l) H A).symm
        (HilbTensor.tmul A μ (HilbTensor.tmul A h a)))) =
    liOneTensorIso (ExtH l) (HilbTensor.isometryTensor A A (liIH k H))
      (HilbTensor.tmul A μ (HilbTensor.tmul A h a))
  exact (congrArg (fun z => dcV k l A H (HilbTensor.isometryTensor A A (liI2 k l H) z))
      (HilbTensor.assoc_symm_tmul_tmul A μ h a)).trans
    ((congrArg (dcV k l A H) (HilbTensor.isometryTensor_tmul (B := A) (F := A) (liI2 k l H)
      (HilbTensor.tmul ℂ μ h) a)).trans
    ((congrArg (fun z => dcV k l A H (HilbTensor.tmul A (HilbTensor.tmul ℂ (liG k) z) a))
      (cliffBottSumTensor_tmul_tmul (A := ℂ) (F := H) (liE k) μ h)).trans
    ((congrArg (HilbTensor.assoc A (ExtH l) (dcH' k H) A)
      (InteriorTensor.unitaryTensor_tmul (scalarHom A A) (dcShuffle k l H) _ a)).trans
    ((congrArg (fun z => HilbTensor.assoc A (ExtH l) (dcH' k H) A (HilbTensor.tmul A z a))
      (li_dcShuffle_tmul μ h)).trans
    ((HilbTensor.assoc_tmul_tmul A μ _ a).trans
      ((liOneTensorIso_tmul (ExtH l) (HilbTensor.isometryTensor A A (liIH k H)) μ
        (HilbTensor.tmul A h a)).trans (congrArg (HilbTensor.tmul A μ)
          (HilbTensor.isometryTensor_tmul (B := A) (F := A) (liIH k H) h a))).symm)))))

end Iso0

/-! ### Steps 3–4: collapse at the level of `K(𝒞_l ⊗̂ A)` and identification -/

section Generic3

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E₁ E₂ E₃ E₄ E₅ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
  [CompleteSpace E₁] [GradedHilbertModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
  [CompleteSpace E₂] [GradedHilbertModule B E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul Bᵐᵒᵖ E₃] [CStarModule Bᵐᵒᵖ E₃]
  [CompleteSpace E₃] [GradedHilbertModule B E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] [SMul Bᵐᵒᵖ E₄] [CStarModule Bᵐᵒᵖ E₄]
  [CompleteSpace E₄] [GradedHilbertModule B E₄]
  [NormedAddCommGroup E₅] [NormedSpace ℂ E₅] [SMul Bᵐᵒᵖ E₅] [CStarModule Bᵐᵒᵖ E₅]
  [CompleteSpace E₅] [GradedHilbertModule B E₅]

lemma li_emb_comp2 (a : EvenIsometry B E₃ E₄) (b : EvenIsometry B E₂ E₃)
    (c : EvenIsometry B E₁ E₂) (X : 𝒦[B](E₁)) :
    a.embCompacts (b.embCompacts (c.embCompacts X)) = (a.comp (b.comp c)).embCompacts X := by
  rw [EvenIsometry.embCompacts_comp, EvenIsometry.embCompacts_comp]
  rfl

lemma li_emb_comp3 (a : EvenIsometry B E₄ E₅) (b : EvenIsometry B E₃ E₄)
    (c : EvenIsometry B E₂ E₃) (d : EvenIsometry B E₁ E₂) (X : 𝒦[B](E₁)) :
    a.embCompacts (b.embCompacts (c.embCompacts (d.embCompacts X))) =
      (a.comp (b.comp (c.comp d))).embCompacts X := by
  rw [EvenIsometry.embCompacts_comp, EvenIsometry.embCompacts_comp,
    EvenIsometry.embCompacts_comp]
  rfl

end Generic3

section PiFamIso

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {K K' : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K]
  [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]
  [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K'] [CStarModule ℂᵐᵒᵖ K']
  [CompleteSpace K'] [GradedHilbertModule ℂ K']

/-- `Π_{K'}((i ⊗ 1) T (i ⊗ 1)⋆)(y) = (i ⊗ 1) Π_K(T)(y) (i ⊗ 1)⋆`. -/
theorem li_piFam_isometryTensor (i : EvenIsometry ℂ K K')
    (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    piFam K' ((HilbTensor.isometryTensor C₀(Y, D) C₀(Y, D) i).embCompacts T) y =
      (HilbTensor.isometryTensor D D i).embCompacts (piFam K T y) :=
  (li_famInv_eq_coeffCompacts K' _ y).trans ((li_coeffCompacts_isometryTensor (C0.ev D y) i T).trans
    (congrArg _ (li_famInv_eq_coeffCompacts K T y).symm))

end PiFamIso

section Final

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] {H : GHilb ℂ}

/-- `φ_s = Θ_{H'}⁻¹ ∘ α̂ ∘ (𝖻⁻¹ 𝖺⁻¹ η_s 𝖺 𝖻)`, a cycle over `𝒞_l ⊗̂ A` for every `s ≥ 0`. -/
abbrev liPhiS (Θ : CliffFamily H A l) (s : ℝ) : 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A l](dcG k l A H) :=
  (alphaBridge k l A H).comp (liEtaK (k := k) Θ s)

/-- `s ↦ φ_s`, `s ∈ [0, 1]`, as a continuous family of cycles. -/
def liPhiFamily (Θ : CliffFamily H A l) : HomFamily 𝒮 (cliffCoeffAlg A l) (dcG k l A H) :=
  ⟨fun s => liPhiS (k := k) Θ s, fun f => continuous_subtypeVal.comp
    ((gradedHom_continuous (alphaBridge k l A H)).comp
      (GradedSubalgebra.continuous_iff.2 ((li_continuousOn_etaK Θ f).comp_continuous
        continuous_subtypeVal fun s => s.2.1)))⟩

/-- Step 3 (collapse): `s ↦ φ_s`, `s ∈ [0, 1]`, is a homotopy. -/
theorem li_homotopy (Θ : CliffFamily H A l) :
    K.mk (⟨dcG k l A H, liPhiS (k := k) Θ 0⟩ : KTheory.Cycle (cliffCoeffAlg A l)) =
      K.mk ⟨dcG k l A H, liPhiS (k := k) Θ 1⟩ :=
  K.mk_eq_mk.2 (Cycle.Equiv.of_homFamily (H := dcG k l A H) (liPhiFamily (k := k) Θ))

lemma li_assocL_zero (Θ : CliffFamily H A l) (f : 𝒮) :
    (dcAssocL k l A H (V l)).toIsometry.embCompacts
        (dcKGToCompacts k l A H (V l) (liEtaK (k := k) Θ 0 f)) =
      (HilbTensor.isometryTensor C₀(V l, A) C₀(V l, A) (liI2 k l H)).embCompacts
        (liTheta Θ f) := by
  have e1 : dcKGToCompacts k l A H (V l) (liEtaK (k := k) Θ 0 f) =
      (ampU k (liW k l A H)).toIsometry.embCompacts
        ((bridgeUnitary C₀(V l, A) (liF l A H) k).symm.toIsometry.embCompacts
          ((gaussIsometry k (liF l A H)).embCompacts (liTheta Θ f))) := by
    refine Subtype.ext ?_
    have e0 := DFunLike.congr_fun (eta_zero_eq_embCompacts k (liTheta Θ)) f
    refine Eq.trans ?_ (EvenUnitary.embCompacts_toIsometry _ _).symm
    refine congrArg (ampU k (liW k l A H)).conj (Eq.trans ?_
      (EvenUnitary.embCompacts_toIsometry _ _).symm)
    exact congrArg (bridgeUnitary C₀(V l, A) (liF l A H) k).symm.conj
      (congrArg Subtype.val e0)
  exact (congrArg _ e1).trans ((li_emb_comp3 _ _ _ _ _).trans
    (congrArg (fun j : EvenIsometry C₀(V l, A) _ _ => j.embCompacts (liTheta Θ f)) li_iota))

/-- Step 4 (identification): `φ_0 = (i ⊗ 1)_* ∘ Θ_H⁻¹ ∘ Θ`. -/
theorem li_phi_zero (Θ : CliffFamily H A l) :
    liPhiS (k := k) Θ 0 = (HilbTensor.isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l)
      (liIH k H)).embCompacts.comp (cliffFamilyCycleHom H A l Θ) := by
  refine GradedHom.ext fun f => (cliffBridge_bijective (dcH' k H) A l).1
    (ZeroAtInftyContinuousMap.ext fun y => ?_)
  have hrest : GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l)
      𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))
        (alphaHatHom k l A H (V l) (liEtaK (k := k) Θ 0 f) y) =
      (liOneTensorIso (ExtH l) (HilbTensor.isometryTensor A A (liIH k H))).embCompacts
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
          𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (Θ f y)) :=
    (congrArg (fun Z => (dcV k l A H).toIsometry.embCompacts (piFam (dcE' k l H) Z y))
      (li_assocL_zero Θ f)).trans
    ((congrArg (dcV k l A H).toIsometry.embCompacts
      (li_piFam_isometryTensor (liI2 k l H) (liTheta Θ f) y)).trans
    ((congrArg (fun W => (dcV k l A H).toIsometry.embCompacts
      ((HilbTensor.isometryTensor A A (liI2 k l H)).embCompacts W)) (piFam_liTheta Θ f y)).trans
    ((li_emb_comp2 _ _ _ _).trans
      (congrArg (fun j : EvenIsometry A _ _ => j.embCompacts _) li_J))))
  have hl : GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l)
      𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))
        (cliffBridge (dcH' k H) A l (liPhiS (k := k) Θ 0 f) y) =
      (liOneTensorIso (ExtH l) (HilbTensor.isometryTensor A A (liIH k H))).embCompacts
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
          𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (Θ f y)) :=
    (congrArg (fun F => GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l)
      𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)) (F y))
      (cliffBridge_cliffBridgeInv (alphaHatHom k l A H (V l) (liEtaK (k := k) Θ 0 f)))).trans
      hrest
  have hr : GradedSubalgebra.infIdealToIdeal (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l)
      𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))
        (cliffBridge (dcH' k H) A l ((HilbTensor.isometryTensor (cliffCoeffAlg A l)
          (cliffCoeffAlg A l) (liIH k H)).embCompacts (cliffFamilyCycleHom H A l Θ f)) y) =
      (liOneTensorIso (ExtH l) (HilbTensor.isometryTensor A A (liIH k H))).embCompacts
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
          𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (Θ f y)) :=
    (li_cliffBridge_iso (liIH k H) _ y).trans (congrArg (fun F => (liOneTensorIso (ExtH l)
      (HilbTensor.isometryTensor A A (liIH k H))).embCompacts
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
          𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (F y))) (cliffBridge_cliffBridgeInv (Θ f)))
  have h3 := congrArg Subtype.val (hl.trans hr.symm)
  exact GradedSubalgebra.ext h3

end Final

/-! ### The theorem -/

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- **The Dirac map inverts the Bott map from the left** (vault
`statements/bott_dirac_left_inverse.md`, family form): for an `l`-family `Θ` on `H`,
`J(β^k Θ) = [Θ]_l` in `K(𝒞_l ⊗̂ A)`. -/
theorem familyAlphaClass_cliffBottFamily {H : GHilb ℂ} (k : ℕ) {l : ℕ}
    (Θ : CliffFamily H A l) : familyAlphaClass (cliffBottFamily k Θ) = cliffFamilyClass Θ := by
  have h1 := cliffFamilyClass_alphaHat (famDatum (cliffBottFamily k Θ)) (li_isLift Θ)
    ⟨1, le_rfl⟩
  have h2 : cliffFamilyClass (alphaHat ((BoundedPath.eval (⟨1, le_rfl⟩ : Ray)).comp
      (liLift (k := k) Θ))) = K.mk ⟨dcG k l A H, liPhiS (k := k) Θ 1⟩ := rfl
  refine (h1.symm.trans h2).trans ?_
  rw [← li_homotopy Θ, li_phi_zero Θ]
  exact K.mk_embCompacts (G := GHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l))
    (G' := dcG k l A H) _ _

end IndexTheory.Bott
