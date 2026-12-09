/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracFamilyFormula
public import IndexTheory.Real.BottFamily
public import IndexTheory.Bott.DiracConstruction

@[expose] public section

/-!
# The Real Clifford–Dirac construction

Vault: `definitions/clifford_dirac_construction.md`,
`statements/clifford_dirac_construction_properties.md` (Real versions).

For a Real Hilbert space `H` all ingredients of the construction `Ψ ↦ [α̂(χ_t)]_l` are Real:
the currying and `Π_K`, the coefficient form `Ψ^♮` (`isReal_coeffForm`), the Clifford system
`δ_j = (iĉ(e_j) ⊗ 1) ⊗ 1`, which is anti-Real (`isAntiReal_diracSystem`), the algebra `K^G`
(Real-invariant, `realInvariant_dcKG`), `σ^{Ψ^♮}` in `𝔄(K^G)` (`isReal_diracSumKG`), the
reshuffling `𝗏` and `α̂` (`isReal_alphaHatHom`, `isReal_alphaBridge`).

* `ralphaClass hΨ ∈ KR(𝒞_l ⊗̂ A)`, the Real class `[α̂(χ_t)]_l` of a Real Clifford datum, computed
  by every Real lift (`rcliffFamilyClass_alphaHat`); homotopy invariance and `ralphaClass 0 = 0`.
* `rfamilyAlphaClass hΨ = J(Ψ)` for a Real `(k+l)`-family.
-/

noncomputable section

open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor
open Analysis.Exterior (V stdVec)
open IndexTheory.Real.Exterior (conjΛ)

universe u

/-! ### `𝗃 : Λ_k ⊗ Λ_l ≅ Λ_{k+l}` -/

variable (k l : ℕ) in
lemma isReal_extSumUnitary : (extSumUnitary k l).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom ℂ (ExtH l))
    (extSumUnitary k l).toLinearMap (extSumUnitary k l).toIsometry.continuous
    fun a b => by
      change extSumUnitary k l (HilbTensor.tmul ℂ _ _) =
        realOp (A := ℂ) (extSumUnitary k l (HilbTensor.tmul ℂ a b))
      rw [extSumUnitary_tmul, extSumUnitary_tmul]
      exact (conjΛ_sumMap_tmul _ _).symm

/-! ### Currying and `Π_K` -/

section PiFam

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalCStarAlgebra D]
  [Grading D] [RealStructure D]

lemma isReal_C0curry : (C0curry : C₀(X × Y, D) →⋆ᵍ C₀(X, C₀(Y, D))).IsReal := fun _ => rfl

variable [T2Space Y] [LocallyCompactSpace Y] [PartialOrder D] [StarOrderedRing D]
  (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K] [RealHilbertModule ℂ K]

lemma isReal_piFam : (piFam (Y := Y) (D := D) K).IsReal :=
  isReal_famInv.comp (isReal_embCompacts (isReal_stdUnitary K).toIsometry)

lemma isReal_piFamInv : (piFamInv (Y := Y) (D := D) K).IsReal :=
  (isReal_embCompacts (isReal_stdUnitary K).symm.toIsometry).comp isReal_famHom

end PiFam

/-! ### The coefficient form, the Clifford system and `K^G` -/

section Datum

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] {H : RGHilb ℂ}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

variable (k l A H) in
lemma isReal_coeffVal : (coeffVal k l A H.toGHilb).IsReal :=
  (isReal_embCompacts (isReal_hilbAssoc A (ExtH (k + l)) H A).symm.toIsometry).comp
    (isReal_infIdealToIdeal _ _)

variable (k l A H Y) in
lemma isReal_coeffFormHom : (coeffFormHom k l A H.toGHilb Y).IsReal :=
  (isReal_C0map (GradedHom.IsReal.comp (show (𝒦[C₀(Y, A)](dcF k l A H.toGHilb Y)).incl.IsReal
    from fun _ => rfl) ((isReal_piFamInv (dcE k l H.toGHilb)).comp
      (isReal_C0map (isReal_coeffVal k l A H))))).comp isReal_C0curry

lemma isReal_coeffForm {Ψ : CliffDatum k l A H.toGHilb Y} (hΨ : Ψ.IsReal) :
    (coeffForm Ψ).IsReal :=
  (isReal_coeffFormHom k l A H Y).comp hΨ

variable (k l A H Y) in
lemma realConj_dcRho (X : 𝓛[ℂ](ExtH (k + l))) :
    realConj (dcRho k l A H.toGHilb Y X) = dcRho k l A H.toGHilb Y (realConj X) :=
  (isReal_tensorOne (B := C₀(Y, A)) (dcE k l H.toGHilb) C₀(Y, A) _).symm.trans
    (congrArg (tensorOne C₀(Y, A) (dcE k l H.toGHilb) C₀(Y, A))
      (isReal_tensorOne (B := ℂ) (ExtH (k + l)) H X).symm)

variable (k l A H Y) in
/-- `δ_j = (iĉ(e_j) ⊗ 1) ⊗ 1` is anti-Real. -/
lemma isAntiReal_diracSystem : (diracSystem k l A H.toGHilb Y).IsAntiReal := fun j => by
  rw [diracSystem_δ, realConj_dcRho, dcCliff, realConj_smul, Bott.realConj_cliffOp,
    Complex.conj_I, neg_smul, map_neg]

lemma realConj_gOp (j : Fin l) : realConj (gOp k l A H.toGHilb Y j) = gOp k l A H.toGHilb Y j :=
  (realConj_dcRho k l A H Y _).trans (congrArg _ (Bott.realConj_cliffOp _))

instance realInvariant_dcKG : (dcKG k l A H.toGHilb Y).RealInvariant := by
  haveI : ∀ h1 h2, (GradedSubalgebra.gradedCommutant (idT (k := k) '' cliffG k l A H.toGHilb Y)
      h1 h2).RealInvariant := fun h1 h2 =>
    realInvariant_gradedCommutant h1 h2 fun _ ⟨S, hS, e⟩ => ⟨realConj S, by
      obtain ⟨j, rfl | rfl⟩ := hS
      · exact ⟨j, Or.inl (realConj_gOp j)⟩
      · exact ⟨j, Or.inr (by rw [realConj_neg, realConj_gOp])⟩, e ▸ (realConj_idT S).symm⟩
  exact realInvariant_infIdeal _ _

lemma isReal_diracSumKG {Ψ : CliffDatum k l A H.toGHilb Y} (hΨ : Ψ.IsReal) :
    (diracSumKG Ψ).IsReal := fun f =>
  AsymptoticAlgebra.map_injective _ GradedSubalgebra.incl_injective <|
    ((GradedHom.comp_apply _ _ _).symm.trans
      (DFunLike.congr_fun (map_incl_comp_diracSumKG Ψ) (realConj f))).trans
    ((isReal_diracSum (isAntiReal_diracSystem k l A H Y) (isReal_coeffForm hΨ) _ f).trans
      ((congrArg realConj ((DFunLike.congr_fun (map_incl_comp_diracSumKG Ψ) f).symm.trans
        (GradedHom.comp_apply _ _ _))).trans (isReal_asymptoticMap (fun _ => rfl) _).symm))

end Datum

/-! ### The reshuffling `𝗏` and `α̂` -/

section AlphaHat

variable (k l : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] (H : RGHilb ℂ)
  (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- `H' = L²(ℝᵏ) ⊗ (Λ_k ⊗ H)` as a Real Hilbert space. -/
abbrev rdcH' : RGHilb ℂ := ⟨dcH' k H.toGHilb⟩

/-- The carrier `H' ⊗ (𝒞_l ⊗̂ A)` as a Real module. -/
abbrev rdcG : RGHilb (cliffCoeffAlg A l) := ⟨dcG k l A H.toGHilb⟩

lemma isReal_dcShuffle : (dcShuffle k l H.toGHilb).IsReal :=
  (isReal_moduleUnitary (L2H k) (InteriorTensor.isReal_unitaryTensor (scalarHom ℂ H)
    (isReal_extSumUnitary k l).symm)).trans
  ((isReal_moduleUnitary (L2H k) (isReal_hilbAssoc ℂ (ExtH k) (ExtH l) H)).trans
  ((isReal_moduleUnitary (L2H k) (isReal_flipUnitary ℂ (ExtH k) (ExtH l) H)).trans
    (isReal_flipUnitary ℂ (L2H k) (ExtH l) (ExtH k ⊗ᴴ[ℂ] H))))

lemma isReal_dcV : (dcV k l A H.toGHilb).IsReal :=
  (InteriorTensor.isReal_unitaryTensor (scalarHom A A) (isReal_dcShuffle k l H)).trans
    (isReal_hilbAssoc A (ExtH l) (rdcH' k H) A)

lemma isReal_alphaHatK : (alphaHatK k l A H.toGHilb Y).IsReal :=
  (isReal_C0map (isReal_embCompacts (isReal_dcV k l A H).toIsometry)).comp
    ((isReal_piFam (dcE' k l H.toGHilb)).comp (isReal_embCompacts
      (isReal_hilbAssoc C₀(Y, A) (L2H k) (dcE k l H.toGHilb) C₀(Y, A)).symm.toIsometry))

lemma isReal_alphaHatHom : (alphaHatHom k l A H.toGHilb Y).IsReal :=
  isReal_C0liftSub _ ((isReal_C0map (fun _ => rfl)).comp
    ((isReal_alphaHatK k l A H Y).comp fun _ => rfl))

lemma isReal_alphaBridge : (alphaBridge k l A H.toGHilb).IsReal :=
  (isReal_cliffBridgeInv (rdcH' k H) A l).comp (isReal_alphaHatHom k l A H (V l))

end AlphaHat

/-! ### The Real class `[α̂(χ_t)]_l` -/

section Class

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] {H : RGHilb ℂ}

lemma isReal_alphaHat {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {χ : 𝒮 →⋆ᵍ (dcKG k l A H.toGHilb Y).Carrier} (hχ : χ.IsReal) : (alphaHat χ).IsReal :=
  (isReal_alphaHatHom k l A H Y).comp hχ

/-- The Real class `[α̂(χ_t)]_l ∈ KR(𝒞_l ⊗̂ A)` of a Real Clifford datum of type `(k, l; ℝˡ)`. -/
def ralphaClass {Ψ : CliffDatum k l A H.toGHilb (V l)} (hΨ : Ψ.IsReal) : KR (cliffCoeffAlg A l) :=
  rcayleyClass (rdcG k l A H)
    ((isReal_asymptoticMap (isReal_alphaBridge k l A H)).comp (isReal_diracSumKG hΨ))

lemma forget_ralphaClass {Ψ : CliffDatum k l A H.toGHilb (V l)} (hΨ : Ψ.IsReal) :
    KR.forget (ralphaClass hΨ) = alphaClass Ψ :=
  forget_rcayleyClass _ _

lemma ralphaClass_congr {Ψ Ψ' : CliffDatum k l A H.toGHilb (V l)} (h : Ψ = Ψ') (hΨ : Ψ.IsReal)
    (hΨ' : Ψ'.IsReal) : ralphaClass hΨ = ralphaClass hΨ' := by
  subst h; rfl

/-- `[α̂(χ_t)]_l` is the Real class `ralphaClass hΨ` for every Real lift `(χ_t)` and time `t`. -/
theorem rcliffFamilyClass_alphaHat {Ψ : CliffDatum k l A H.toGHilb (V l)} (hΨ : Ψ.IsReal)
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG k l A H.toGHilb (V l)).Carrier)}
    (h : IsLift ((BoundedPath.map (dcKG k l A H.toGHilb (V l)).incl).comp χt)
      ((diracSystem k l A H.toGHilb (V l)).diracSum (coeffForm Ψ) (coeffForm_mem_commutant Ψ)))
    (hr : χt.IsReal) (t : Ray) :
    rcliffFamilyClass (rdcH' k H)
      (isReal_alphaHat ((isReal_boundedPathEval t).comp hr)) = ralphaClass hΨ :=
  (congrArg KR.mk (RCycle.mk_congr (E := rdcG k l A H) (GradedHom.ext fun _ => rfl) _
    ((isReal_boundedPathEval t).comp ((isReal_boundedPathMap (isReal_alphaBridge k l A H)).comp
      hr)))).trans (rcayleyClass_eq (rdcG k l A H) _
    (((isLift_dcKG_iff Ψ χt).1 h).map (alphaBridge k l A H.toGHilb))
    ((isReal_boundedPathMap (isReal_alphaBridge k l A H)).comp hr) t).symm

/-- Real homotopy invariance. -/
theorem ralphaClass_eq_of_homotopy (Ψ : unitInterval → CliffDatum k l A H.toGHilb (V l))
    (hΨ : ∀ f, Continuous fun s => Ψ s f) (hr : ∀ s, (Ψ s).IsReal) :
    ralphaClass (hr 0) = ralphaClass (hr 1) :=
  rcayleyClass_eq_of_homotopy (rdcG k l A H)
    (fun s => (AsymptoticAlgebra.map (alphaBridge k l A H.toGHilb)).comp (diracSumKG (Ψ s)))
    (fun f => (gradedHom_continuous (AsymptoticAlgebra.map (alphaBridge k l A H.toGHilb))).comp
      (continuous_diracSumKG Ψ hΨ f))
    (fun s => (isReal_asymptoticMap (isReal_alphaBridge k l A H)).comp (isReal_diracSumKG (hr s)))

theorem ralphaClass_zero :
    ralphaClass (Ψ := (0 : CliffDatum k l A H.toGHilb (V l))) (fun _ => realConj_zero.symm) =
      0 :=
  (rcayleyClass_congr' ((congrArg (GradedHom.comp _) diracSumKG_zero).trans
    (dcComp_zero _))).trans (rcayleyClass_zero _)

lemma isReal_famDatum {Ψ : CliffFamily H.toGHilb A (k + l)} (hΨ : Ψ.IsReal) :
    (famDatum Ψ).IsReal :=
  (isReal_C0pullbackHomeomorph _).comp hΨ

/-- The Real class `J(Ψ) ∈ KR(𝒞_l ⊗̂ A)` of a Real `(k+l)`-family. -/
def rfamilyAlphaClass {Ψ : CliffFamily H.toGHilb A (k + l)} (hΨ : Ψ.IsReal) :
    KR (cliffCoeffAlg A l) :=
  ralphaClass (isReal_famDatum hΨ)

lemma forget_rfamilyAlphaClass {Ψ : CliffFamily H.toGHilb A (k + l)} (hΨ : Ψ.IsReal) :
    KR.forget (rfamilyAlphaClass hΨ) = familyAlphaClass Ψ :=
  forget_ralphaClass _

theorem rfamilyAlphaClass_eq_of_homotopy (Ψ : unitInterval → CliffFamily H.toGHilb A (k + l))
    (hΨ : ∀ f, Continuous fun s => Ψ s f) (hr : ∀ s, (Ψ s).IsReal) :
    rfamilyAlphaClass (hr 0) = rfamilyAlphaClass (hr 1) :=
  ralphaClass_eq_of_homotopy (fun s => famDatum (Ψ s))
    (fun f => (gradedHom_continuous (C0.pullbackHomeomorph _ (appendHomeo k l))).comp (hΨ f))
    (fun s => isReal_famDatum (hr s))

theorem rfamilyAlphaClass_zero :
    rfamilyAlphaClass (Ψ := (0 : CliffFamily H.toGHilb A (k + l)))
      (fun _ => realConj_zero.symm) = 0 :=
  (ralphaClass_congr (dcComp_zero _) _ _).trans ralphaClass_zero

end Class

end IndexTheory.Real
