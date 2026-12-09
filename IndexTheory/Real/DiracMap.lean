/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracConstruction
public import IndexTheory.Bott.DiracMap

@[expose] public section

/-!
# The Real Dirac map

Vault: `definitions/clifford_dirac_map.md`, `statements/clifford_dirac_map_well_defined.md`
(Real versions).

The Real class `J(Ψ) = rfamilyAlphaClass hΨ` of Real `(k+l)`-families is invariant under Real
unitaries (`rfamilyAlphaClass_conj`) and additive (`rfamilyAlphaClass_sum`); with homotopy
invariance and `J(0) = 0` (`Real/DiracConstruction.lean`) it descends to the **Real Dirac map**
`α^k_{l,A} : KR(𝒞_{k+l} ⊗̂ A) → KR(𝒞_l ⊗̂ A)` (`rdiracMap`, `rdiracMap_rcliffFamilyClass`),
compatible with `KR → K` (`forget_rdiracMap`).

The plain hom-level identities are reused (`dm_map_dmKappa_diracSumKG`, `dm_alphaHatHom_dmKappa`,
`dm_diracSumKG_sum`, `dm_map_embCompacts_sum`, `dm_T_alphaBridge_phi1`/`2`); only the Realness of
the transporting maps is added.
-/

noncomputable section

open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor
open Analysis.Exterior (V)

universe u

/-! ### Generic Realness lemmas -/

section Generic

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K] [RealHilbertModule ℂ K]
variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
  [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule B E] [RealHilbertModule B E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule B E'] [RealHilbertModule B E']

/-- `1 ⊗ J` is Real for Real `J`. -/
lemma isReal_liOneTensorIso {W : EvenIsometry B E E'} (hW : W.IsReal) :
    (liOneTensorIso K W).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom B E) (liOneTensorIso K W).toLinearMap
    (liOneTensorIso K W).continuous fun ξ x => by
      change liOneTensorIso K W (HilbTensor.tmul B _ _) =
        realOp (A := B) (liOneTensorIso K W (HilbTensor.tmul B ξ x))
      rw [liOneTensorIso_tmul, liOneTensorIso_tmul, hW, realOp_hilbTensor_tmul]

lemma isReal_tensorSumUnitary' {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁] [CompleteSpace F₁] [GradedHilbertModule B F₁]
    [RealHilbertModule B F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂]
    [CStarModule Bᵐᵒᵖ F₂] [CompleteSpace F₂] [GradedHilbertModule B F₂] [RealHilbertModule B F₂]
    {W : EvenUnitary B E (F₁ ⊕[B] F₂)} (hW : W.IsReal) : (tensorSumUnitary' K W).IsReal :=
  (isReal_moduleUnitary K hW).trans (isReal_sumUnitaryRight K)

/-- A corestriction of a Real homomorphism to a Real-invariant subalgebra is Real. -/
lemma isReal_subalgebraLift {L D : Type*} [NonUnitalCStarAlgebra L] [Grading L]
    [RealStructure L] [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]
    (S : GradedSubalgebra L) [S.RealInvariant] {φ : D →⋆ᵍ L} (hφ : φ.IsReal)
    (h : ∀ x, φ x ∈ S) : (S.lift φ h).IsReal :=
  (isRealHom_subalgebraLift (S := S) φ h (h := ⟨hφ⟩)).out

end Generic

/-! ### Unitary invariance -/

section Conj

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] {H H' : RGHilb ℂ}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

lemma isReal_dmWF {w : EvenUnitary ℂ H H'} (hw : w.IsReal) :
    (dmWF k l A Y (H := H.toGHilb) (H' := H'.toGHilb) w).IsReal :=
  InteriorTensor.isReal_unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A))
    (isReal_moduleUnitary (ExtH (k + l)) hw)

lemma isReal_dmKappa {w : EvenUnitary ℂ H H'} (hw : w.IsReal) :
    (dmKappa k l A Y (H := H.toGHilb) (H' := H'.toGHilb) w).IsReal := fun X =>
  Subtype.ext (isReal_unitaryConj (isReal_moduleUnitary (L2H k) (isReal_dmWF hw)) X.1)

lemma isReal_dmWH {w : EvenUnitary ℂ H H'} (hw : w.IsReal) :
    (dmWH k (H := H.toGHilb) (H' := H'.toGHilb) w).IsReal :=
  isReal_moduleUnitary (L2H k) (isReal_moduleUnitary (ExtH k) hw)

/-- Transport of the Real class `[α̂(χ_t)]_l` along a Real homomorphism `κ : K^G → K'^G`
intertwining the asymptotic graded sums and, through `α̂`, a Real unitary `w'`. -/
theorem rdm_alphaClass_eq_of_hom {Ψ : CliffDatum k l A H.toGHilb (V l)}
    {Ψ' : CliffDatum k l A H'.toGHilb (V l)} (hΨ : Ψ.IsReal) (hΨ' : Ψ'.IsReal)
    {w' : EvenUnitary ℂ (rdcH' k H) (rdcH' k H')} (hw' : w'.IsReal)
    {κ : (dcKG k l A H.toGHilb (V l)).Carrier →⋆ᵍ (dcKG k l A H'.toGHilb (V l)).Carrier}
    (hκ : κ.IsReal) (hσ : (AsymptoticAlgebra.map κ).comp (diracSumKG Ψ) = diracSumKG Ψ')
    (hα : ∀ X, alphaHatHom k l A H'.toGHilb (V l) (κ X) =
      C0.map (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w') l)
        (alphaHatHom k l A H.toGHilb (V l) X)) :
    ralphaClass hΨ' = ralphaClass hΨ := by
  obtain ⟨χt, hχ, hr⟩ := exists_isRealLift (isReal_diracSumKG hΨ)
  have h1 : IsLift ((BoundedPath.map κ).comp χt) (diracSumKG Ψ') :=
    (congrArg (IsLift ((BoundedPath.map κ).comp χt)) hσ).mp (hχ.map κ)
  have hr1 : ((BoundedPath.map κ).comp χt).IsReal := (isReal_boundedPathMap hκ).comp hr
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  have e : alphaHat ((BoundedPath.eval t).comp ((BoundedPath.map κ).comp χt)) =
      cliffFamilyConj (H := (rdcH' k H).toGHilb) (H' := (rdcH' k H').toGHilb) w'
        (alphaHat ((BoundedPath.eval t).comp χt)) :=
    GradedHom.ext fun f => hα (χt f t)
  have hc := (congrArg (fun φ => GradedHom.IsReal φ) e).mp
    (isReal_alphaHat ((isReal_boundedPathEval t).comp hr1))
  have s1 :=
    (rcliffFamilyClass_alphaHat (H := H') hΨ' (χt := (BoundedPath.map κ).comp χt)
      ((isLift_dcKG_iff Ψ' ((BoundedPath.map κ).comp χt)).2 h1) hr1 t).symm
  have s4 :=
    rcliffFamilyClass_alphaHat (H := H) hΨ (χt := χt) ((isLift_dcKG_iff Ψ χt).2 hχ) hr t
  exact s1.trans ((rcliffFamilyClass_congr (H := rdcH' k H') e _ hc).trans
    ((rcliffFamilyClass_conj (H := rdcH' k H) (H' := rdcH' k H') hw'
      (isReal_alphaHat ((isReal_boundedPathEval t).comp hr)) hc).trans s4))

/-- Real unitary invariance of `J` (descent hypothesis `h1`). -/
theorem rfamilyAlphaClass_conj {w : EvenUnitary ℂ H H'} (hw : w.IsReal)
    {Ψ : CliffFamily H.toGHilb A (k + l)} (hΨ : Ψ.IsReal)
    (hΨ' : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w Ψ).IsReal) :
    rfamilyAlphaClass hΨ' = rfamilyAlphaClass hΨ := by
  have e : famDatum (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w Ψ) =
      dmDatumConj k l w (famDatum Ψ) :=
    GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  have hd : (dmDatumConj k l w (famDatum Ψ)).IsReal :=
    (congrArg (fun φ => GradedHom.IsReal φ) e).mp (isReal_famDatum hΨ')
  exact (ralphaClass_congr e _ hd).trans (rdm_alphaClass_eq_of_hom (isReal_famDatum hΨ) hd
    (isReal_dmWH hw) (isReal_dmKappa hw) (dm_map_dmKappa_diracSumKG w _)
    (dm_alphaHatHom_dmKappa w))

end Conj

/-! ### Additivity -/

section Sum

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] {H H' : RGHilb ℂ}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

instance realInvariant_dcKG_sum :
    (dcKG k l A (H.toGHilb.sum H'.toGHilb) Y).RealInvariant :=
  realInvariant_dcKG (H := H.sum H')

variable (k l A H H' Y) in
lemma isReal_dmJL1 : (dmJL1 k l A H.toGHilb H'.toGHilb Y).IsReal :=
  isReal_liOneTensorIso (L2H k) (isReal_isometryTensor C₀(Y, A) C₀(Y, A)
    (isReal_liOneTensorIso (ExtH (k + l)) isReal_isometry_inl))

variable (k l A H H' Y) in
lemma isReal_dmJL2 : (dmJL2 k l A H.toGHilb H'.toGHilb Y).IsReal :=
  isReal_liOneTensorIso (L2H k) (isReal_isometryTensor C₀(Y, A) C₀(Y, A)
    (isReal_liOneTensorIso (ExtH (k + l)) isReal_isometry_inr))

variable (k l A H H' Y) in
lemma isReal_dmPhi1 : (dmPhi1 k l A H.toGHilb H'.toGHilb Y).IsReal :=
  isReal_subalgebraLift _ (GradedHom.IsReal.comp (fun _ => rfl)
    ((isReal_embCompacts (isReal_dmJL1 k l A H H' Y)).comp fun _ => rfl)) _

variable (k l A H H' Y) in
lemma isReal_dmPhi2 : (dmPhi2 k l A H.toGHilb H'.toGHilb Y).IsReal :=
  isReal_subalgebraLift _ (GradedHom.IsReal.comp (fun _ => rfl)
    ((isReal_embCompacts (isReal_dmJL2 k l A H H' Y)).comp fun _ => rfl)) _

variable (k l A H H') in
lemma isReal_dmT : (dmT k l A H.toGHilb H'.toGHilb).IsReal :=
  (InteriorTensor.isReal_unitaryTensor (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l))
    (isReal_tensorSumUnitary' (L2H k) (isReal_tensorSumUnitary' (ExtH k) fun _ => rfl))).trans
    (InteriorTensor.isReal_sumUnitary (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l)))

set_option maxHeartbeats 3000000 in
-- the carriers `H'_{H ⊕ H'} ⊗ (𝒞_l ⊗̂ A)` and their direct sums are unfolded in the matching
/-- Additivity of `J` (descent hypothesis `h3`). -/
theorem rfamilyAlphaClass_sum {Ψ : CliffFamily H.toGHilb A (k + l)} (hΨ : Ψ.IsReal)
    {Ψ' : CliffFamily H'.toGHilb A (k + l)} (hΨ' : Ψ'.IsReal)
    (hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) Ψ Ψ').IsReal) :
    rfamilyAlphaClass (H := H.sum H') hs = rfamilyAlphaClass hΨ + rfamilyAlphaClass hΨ' := by
  have key := dm_map_embCompacts_sum (diracSumKG (famDatum Ψ)) (diracSumKG (famDatum Ψ'))
    (diracSumKG (famDatum (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) Ψ Ψ')))
    (alphaBridge k l A H.toGHilb) (alphaBridge k l A H'.toGHilb)
    (alphaBridge k l A (H.toGHilb.sum H'.toGHilb)) (dmPhi1 k l A H.toGHilb H'.toGHilb (V l))
    (dmPhi2 k l A H.toGHilb H'.toGHilb (V l)) (dmT k l A H.toGHilb H'.toGHilb)
    (dm_diracSumKG_sum _ _ _ fun _ _ => rfl) dm_T_alphaBridge_phi1 dm_T_alphaBridge_phi2
  have hσs := (isReal_asymptoticMap (isReal_alphaBridge k l A (H.sum H'))).comp
    (isReal_diracSumKG (isReal_famDatum hs))
  exact (rcayleyClass_embCompacts (G := rdcG k l A (H.sum H'))
    (G' := (rdcG k l A H).sum (rdcG k l A H')) (isReal_dmT k l A H H').toIsometry hσs).symm.trans
    (rcayleyClass_add (G := rdcG k l A H) (G' := rdcG k l A H')
      ((isReal_asymptoticMap (isReal_alphaBridge k l A H)).comp
        (isReal_diracSumKG (isReal_famDatum hΨ)))
      ((isReal_asymptoticMap (isReal_alphaBridge k l A H')).comp
        (isReal_diracSumKG (isReal_famDatum hΨ'))) _ key)

end Sum

/-! ### The Real Dirac map -/

section DiracMap

variable (k l : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A]

/-- Vault `clifford_dirac_map_well_defined` (Real version). -/
theorem existsUnique_rdiracMap :
    ∃! α : KR (cliffCoeffAlg A (k + l)) →+ KR (cliffCoeffAlg A l),
      ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H] (Ψ : CliffFamily H.toGHilb A (k + l))
        (hΨ : Ψ.IsReal), α (rcliffFamilyClass H hΨ) = rfamilyAlphaClass hΨ :=
  rcliffFamilyClass_descent (fun _ _ _ hΨ => rfamilyAlphaClass hΨ)
    (fun _ _ _ _ _ hw _ hΨ hΨ' => rfamilyAlphaClass_conj hw hΨ hΨ')
    (fun _ _ Ψ hΨ hr => rfamilyAlphaClass_eq_of_homotopy Ψ hΨ hr)
    (fun H H' _ _ _ _ hΨ _ hΨ' hs => rfamilyAlphaClass_sum (H := H) (H' := H') hΨ hΨ' hs)
    (fun _ _ => rfamilyAlphaClass_zero)

/-- The **Real Dirac map** `α^k_{l,A} : KR(𝒞_{k+l} ⊗̂ A) → KR(𝒞_l ⊗̂ A)`. -/
def rdiracMap : KR (cliffCoeffAlg A (k + l)) →+ KR (cliffCoeffAlg A l) :=
  (existsUnique_rdiracMap k l A).exists.choose

variable {k l A}

theorem rdiracMap_rcliffFamilyClass {H : RGHilb ℂ} [TopologicalSpace.SeparableSpace H]
    {Ψ : CliffFamily H.toGHilb A (k + l)} (hΨ : Ψ.IsReal) :
    rdiracMap k l A (rcliffFamilyClass H hΨ) = rfamilyAlphaClass hΨ :=
  (existsUnique_rdiracMap k l A).exists.choose_spec H Ψ hΨ

lemma forget_rdiracMap_rcliffFamilyClass {H : RGHilb ℂ} [TopologicalSpace.SeparableSpace H]
    {Ψ : CliffFamily H.toGHilb A (k + l)} (hΨ : Ψ.IsReal) :
    KR.forget (rdiracMap k l A (rcliffFamilyClass H hΨ)) =
      diracMap k l A (KR.forget (rcliffFamilyClass H hΨ)) :=
  ((congrArg KR.forget (rdiracMap_rcliffFamilyClass hΨ)).trans
    (forget_rfamilyAlphaClass hΨ)).trans ((diracMap_cliffFamilyClass Ψ).symm.trans
      (congrArg (diracMap k l A) (forget_rcliffFamilyClass H hΨ).symm))

/-- `KR → K` intertwines the Real and the plain Dirac map. -/
theorem forget_rdiracMap (x : KR (cliffCoeffAlg A (k + l))) :
    KR.forget (rdiracMap k l A x) = diracMap k l A (KR.forget x) := by
  obtain ⟨Ψ, hΨ, rfl⟩ := rcliffFamilyClass_surjective A (k + l) x
  exact forget_rdiracMap_rcliffFamilyClass (H := RGHilb.of StdHilb) hΨ

end DiracMap

end IndexTheory.Real
