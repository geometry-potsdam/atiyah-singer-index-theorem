/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracMorphism
public import IndexTheory.Real.Inverse
public import IndexTheory.Bott.DiracClass

@[expose] public section

/-!
# The Real Dirac class

Vault: `definitions/dirac_class.md`, `statements/dirac_class_properties.md` (Real versions).

For an anti-Real Clifford system `δ` (`τ δ_j τ = -δ_j`) on a Real module `F` and a Real `Ψ`,
`σ^Ψ = φ^D ⋆ φ^Ψ` is Real, and the **Real Dirac class** is
`∂_δ(Ψ) = [L²(ℝᵏ) ⊗ F, σ^Ψ]_𝔄 ∈ KR(C)` (`rdiracClass`). It is computed by Real lifts
(`rdiracClass_eq`), invariant under Real homotopies and Real unitaries, additive, and identified
with Real Cayley classes transported by Real unitaries. The hom-level identities are the plain
ones (`map_ampU_comp_diracSumK`, `map_sumU_comp_diracSumK_apply`).
-/

noncomputable section

open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor

universe u

variable {k : ℕ}
variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  [RealStructure C]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F] [RealHilbertModule C F]

/-- `L²(ℝᵏ) ⊗ F` as a bundled Real module. -/
abbrev RL2FG (C : Type u) [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [Grading C] [RealStructure C] (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    [RealHilbertModule C F] (k : ℕ) : RGHilb C :=
  RGHilb.of (L2F C F k)

lemma rcayleyClass_congr' {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] [RealStructure B] {G : RGHilb B}
    {χ χ' : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)} (h : χ = χ') {hχ : χ.IsReal} {hχ' : χ'.IsReal} :
    rcayleyClass G hχ = rcayleyClass G hχ' := by subst h; rfl

/-! ### Realness of `σ^Ψ` -/

section Sum

variable {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal)
variable {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ.IsReal)
variable (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))

include hδ hΨ in
lemma isReal_diracSum : (δ.diracSum Ψ hc).IsReal :=
  isReal_gradedSum _ (isReal_diracAsymp hδ) (isReal_mulAsymp.comp hΨ)

include hδ hΨ in
lemma isReal_diracSumK : (δ.diracSumK Ψ hc hK).IsReal := fun f =>
  AsymptoticAlgebra.map_injective _ (ClosedStarIdeal.incl_injective _) <|
    ((GradedHom.comp_apply _ _ _).symm.trans
      (DFunLike.congr_fun (δ.map_incl_comp_diracSumK Ψ hc hK) (realConj f))).trans
    ((isReal_diracSum hδ hΨ hc f).trans ((congrArg realConj
      ((DFunLike.congr_fun (δ.map_incl_comp_diracSumK Ψ hc hK) f).symm.trans
        (GradedHom.comp_apply _ _ _))).trans
      (isReal_asymptoticMap (fun _ => rfl) _).symm))

/-- The **Real Dirac class** `∂_δ(Ψ) ∈ KR(C)`. -/
def rdiracClass : KR C :=
  rcayleyClass (RL2FG C F k) (isReal_diracSumK hδ hΨ hc hK)

lemma forget_rdiracClass : KR.forget (rdiracClass hδ hΨ hc hK) = δ.diracClass Ψ hc hK :=
  forget_rcayleyClass _ _

/-- The Real Dirac class is computed by every Real lift of `σ^Ψ` with values in `K`. -/
theorem rdiracClass_eq {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k))}
    (h : IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) (δ.diracSum Ψ hc))
    (hr : χt.IsReal) (t : Ray) :
    rdiracClass hδ hΨ hc hK = KR.mk (rliftCycle (RL2FG C F k) hr t) :=
  rcayleyClass_eq _ _ ((δ.isLift_diracSumK_iff Ψ hc hK χt).1 h) hr t

end Sum

theorem rdiracClass_congr {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal)
    {Ψ Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (h : Ψ = Ψ') (hΨ : Ψ.IsReal) (hΨ' : Ψ'.IsReal)
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hc' : ∀ f x, Ψ' f x ∈ δ.commutant) (hK' : ∀ f x, Ψ' f x ∈ 𝒦[C](F)) :
    rdiracClass hδ hΨ hc hK = rdiracClass hδ hΨ' hc' hK' := by
  subst h; rfl

/-- Real homotopy invariance. -/
theorem rdiracClass_eq_of_homotopy {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal)
    (Ψ : unitInterval → 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hΨ : ∀ f, Continuous fun s => Ψ s f)
    (hr : ∀ s, (Ψ s).IsReal) (hc : ∀ s f x, Ψ s f x ∈ δ.commutant)
    (hK : ∀ s f x, Ψ s f x ∈ 𝒦[C](F)) :
    rdiracClass hδ (hr 0) (hc 0) (hK 0) = rdiracClass hδ (hr 1) (hc 1) (hK 1) :=
  rcayleyClass_eq_of_homotopy (RL2FG C F k) (fun s => δ.diracSumK (Ψ s) (hc s) (hK s))
    (δ.continuous_diracSumK Ψ hΨ hc hK) (fun s => isReal_diracSumK hδ (hr s) (hc s) (hK s))

/-! ### Unitary invariance -/

section Conj

variable {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F']
  [CStarModule Cᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C F'] [RealHilbertModule C F']

/-- `1 ⊗ W` is Real for a Real even isometry `W`. -/
lemma isReal_moduleIsometry (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H]
    [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]
    {W : EvenIsometry C F F'} (hW : W.IsReal) : (moduleIsometry C H W).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom C F) (moduleIsometry C H W).toLinearMap
    (moduleIsometry C H W).continuous fun ξ x => by
      change moduleIsometry C H W (HilbTensor.tmul C _ _) =
        realOp (A := C) (moduleIsometry C H W (HilbTensor.tmul C ξ x))
      rw [moduleIsometry_tmul, moduleIsometry_tmul, hW, realOp_hilbTensor_tmul]

lemma isReal_moduleUnitary (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H]
    [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]
    {W : EvenUnitary C F F'} (hW : W.IsReal) : (moduleUnitary C H W).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom C F) (moduleUnitary C H W).toLinearMap
    (moduleUnitary C H W).toIsometry.continuous fun ξ x => by
      change moduleUnitary C H W (HilbTensor.tmul C _ _) =
        realOp (A := C) (moduleUnitary C H W (HilbTensor.tmul C ξ x))
      rw [moduleUnitary_tmul, moduleUnitary_tmul, hW, realOp_hilbTensor_tmul]

lemma isAntiReal_map {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal) {W : EvenUnitary C F F'}
    (hW : W.IsReal) : (δ.map W.conj (EvenUnitary.conj_one' W)).IsAntiReal := fun j => by
  rw [CliffordSystem.map_δ, ← isReal_unitaryConj hW, hδ j, map_neg]

/-- Real unitary invariance. -/
theorem rdiracClass_conj {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal) {W : EvenUnitary C F F'}
    (hW : W.IsReal) {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ.IsReal)
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hc' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ (δ.map W.conj (EvenUnitary.conj_one' W)).commutant)
    (hK' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ 𝒦[C](F')) :
    rdiracClass (isAntiReal_map hδ hW) ((isReal_C0map (isReal_unitaryConj hW)).comp hΨ) hc' hK' =
      rdiracClass hδ hΨ hc hK :=
  (rcayleyClass_congr' (map_ampU_comp_diracSumK δ W Ψ hc hK hc' hK').symm).trans
    (rcayleyClass_embCompacts (G := RL2FG C F k) (G' := RL2FG C F' k)
      (isReal_moduleUnitary (L2H k) hW).toIsometry (isReal_diracSumK hδ hΨ hc hK))

end Conj

/-! ### Carrier-independent form -/

/-- Real version of `cayleyClass_eq_diracClass_of_unitary`. -/
theorem rcayleyClass_eq_rdiracClass_of_unitary {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal)
    {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ.IsReal) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)) {G : RGHilb C} {U : EvenUnitary C G (L2F C F k)}
    (hU : U.IsReal) {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[C](G)} (hχ : χ.IsReal)
    (h : (AsymptoticAlgebra.map (U.conj.comp (𝒦[C](G)).incl)).comp χ = δ.diracSum Ψ hc) :
    rcayleyClass G hχ = rdiracClass hδ hΨ hc hK :=
  (rcayleyClass_embCompacts (G := G) (G' := RL2FG C F k) hU.toIsometry hχ).symm.trans
    (rcayleyClass_congr' (δ.map_embCompacts_comp_eq_diracSumK Ψ hc hK (G := G.toGHilb) U χ h))

/-! ### Additivity -/

section Sum

variable {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F']
  [CStarModule Cᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C F'] [RealHilbertModule C F']

lemma realConj_blockDiag (S : 𝓛[C](F)) (T : 𝓛[C](F')) :
    realConj (S.blockDiag T) = (realConj S).blockDiag (realConj T) :=
  Adjointable.ext fun x => by
    rw [realConj_adjointable_apply, realOp_directSum]
    exact HilbertModules.DirectSum.ext rfl rfl

/-- Vault `direct_sums_of_cycles` (Real version): `(S, T) ↦ S ⊕ T` is Real for the componentwise
Real structure on `𝓛_C(F) × 𝓛_C(F')`. -/
theorem isReal_blockDiagHom : (blockDiagHom C F F').IsReal := fun p => by
  change (realConj p.1).blockDiag (realConj p.2) = realConj (p.1.blockDiag p.2)
  rw [realConj_blockDiag]

lemma isAntiReal_sum {δ : CliffordSystem k C F} {δ' : CliffordSystem k C F'}
    (hδ : δ.IsAntiReal) (hδ' : δ'.IsAntiReal) : (δ.sum δ').IsAntiReal := fun j => by
  change realConj ((δ.δ j).blockDiag (δ'.δ j)) = -((δ.δ j).blockDiag (δ'.δ j))
  rw [realConj_blockDiag, hδ j, hδ' j]
  exact Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl

lemma isReal_sumC0 {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} {Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F'))}
    (hΨ : Ψ.IsReal) (hΨ' : Ψ'.IsReal) : (sumC0 Ψ Ψ').IsReal := fun f =>
  ZeroAtInftyContinuousMap.ext fun x => by
    change blockDiagHom C F F' (Ψ (realConj f) x, Ψ' (realConj f) x) =
      realConj ((Ψ f x).blockDiag (Ψ' f x))
    rw [realConj_blockDiag, hΨ, hΨ']; rfl

lemma isReal_sumUnitaryRight (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H]
    [RealHilbertModule ℂ H] : (sumUnitaryRight C H F F').IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom C (F ⊕[C] F'))
    (sumUnitaryRight C H F F').toLinearMap (sumUnitaryRight C H F F').toIsometry.continuous
    fun ξ x => by
      change sumUnitaryRight C H F F' (HilbTensor.tmul C _ _) =
        realOp (A := C) (sumUnitaryRight C H F F' (HilbTensor.tmul C ξ x))
      rw [sumUnitaryRight_tmul, sumUnitaryRight_tmul, realOp_directSum]
      exact HilbertModules.DirectSum.ext (realOp_hilbTensor_tmul _ _).symm
        (realOp_hilbTensor_tmul _ _).symm

set_option maxHeartbeats 1000000 in
-- the carriers `RGHilb.sum` and `⊕[C]` are unified through their instances
/-- Real additivity: `∂_{δ ⊕ δ'}(Ψ ⊕ Ψ') = ∂_δ(Ψ) + ∂_{δ'}(Ψ')`. -/
theorem rdiracClass_sum {δ : CliffordSystem k C F} {δ' : CliffordSystem k C F'}
    (hδ : δ.IsAntiReal) (hδ' : δ'.IsAntiReal) {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))}
    {Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F'))} (hΨ : Ψ.IsReal) (hΨ' : Ψ'.IsReal)
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant)
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)) (hK' : ∀ f x, Ψ' f x ∈ 𝒦[C](F'))
    (hcs : ∀ f x, sumC0 Ψ Ψ' f x ∈ (δ.sum δ').commutant)
    (hKs : ∀ f x, sumC0 Ψ Ψ' f x ∈ 𝒦[C](F ⊕[C] F')) :
    rdiracClass (isAntiReal_sum hδ hδ') (isReal_sumC0 hΨ hΨ') hcs hKs =
      rdiracClass hδ hΨ hc hK + rdiracClass hδ' hΨ' hc' hK' := by
  have hU := isReal_sumUnitaryRight (C := C) (F := F) (F' := F') (L2H k)
  have hσ := isReal_diracSumK (isAntiReal_sum hδ hδ') (isReal_sumC0 hΨ hΨ') hcs hKs
  exact (rcayleyClass_embCompacts (G := RL2FG C (F ⊕[C] F') k)
    (G' := (RL2FG C F k).sum (RL2FG C F' k)) hU.toIsometry hσ).symm.trans
    (rcayleyClass_add (isReal_diracSumK hδ hΨ hc hK) (isReal_diracSumK hδ' hΨ' hc' hK') _
      (map_sumU_comp_diracSumK_apply δ δ' hc hc' hK hK' hcs hKs))

end Sum

end IndexTheory.Real
