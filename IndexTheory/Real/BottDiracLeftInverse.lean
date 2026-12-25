/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracMap
public import IndexTheory.Real.DiracBott
public import IndexTheory.Bott.BottDiracLeftInverse

@[expose] public section

/-!
# The Real Dirac map is a left inverse of the Real Bott map

Vault: `statements/bott_dirac_left_inverse.md` (Real version), family form: for a Real
`l`-family `Θ` on a Real Hilbert space `H`, `J(β^k Θ) = [Θ]_l` in `KR(𝒞_l ⊗̂ A)`
(`rfamilyAlphaClass_rcliffBottFamily`), hence `α^k_{l,A} ∘ β^k_{l,A} = id` on `KR(𝒞_l ⊗̂ A)`
(`rdiracMap_rcliffBottHom`).

The plain proof (`Bott/BottDiracLeftInverse.lean`) is reused: the Bott datum `Θ'` (`liTheta`), the
unitary `𝖻⁻¹` (`liW`), the lift `χ_t` (`liLift`), the homotopy `s ↦ φ_s` (`liPhiFamily`) and the
isometry `i : h ↦ g ⊗ (e_∅ ⊗ h)` (`liIH`) are all Real (the Gaussian `g` and `e_∅` are real
vectors), so the plain identities `li_isLift`, `li_phi_zero` give the Real statement.
-/

noncomputable section

open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor MeasureTheory
open Analysis.Exterior (V)

universe u

/-! ### Real unit vectors -/

section Creation

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K] [RealHilbertModule ℂ K]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]

/-- `x ↦ ξ ⊗ x` is Real for a real vector `ξ`. -/
lemma isReal_liCreate (ξ : K) (h1 : ⟪ξ, ξ⟫_[ℂ] = 1) (he : gradingOp (A := ℂ) ξ = ξ)
    (hξ : realOp (A := ℂ) ξ = ξ) : (liCreate (B := B) (F := F) ξ h1 he).IsReal := fun x => by
  change HilbTensor.tmul B ξ (realOp (A := B) x) = realOp (A := B) (HilbTensor.tmul B ξ x)
  rw [realOp_hilbTensor_tmul, hξ]

variable (k : ℕ)

/-- The Gaussian `g = h_0` is real. -/
lemma realOp_liG : realOp (A := ℂ) (liG k) = liG k := by
  change (star ((Analysis.Hermite.hermite (n := k) 0).toLp 2 volume : L2 k) : L2 k) =
    (Analysis.Hermite.hermite (n := k) 0).toLp 2 volume
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star ((Analysis.Hermite.hermite (n := k) 0).toLp 2 volume : L2 k),
    (Analysis.Hermite.hermite (n := k) 0).coeFn_toLp two_ne_zero volume] with y h1 h2
  rw [h1, Pi.star_apply, h2]
  exact Oscillator.conj_hermite 0 y

/-- `e_∅` is real. -/
lemma realOp_liE : realOp (A := ℂ) (liE k) = liE k :=
  (Bott.realOp_extH _).trans (Exterior.conjΛ_basisVec _)

variable (H : RGHilb ℂ)

lemma isReal_liIH : (liIH k H.toGHilb).IsReal :=
  (isReal_liCreate _ _ _ (realOp_liG k)).comp (isReal_liCreate _ _ _ (realOp_liE k))

end Creation

/-! ### The Bott datum, `𝖻⁻¹` and the lift -/

section Lift

variable {k l : ℕ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A]

variable (l A) in
/-- `F' = (Λ_l ⊗ H) ⊗ C₀(ℝˡ, A)` as a Real module. -/
abbrev rliF (H : RGHilb ℂ) : RGHilb C₀(V l, A) := ⟨liF l A H.toGHilb⟩

variable {H : RGHilb ℂ}

variable (l A H) in
lemma isReal_liVal : (liVal l A H.toGHilb).IsReal :=
  (isReal_embCompacts (isReal_hilbAssoc A (ExtH l) H A).symm.toIsometry).comp
    (isReal_infIdealToIdeal _ _)

lemma isReal_liTheta {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) : (liTheta Θ).IsReal :=
  (isReal_piFamInv (liK l H.toGHilb)).comp ((isReal_C0map (isReal_liVal l A H)).comp hΘ)

variable (k l A H) in
lemma isReal_liW : (liW k l A H.toGHilb).IsReal :=
  (isReal_hilbAssoc C₀(V l, A) (ExtH k) (liK l H.toGHilb) C₀(V l, A)).symm.trans
    (InteriorTensor.isReal_unitaryTensor (scalarHom C₀(V l, A) C₀(V l, A))
      (isReal_cliffBottSumTensor k l ℂ H))

lemma isReal_liEtaK {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) (t : ℝ) :
    (liEtaK (k := k) Θ t).IsReal :=
  isReal_subalgebraLift _ ((isReal_unitaryConj (isReal_moduleUnitary (L2H k)
    (isReal_liW k l A H))).comp ((isReal_unitaryConj
      (isReal_bridgeUnitary C₀(V l, A) k (rliF l A H)).symm).comp
        (isReal_etaL k (F' := rliF l A H) (isReal_liTheta hΘ) t))) _

lemma isReal_liLift {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) :
    (liLift (k := k) Θ).IsReal :=
  isReal_boundedPathOfHomFamily _ fun t => isReal_liEtaK hΘ t

end Lift

/-! ### The theorem -/

section Final

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-- **The Real Dirac map inverts the Real Bott map from the left** (family form): for a Real
`l`-family `Θ` on `H`, `J(β^k Θ) = [Θ]_l` in `KR(𝒞_l ⊗̂ A)`. -/
theorem rfamilyAlphaClass_rcliffBottFamily {H : RGHilb ℂ} (k : ℕ) {l : ℕ}
    {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) :
    rfamilyAlphaClass (H := H) (isReal_cliffBottFamily k hΘ) = rcliffFamilyClass H hΘ := by
  have hφ : ∀ s : ℝ, (liPhiS (k := k) Θ s).IsReal := fun s =>
    (isReal_alphaBridge k l A H).comp (isReal_liEtaK hΘ s)
  have h1 := rcliffFamilyClass_alphaHat (H := H) (isReal_famDatum (isReal_cliffBottFamily k hΘ))
    (χt := liLift (k := k) Θ) (li_isLift Θ) (isReal_liLift hΘ) ⟨1, le_rfl⟩
  have h2 : rcliffFamilyClass (rdcH' k H)
      (isReal_alphaHat ((isReal_boundedPathEval ⟨1, le_rfl⟩).comp (isReal_liLift hΘ))) =
      KR.mk ⟨rdcG k l A H, liPhiS (k := k) Θ 1, hφ 1⟩ := rfl
  have h3 : KR.mk (⟨rdcG k l A H, liPhiS (k := k) Θ 0, hφ 0⟩ : RCycle (cliffCoeffAlg A l)) =
      KR.mk ⟨rdcG k l A H, liPhiS (k := k) Θ 1, hφ 1⟩ :=
    KR.mk_eq_mk.2 (RCycle.Equiv.of_homFamily (H := rdcG k l A H) (liPhiFamily (k := k) Θ)
      (fun s => hφ s) rfl rfl _ _)
  have hj := isReal_isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l) (isReal_liIH k H)
  have h4 : KR.mk (⟨rdcG k l A H, liPhiS (k := k) Θ 0, hφ 0⟩ : RCycle (cliffCoeffAlg A l)) =
      KR.mk ⟨rdcG k l A H, (HilbTensor.isometryTensor (cliffCoeffAlg A l) (cliffCoeffAlg A l)
        (liIH k H.toGHilb)).embCompacts.comp (cliffFamilyCycleHom H.toGHilb A l Θ),
        (isReal_embCompacts hj).comp ((isReal_cliffBridgeInv H A l).comp hΘ)⟩ :=
    congrArg KR.mk (RCycle.mk_congr (li_phi_zero (k := k) Θ) _ _)
  have h5 : KR.mk (⟨rdcG k l A H, (HilbTensor.isometryTensor (cliffCoeffAlg A l)
      (cliffCoeffAlg A l) (liIH k H.toGHilb)).embCompacts.comp
        (cliffFamilyCycleHom H.toGHilb A l Θ),
        (isReal_embCompacts hj).comp ((isReal_cliffBridgeInv H A l).comp hΘ)⟩ :
          RCycle (cliffCoeffAlg A l)) = rcliffFamilyClass H hΘ :=
    KR.mk_eq_mk.2 (RCycle.EssEmb.equiv
      (r := RCycle.hilb H ((isReal_cliffBridgeInv H A l).comp hΘ))
      ⟨_, hj, fun _ => rfl⟩ (RCycle.EssEmb.refl _))
  exact h1.symm.trans (h2.trans (h3.symm.trans (h4.trans h5)))

variable (k l : ℕ) (A)

theorem rdiracMap_rcliffBottHom_rcliffFamilyClass {H : RGHilb ℂ}
    [TopologicalSpace.SeparableSpace H] {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) :
    rdiracMap k l A (rcliffBottHom k l A (rcliffFamilyClass H hΘ)) = rcliffFamilyClass H hΘ :=
  (congrArg (rdiracMap k l A) (rcliffBottHom_rcliffFamilyClass hΘ)).trans
    ((rdiracMap_rcliffFamilyClass (H := H) (isReal_cliffBottFamily k hΘ)).trans
      (rfamilyAlphaClass_rcliffBottFamily k hΘ))

/-- Vault `bott_dirac_left_inverse` (Real version): `α^k_{l,A} ∘ β^k_{l,A} = id` on
`KR(𝒞_l ⊗̂ A)`. -/
theorem rdiracMap_rcliffBottHom (x : KR (cliffCoeffAlg A l)) :
    rdiracMap k l A (rcliffBottHom k l A x) = x := by
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass_surjective A l x
  exact rdiracMap_rcliffBottHom_rcliffFamilyClass (k := k) (l := l) (A := A)
    (H := RGHilb.of StdHilb) hΘ

end Final

end IndexTheory.Real
