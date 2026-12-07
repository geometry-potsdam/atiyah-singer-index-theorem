/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracMap
public import IndexTheory.Real.BottDiracLeftInverseZero
public import IndexTheory.Bott.DiracBottCommutation

@[expose] public section

/-!
# Real Dirac and Bott maps in different variables commute

Vault: `statements/dirac_bott_commutation.md` (Real version), family form: for the block
exchange `h` and a Real `n`-family `Θ` on a separable Real `H`,
`β^n_{0,A}(∂_δ Θ) = J(ρ_h β^n Θ)` in `KR(𝒞_n ⊗̂ A)` (`rcliffBottHom0_rcliffDiracClass`).

The plain proof (`Bott/DiracBottCommutation.lean`) is reused: for a Real lift `χ⁰` of `σ^{Θ^♮}`,
the transported family `Φ_t = 𝗐 χ⁰_t 𝗐⁻¹` (`dbcPhi`) and the lift `χ_t = α̂⁻¹(β^n Φ_t)`
(`dbcLift`) are Real, and the plain lift property `dbc_isLift` applies.
-/

noncomputable section

open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor
open Analysis.Exterior (V)

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-! ### The inverse of `α̂` -/

section AlphaInv

variable (k l : ℕ) (A) (H : RGHilb ℂ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y]

lemma isReal_dbcAlphaInvK : (dbcAlphaInvK k l A H.toGHilb Y).IsReal :=
  (isReal_embCompacts
    (isReal_hilbAssoc C₀(Y, A) (L2H k) (dcE k l H.toGHilb) C₀(Y, A)).symm.symm.toIsometry).comp
    ((isReal_piFamInv (dcE' k l H.toGHilb)).comp
      (isReal_C0map (isReal_embCompacts (isReal_dcV k l A H).symm.toIsometry)))

lemma isReal_dbcAlphaInv : (dbcAlphaInv k l A H.toGHilb Y).IsReal :=
  isReal_subalgebraLift _ (GradedHom.IsReal.comp (fun _ => rfl)
    ((isReal_dbcAlphaInvK (k := k) (l := l) (A := A) (H := H) (Y := Y)).comp
      (isReal_C0map (isReal_infIdealToIdeal _ _)))) _

end AlphaInv

/-! ### The Real lift -/

section Lift

variable {n : ℕ} {H : RGHilb ℂ}

variable (n A H) in
lemma isReal_dbcW : (dbcW A n H.toGHilb).IsReal :=
  (isReal_moduleUnitary (L2H n) (isReal_hilbAssoc A (ExtH n) H A).symm).trans
    (isReal_hilbAssoc A (L2H n) (ExtH n ⊗ᴴ[ℂ] H) A).symm

lemma isReal_dbcPhi {χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H.toGHilb ⊗ᴴ[A] A)) n))}
    (hr : χ0.IsReal) (t : Ray) : (dbcPhi χ0 t).IsReal :=
  (isReal_embCompacts (isReal_dbcW (n := n) (A := A) (H := H)).toIsometry).comp
    ((isReal_boundedPathEval t).comp hr)

lemma isReal_dbcBeta {χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H.toGHilb ⊗ᴴ[A] A)) n))}
    (hr : χ0.IsReal) (t : Ray) : (dbcBeta χ0 t).IsReal :=
  isReal_cliffBottFamily (H := rdcH' n H) n
    (isReal_cliffFamilyOfHom0 (H := rdcH' n H) (isReal_dbcPhi hr t))

lemma isReal_dbcLift {χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H.toGHilb ⊗ᴴ[A] A)) n))}
    (hr : χ0.IsReal) : (dbcLift χ0).IsReal :=
  isReal_boundedPathOfHomFamily _ fun t =>
    (isReal_dbcAlphaInv (k := n) (l := n) (A := A) (H := H) (Y := V n)).comp (isReal_dbcBeta hr t)

end Lift

/-! ### The theorem -/

/-- Vault `dirac_bott_commutation` (Real version, family form): for the block exchange `h` and a
Real `n`-family `Θ` on a separable Real `H`, `β^n_{0,A}(∂_δ Θ) = J(ρ_h β^n Θ)`. -/
theorem rcliffBottHom0_rcliffDiracClass {n : ℕ} (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n))
    (hh : ∀ x y : V n, h (Analysis.Exterior.appendVec x y) = Analysis.Exterior.appendVec y x)
    {H : RGHilb ℂ} [TopologicalSpace.SeparableSpace H] {Θ : CliffFamily H.toGHilb A n}
    (hΘ : Θ.IsReal) :
    rcliffBottHom0 n A (rcliffDiracClass H hΘ) =
      rfamilyAlphaClass (H := H) (k := n) (l := n)
        (isReal_cliffFamilyRho h (isReal_cliffBottFamily n hΘ)) := by
  have hδ := isAntiReal_cliffSystemOf (C := A) (F' := RGHilb.of (H ⊗ᴴ[A] A)) n
  obtain ⟨χ0, hχ0', hr⟩ := exists_isRealLift (isReal_diracSumK hδ (isReal_cliffNatForm hΘ)
    (cliffNatForm_mem_commutant Θ) (cliffNatForm_mem_compacts Θ))
  have hχ0 := ((cliffSystemOf n A (H.toGHilb ⊗ᴴ[A] A)).isLift_diracSumK_iff (cliffNatForm Θ)
    (cliffNatForm_mem_commutant Θ) (cliffNatForm_mem_compacts Θ) χ0).2 hχ0'
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, le_rfl⟩ := ⟨_, rfl⟩
  have hΦ := isReal_dbcPhi hr t
  have hL : rcliffDiracClass H hΘ =
      rcliffFamilyClass0 (rdcH' n H) (isReal_cliffFamilyOfHom0 (H := rdcH' n H) hΦ) := by
    refine (rdiracClass_eq hδ (isReal_cliffNatForm hΘ) (cliffNatForm_mem_commutant Θ)
      (cliffNatForm_mem_compacts Θ) hχ0 hr t).trans ?_
    refine Eq.trans ?_ (rcliffFamilyClass0_ofHom0 (rdcH' n H) hΦ).symm
    exact KR.mk_eq_mk.2 (RCycle.EssEmb.equiv (RCycle.EssEmb.refl _)
      ⟨(dbcW A n H.toGHilb).toIsometry, (isReal_dbcW (n := n) (A := A) (H := H)).toIsometry,
        fun _ => rfl⟩)
  rw [hL, rcliffBottHom0_rcliffFamilyClass0 (H := rdcH' n H)]
  refine (rcliffFamilyClass_congr (H := rdcH' n H) (alphaHat_dbcLift χ0 t).symm _
    (isReal_alphaHat ((isReal_boundedPathEval t).comp (isReal_dbcLift hr)))).trans ?_
  exact rcliffFamilyClass_alphaHat (H := H)
    (isReal_famDatum (isReal_cliffFamilyRho h (isReal_cliffBottFamily n hΘ)))
    (χt := dbcLift χ0) (dbc_isLift hh Θ hχ0) (isReal_dbcLift hr) t

end IndexTheory.Real
