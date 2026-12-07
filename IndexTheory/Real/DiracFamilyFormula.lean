/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracBott
public import IndexTheory.Real.CliffordFamilies
public import IndexTheory.Bott.DiracFamilyFormula

@[expose] public section

/-!
# The Real family formula for the Dirac morphism

Vault: `statements/dirac_asymptotic_morphism.md` (family formula, Real version).

* `rcliffDiracClass H hΨ = ∂_δ(Ψ) ∈ KR(A)` for a Real `n`-family `Ψ` on a Real Hilbert space `H`
  (`δ_j = i ĉ(e_j) ⊗ 1` on `Λ_n ⊗ (H ⊗ A)`).
* `rdiracKMap_rcliffFamilyClass`: `(d_{n,A})_*[Ψ]_n = ∂_δ(Ψ)` in `KR(A)`. The plain hom-level
  identity `dff_map_suspCycleHom` is reused; the flip unitary `W` (`dffU`) is Real.
-/

noncomputable section

open scoped ZeroAtInfty ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor
open Analysis.Exterior (V)

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] {n : ℕ} {H : RGHilb ℂ}

lemma isReal_cliffNatForm {Ψ : CliffFamily H.toGHilb A n} (hΨ : Ψ.IsReal) :
    (cliffNatForm Ψ).IsReal :=
  (isReal_C0map (fun _ => rfl)).comp hΨ

/-- The Real Dirac class `∂_δ(Ψ) ∈ KR(A)` of a Real `n`-family. -/
def rcliffDiracClass (H : RGHilb ℂ) {Ψ : CliffFamily H.toGHilb A n} (hΨ : Ψ.IsReal) : KR A :=
  rdiracClass (isAntiReal_cliffSystemOf (F' := RGHilb.of (H ⊗ᴴ[A] A)) n)
    (isReal_cliffNatForm hΨ) (cliffNatForm_mem_commutant Ψ) (cliffNatForm_mem_compacts Ψ)

lemma forget_rcliffDiracClass (H : RGHilb ℂ) {Ψ : CliffFamily H.toGHilb A n} (hΨ : Ψ.IsReal) :
    KR.forget (rcliffDiracClass H hΨ) = cliffDiracClass Ψ :=
  forget_rdiracClass _ _ _ _

variable (H A n) in
lemma isReal_dffU : (dffU H.toGHilb A n).IsReal :=
  (isReal_flipUnitary A H (L2H n) (diracFiber n A)).trans
    (isReal_moduleUnitary (L2H n) (isReal_flipUnitary A H (ExtH n) A))

/-- **Real family formula**: `(d_{n,A})_*[Ψ]_n = ∂_δ(Ψ)` in `KR(A)`. -/
theorem rdiracKMap_rcliffFamilyClass [TopologicalSpace.SeparableSpace H]
    {Ψ : CliffFamily H.toGHilb A n} (hΨ : Ψ.IsReal) :
    rdiracKMap n A (rcliffFamilyClass H hΨ) = rcliffDiracClass H hΨ := by
  have hΦ : (cliffFamilyCycleHom H.toGHilb A n Ψ).IsReal :=
    (isReal_cliffBridgeInv H A n).comp hΨ
  have hψ : ((dffPsi H.toGHilb A n).comp (cliffFamilyCycleHom H.toGHilb A n Ψ)).IsReal :=
    ((isReal_C0map (fun _ => rfl)).comp (isReal_cliffBridge H A n)).comp hΦ
  have hΨ' : (dffPsi H.toGHilb A n).comp (cliffFamilyCycleHom H.toGHilb A n Ψ) =
      cliffNatForm Ψ :=
    GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x =>
      congrArg (fun g : C₀(V n, (cliffCompacts H.toGHilb A n).Carrier) =>
        (cliffCompacts H.toGHilb A n).incl (g x)) (cliffBridge_cliffBridgeInv (Ψ f))
  have hc : ∀ f x, (dffPsi H.toGHilb A n).comp (cliffFamilyCycleHom H.toGHilb A n Ψ) f x ∈
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).commutant := fun f x => dffPsi_mem_commutant _ x
  have hK : ∀ f x, (dffPsi H.toGHilb A n).comp (cliffFamilyCycleHom H.toGHilb A n Ψ) f x ∈
      𝒦[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) := fun f x =>
    mem_compacts_of_mem_cliffCompacts (cliffBridge H.toGHilb A n _ x).2
  have e1 : rdiracKMap n A (rcliffFamilyClass H hΨ) =
      rcayleyClass (RGHilb.of (H ⊗ᴴ[A] diracModule n A))
        (isReal_suspCycleHom (F := rdiracModule n A) (isReal_diracMorphism n A) H hΦ) :=
    rsuspKMap_mk (F := rdiracModule n A) (isReal_diracMorphism n A) H _ hΦ
  have e2 : rcayleyClass (RGHilb.of (H ⊗ᴴ[A] diracModule n A))
        (isReal_suspCycleHom (F := rdiracModule n A) (isReal_diracMorphism n A) H hΦ) =
      rdiracClass (isAntiReal_cliffSystemOf (F' := RGHilb.of (H ⊗ᴴ[A] A)) n) hψ hc hK :=
    rcayleyClass_eq_rdiracClass_of_unitary
      (isAntiReal_cliffSystemOf (F' := RGHilb.of (H ⊗ᴴ[A] A)) n) hψ hc hK
      (G := RGHilb.of (H ⊗ᴴ[A] diracModule n A)) (isReal_dffU A n H)
      (isReal_suspCycleHom (F := rdiracModule n A) (isReal_diracMorphism n A) H hΦ)
      (dff_map_suspCycleHom _)
  have e3 : rdiracClass (isAntiReal_cliffSystemOf (F' := RGHilb.of (H ⊗ᴴ[A] A)) n) hψ hc hK =
      rcliffDiracClass H hΨ :=
    rdiracClass_congr _ hΨ' _ _ _ _ _ _
  exact e1.trans (e2.trans e3)

end IndexTheory.Real
