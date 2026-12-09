/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracFamilyFormula
public import IndexTheory.Bott.BottDiracLeftInverseZero

@[expose] public section

/-!
# The Real left-inverse identity for `l = 0`

Vault: `statements/bott_dirac_left_inverse.md` with `l = 0` (Real version): for a Real
`0`-family `Θ` on a Real Hilbert space `H`, `∂_δ(β^k Θ) = [Θ]_0` in `KR(A)`
(`rcliffDiracClass_rcliffBottFamily`), hence
`α^n_{0,A} ∘ β^n_{0,A} = id` on `KR(A)` (`rdiracKMap_rcliffBottHom0`).

The plain proof (`Bott/BottDiracLeftInverseZero.lean`) is reused: the even unitary
`U = 𝗃 ∘ (1 ⊗ P⁻¹)` (`li0Unitary`) is Real, so the Real unitary invariance `rdiracClass_conj` and
the Real Dirac–Bott identity `rdiracClass_bottFamily` apply to the same hom-level identities
`li0_map_cliffSystemOf` and `li0_conj_bottFamily`.
-/

noncomputable section

open scoped ZeroAtInfty ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-- The Real Dirac class only depends on the Clifford system and the family. -/
theorem rdiracClass_congr₂ {k : ℕ} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]
    [RealHilbertModule A F] {δ δ' : CliffordSystem k A F} (hδ : δ.IsAntiReal)
    (hδ' : δ'.IsAntiReal) (e : δ = δ') {Ψ Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[A](F))} (h : Ψ = Ψ')
    (hΨ : Ψ.IsReal) (hΨ' : Ψ'.IsReal)
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hK : ∀ f x, Ψ f x ∈ 𝒦[A](F))
    (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant) (hK' : ∀ f x, Ψ' f x ∈ 𝒦[A](F)) :
    rdiracClass hδ hΨ hc hK = rdiracClass hδ' hΨ' hc' hK' := by
  subst e h; rfl

variable (A) in
lemma isReal_li0Unitary (H : RGHilb ℂ) (k : ℕ) : (li0Unitary A (H ⊗ᴴ[A] A) k).IsReal :=
  (isReal_moduleUnitary (ExtH k) (isReal_pointUnitary A (H ⊗ᴴ[A] A)).symm).trans
    (isReal_cliffBottSumTensor k 0 A (H ⊗ᴴ[A] A))

variable {H : RGHilb ℂ}

/-- **Real left-inverse identity for `l = 0`**: `∂_δ(β^k Θ) = [Θ]_0` in `KR(A)`. -/
theorem rcliffDiracClass_rcliffBottFamily (k : ℕ) {Θ : CliffFamily H.toGHilb A 0}
    (hΘ : Θ.IsReal) :
    rcliffDiracClass H (isReal_cliffBottFamily k hΘ) = rcliffFamilyClass0 H hΘ := by
  let U := li0Unitary A (H ⊗ᴴ[A] A) k
  let θ := cliffFamilyHom0 H.toGHilb A Θ
  have hθ : θ.IsReal := isReal_cliffFamilyHom0 hΘ
  have hΨ : (C0.map U.conj).comp (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k θ) =
      cliffNatForm (cliffBottFamily k Θ) :=
    GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => li0_conj_bottFamily k Θ f x
  have hc' : ∀ f x, (C0.map U.conj).comp (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k θ) f x ∈
      ((cliffSystemOf k A (H ⊗ᴴ[A] A)).map U.conj (EvenUnitary.conj_one' _)).commutant :=
    fun f x => (cliffSystemOf k A (H ⊗ᴴ[A] A)).map_mem_commutant U.conj _
      (bottFamily_mem_commutant (F' := GHilb.of (H ⊗ᴴ[A] A)) θ f x)
  have hK' : ∀ f x, (C0.map U.conj).comp (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k θ) f x ∈
      𝒦[A](ExtH (k + 0) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) := fun f x => by
    have h := (U.toIsometry.embCompacts
      ⟨_, bottFamily_mem_compacts (F' := GHilb.of (H ⊗ᴴ[A] A)) θ f x⟩).2
    rwa [EvenUnitary.embCompacts_toIsometry] at h
  have e1 := rdiracClass_conj (isAntiReal_cliffSystemOf (F' := RGHilb.of (H ⊗ᴴ[A] A)) k)
    (isReal_li0Unitary A H k) (isReal_bottFamily k hθ)
    (bottFamily_mem_commutant (F' := GHilb.of (H ⊗ᴴ[A] A)) θ)
    (bottFamily_mem_compacts (F' := GHilb.of (H ⊗ᴴ[A] A)) θ) hc' hK'
  have e2 := rdiracClass_bottFamily (k := k) (F' := RGHilb.of (H ⊗ᴴ[A] A)) hθ
  exact (rdiracClass_congr₂ _ _ (li0_map_cliffSystemOf k).symm hΨ.symm _ _ _ _ hc' hK').trans
    (e1.trans e2)

theorem rdiracKMap_rcliffBottHom0_rcliffFamilyClass0 (n : ℕ) [TopologicalSpace.SeparableSpace H]
    {Θ : CliffFamily H.toGHilb A 0} (hΘ : Θ.IsReal) :
    rdiracKMap n A (rcliffBottHom0 n A (rcliffFamilyClass0 H hΘ)) = rcliffFamilyClass0 H hΘ :=
  (congrArg (rdiracKMap n A) (rcliffBottHom0_rcliffFamilyClass0 hΘ)).trans
    ((rdiracKMap_rcliffFamilyClass (isReal_cliffBottFamily n hΘ)).trans
      (rcliffDiracClass_rcliffBottFamily n hΘ))

variable (A) in
/-- Vault `bott_dirac_left_inverse`, `l = 0` (Real version): `α^n_{0,A} ∘ β^n_{0,A} = id` on
`KR(A)`. -/
theorem rdiracKMap_rcliffBottHom0 (n : ℕ) (x : KR A) :
    rdiracKMap n A (rcliffBottHom0 n A x) = x := by
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass0_surjective A x
  exact rdiracKMap_rcliffBottHom0_rcliffFamilyClass0 (H := RGHilb.of StdHilb) n hΘ

end IndexTheory.Real
