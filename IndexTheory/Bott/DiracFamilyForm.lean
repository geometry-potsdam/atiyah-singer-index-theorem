/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.DiracClass
public import IndexTheory.Bott.OscillatorBridge
public import IndexTheory.Bott.CliffordCoefficients

@[expose] public section

/-!
# The Dirac class of a Clifford family

For an `n`-family `Ψ : 𝒮 → C₀(ℝⁿ, 𝒦^H_{n,A})` on a graded Hilbert space `H`, the values of `Ψ`
are compact operators on `Λ_n ⊗ (H ⊗ A)` graded-commuting with the Clifford system
`δ_j = (i ĉ(e_j)) ⊗ 1` (`cliffSystemOf n A (H ⊗ A)`). So `Ψ`, viewed with values in
`C₀(ℝⁿ, 𝓛_A(Λ_n ⊗ (H ⊗ A)))` (`cliffNatForm Ψ`), has a Dirac class
`cliffDiracClass Ψ = ∂_δ(Ψ) ∈ K(A)` (vault `dirac_class`).

This is the common interface of the comparison `(d_{n,A})_*[Ψ]_n = ∂_δ(Ψ)` (vault
`dirac_asymptotic_morphism`, family formula), the left-inverse identity for `l = 0` (vault
`bott_dirac_left_inverse`) and the commutation identity (vault `dirac_bott_commutation`).
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V stdVec)

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H : GHilb ℂ} {n : ℕ}

/-- Elements of `𝒦^H_{n,A}` lie in the graded commutant of `δ_j = (i ĉ(e_j)) ⊗ 1`. -/
theorem mem_commutant_of_mem_cliffCompacts {T : 𝓛[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))}
    (hT : T ∈ cliffCompacts H A n) : T ∈ (cliffSystemOf n A (H ⊗ᴴ[A] A)).commutant := by
  intro j
  rw [cliffSystemOf_δ, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ ((mem_cliffCompactsGen_iff_basis.1 hT).2 j)

/-- Elements of `𝒦^H_{n,A}` are compact. -/
theorem mem_compacts_of_mem_cliffCompacts {T : 𝓛[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))}
    (hT : T ∈ cliffCompacts H A n) : T ∈ 𝒦[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  (mem_cliffCompactsGen_iff_basis.1 hT).1

/-- An `n`-family viewed with values in `C₀(ℝⁿ, 𝓛_A(Λ_n ⊗ (H ⊗ A)))`. -/
def cliffNatForm (Ψ : CliffFamily H A n) :
    𝒮 →⋆ᵍ C₀(V n, 𝓛[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) :=
  (C0.map (cliffCompacts H A n).incl).comp Ψ

lemma cliffNatForm_apply (Ψ : CliffFamily H A n) (f : 𝒮) (x : V n) :
    cliffNatForm Ψ f x = (cliffCompacts H A n).incl (Ψ f x) := rfl

theorem cliffNatForm_mem_commutant (Ψ : CliffFamily H A n) (f : 𝒮) (x : V n) :
    cliffNatForm Ψ f x ∈ (cliffSystemOf n A (H ⊗ᴴ[A] A)).commutant :=
  mem_commutant_of_mem_cliffCompacts (Ψ f x).2

theorem cliffNatForm_mem_compacts (Ψ : CliffFamily H A n) (f : 𝒮) (x : V n) :
    cliffNatForm Ψ f x ∈ 𝒦[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  mem_compacts_of_mem_cliffCompacts (Ψ f x).2

/-- The Dirac class `∂_δ(Ψ) ∈ K(A)` of an `n`-family (vault `dirac_class`, with the Clifford
system `δ_j = (i ĉ(e_j)) ⊗ 1` on `Λ_n ⊗ (H ⊗ A)`). -/
def cliffDiracClass (Ψ : CliffFamily H A n) : K A :=
  (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracClass (cliffNatForm Ψ) (cliffNatForm_mem_commutant Ψ)
    (cliffNatForm_mem_compacts Ψ)

end IndexTheory.Bott
