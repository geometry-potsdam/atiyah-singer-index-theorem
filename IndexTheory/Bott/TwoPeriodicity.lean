/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.BottPeriodicity
public import IndexTheory.Bott.CliffordSpinor
public import IndexTheory.KTheory.CornerStability
public import IndexTheory.KTheory.EuclideanSuspension
public import IndexTheory.KTheory.LongExactSequence

@[expose] public section

/-!
# Two-periodicity of complex K-theory

For every graded C⋆-algebra `A` and `n ≥ 0`, `K_n(A) ≅ K_{n+2}(A)` (plain/complex version), with
`K_n(A) = K(SⁿA)` (`HigherK`, vault `higher_spectral_k_groups`). This is not a vault statement
in this generality; the vault's `ordinary_complex_bott_periodicity` is the case of commutative,
trivially graded `A` (there identified with the exterior product with the Bott class). The proof
follows the route of its proof:

`K(B) ≅ K(C₀(ℝ², D_{2,B}))` (Bott periodicity, `bottEquivCoord`)
`    ≅ K(C₀(ℝ², 𝒦_B(Λ_1 ⊗ B)))` (`D_{2,B} ≅ 𝒦_B(Λ_1 ⊗ B)`, `spinorHom`, pointwise)
`    ≅ K(𝒦_C(Λ_1 ⊗ C))`, `C = C₀(ℝ², B)` (`C0compactsKEquiv`)
`    ≅ K(C)` (corner stability, `cornerKEquiv`, for the even unit vector `e_∅ ∈ Λ_1`)
`    ≅ K(S²B)` (`euclideanSuspKEquiv`, `C₀(ℝ, C) ≅ SC`),

applied to `B = SⁿA`.

Design for a later Real version: the spinor space is `Λ_1 = ℂ^{1|1}` with the Clifford
generators of signature `(1,1)` acting by the real operators `c₊(e₁)`, `c₋(e₁)`
(`Bott/CliffordSpinor.lean`); corner stability is stated for an arbitrary graded Hilbert space with
an even unit vector and arbitrary graded coefficients (`KTheory/CornerStability.lean`); the
suspension identifications are generic in the number of coordinates
(`KTheory/EuclideanSuspension.lean`).
-/

open scoped ZeroAtInfty ComplexOrder

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory
open Analysis.Exterior (V)

/-- The vacuum `e_∅ ∈ Λ_1`, the even unit vector of the spinor space `Λ_1 = ℂ^{1|1}`. -/
def spinorVac : ExtH 1 := extBasis 1 ∅

lemma gradingOp_spinorVac : gradingOp (A := ℂ) spinorVac = spinorVac := gradingOp_extBasis_empty

lemma norm_spinorVac : ‖spinorVac‖ = 1 := by
  change ‖(Analysis.Exterior.basisVec ∅ : Analysis.Exterior.Λ 1)‖ = 1
  simp [Analysis.Exterior.basisVec]

variable (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- `K(B) ≅ K(S²B)` for every graded C⋆-algebra `B`. -/
def twoPeriodicityEquiv : K B ≃+ K (Suspension (Suspension B)) :=
  ((((bottEquivCoord B 2).trans
    (bpKEquiv (C0.map (spinorHom B)) (C0.map (spinorInv B))
      ((C0.map_comp _ _).symm.trans
        ((congrArg C0.map (spinorInv_comp_spinorHom B)).trans C0.map_id))
      ((C0.map_comp _ _).symm.trans
        ((congrArg C0.map (spinorHom_comp_spinorInv B)).trans C0.map_id)))).trans
    (C0compactsKEquiv (V 2) (GHilb.exterior 1) B)).trans
    (cornerKEquiv C₀(V 2, B) (GHilb.exterior 1) spinorVac gradingOp_spinorVac
      norm_spinorVac).symm).trans
    (euclideanSuspKEquiv B)

/-- **Two-periodicity**: `K_n(A) ≅ K_{n+2}(A)` for every graded C⋆-algebra `A` and every `n`
(plain/complex version). -/
def twoPeriodicity (n : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] : HigherK n A ≃+ HigherK (n + 2) A :=
  twoPeriodicityEquiv (Suspension.iter A n)

end IndexTheory.Bott
