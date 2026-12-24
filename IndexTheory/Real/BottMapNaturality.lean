/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.BottMap
public import IndexTheory.Real.EightPeriodicity

@[expose] public section

/-!
# Naturality of the Real Bott map

Vault: `statements/bott_periodicity.md` (Real assertion, naturality).

For a finite-dimensional Euclidean space `W` (with the identity involution) and a Real graded
⋆-homomorphism `ψ : A → A'`, the Real Bott map is natural in the coefficients:
`(id ⊗ ψ)_* ∘ β_A = β_{A'} ∘ ψ_*` on `KR` (`rbottMap_natural`), where
`id ⊗ ψ : 𝒞(W) ⊗̂ A → 𝒞(W) ⊗̂ A'` is the Real homomorphism `rcliffCoeffAlgHomV ψ W`.

The proof is the Real transcription of the plain `bottMap_natural`: the coordinate maps are
natural (`rbpBottCoord_natural`, from `rcliffBottHom0_natural` for `n ≥ 1` and from the plain
`cliffPointHom_natural` for `n = 0`), and `id ⊗ ψ` commutes with the coordinate isomorphism `ρ_ι`
(plain `cliffCoeffFunHom_comp_cliffFunIso`). Equations between Real homomorphisms are reduced to
the underlying graded ⋆-homomorphisms with `KR.map_congr`.
-/

noncomputable section

open scoped ZeroAtInfty ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott
open Module (finrank)

universe u

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [RealStructure A'] (ψ : A →⋆ᵍʳ A')

/-- `id ⊗̂ ψ : 𝒞(W) ⊗̂ A → 𝒞(W) ⊗̂ A'` for a Real `ψ`, as a Real homomorphism (Real version of
`cliffCoeffAlgHomV`). -/
def rcliffCoeffAlgHomV (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : cliffCoeffAlgV A W →⋆ᵍʳ cliffCoeffAlgV A' W :=
  ⟨cliffCoeffAlgHomV ψ.toGradedHom W, isReal_cliffCoeffFunHom ψ.toGradedHom W (finrank ℝ W)⟩

/-- Naturality of the Real coordinate Bott maps (`n ≥ 1`: `rcliffBottHom0_natural`; `n = 0`:
functoriality and the plain `cliffPointHom_natural`). -/
theorem rbpBottCoord_natural (n : ℕ) :
    (KR.map (rcliffCoeffAlgHom ψ n)).comp (rbpBottCoord A n) =
      (rbpBottCoord A' n).comp (KR.map ψ) := by
  cases n with
  | zero =>
    exact (KR.map_comp _ _).symm.trans
      ((KR.map_congr (cliffPointHom_natural ψ.toGradedHom)).trans (KR.map_comp _ _))
  | succ m => exact rcliffBottHom0_natural ψ (m + 1)

/-- **Naturality of the Real Bott map** (vault `bott_periodicity`, Real assertion):
`(id ⊗ ψ)_* ∘ β_A = β_{A'} ∘ ψ_*` on `KR` for every Real graded ⋆-homomorphism `ψ : A → A'`,
with `id ⊗ ψ : 𝒞(W) ⊗̂ A → 𝒞(W) ⊗̂ A'`. -/
theorem rbottMap_natural (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] :
    (KR.map (rcliffCoeffAlgHomV ψ W)).comp (rbottMap A W) =
      (rbottMap A' W).comp (KR.map ψ) := by
  have h1 : (cliffCoeffAlgHomV ψ.toGradedHom W).comp (cliffCoeffAlgRhoOfCoord A (bpIso W)) =
      (cliffCoeffAlgRhoOfCoord A' (bpIso W)).comp
        (cliffCoeffAlgHom ψ.toGradedHom (finrank ℝ W)) :=
    cliffCoeffFunHom_comp_cliffFunIso ψ.toGradedHom _ _ _
  have h2 : (KR.map (rcliffCoeffAlgHomV ψ W)).comp
      (KR.map (rcliffCoeffAlgRhoOfCoord A (bpIso W))) =
      (KR.map (rcliffCoeffAlgRhoOfCoord A' (bpIso W))).comp
        (KR.map (rcliffCoeffAlgHom ψ (finrank ℝ W))) :=
    (KR.map_comp _ _).symm.trans ((KR.map_congr h1).trans (KR.map_comp _ _))
  exact (AddMonoidHom.comp_assoc _ _ _).symm.trans
    ((congrArg (fun f => AddMonoidHom.comp f (rbpBottCoord A (finrank ℝ W))) h2).trans
      ((AddMonoidHom.comp_assoc _ _ _).trans
        ((congrArg ((KR.map (rcliffCoeffAlgRhoOfCoord A' (bpIso W))).comp)
          (rbpBottCoord_natural ψ (finrank ℝ W))).trans
          (AddMonoidHom.comp_assoc _ _ _).symm)))

/-- Naturality of the Real Bott map, pointwise: `(id ⊗ ψ)_* (β_A x) = β_{A'} (ψ_* x)`. -/
theorem rbottMap_natural_apply (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (x : KR A) :
    KR.map (rcliffCoeffAlgHomV ψ W) (rbottMap A W x) = rbottMap A' W (KR.map ψ x) :=
  DFunLike.congr_fun (rbottMap_natural ψ W) x

end IndexTheory.Real
