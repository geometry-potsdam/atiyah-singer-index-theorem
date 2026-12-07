/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.BottPeriodicity
public import IndexTheory.Real.CornerStability

@[expose] public section

/-!
# Real Bott periodicity for finite-dimensional Euclidean spaces

Vault: `statements/bott_periodicity.md` (Real assertion, identity base involution),
`definitions/bott_map.md`, `definitions/dirac_inverse_map.md` (Real versions).

For a finite-dimensional Euclidean space `W` (with the identity involution) and a Real graded
C⋆-algebra `A`, the Real Bott map `β_A : KR(A) → KR(𝒞(W) ⊗̂ A)` and the Real Dirac map
`α_A : KR(𝒞(W) ⊗̂ A) → KR(A)` (`rbottMap`, `rdiracInverseMap`), computed with the plain fixed
coordinates `bpIso W` exactly as the plain `bottMap`, `diracInverseMap`, are mutually inverse
(`rbott_periodicity`, `rbottEquiv`), and compatible with `KR → K` (`forget_rbottMap`).
-/

noncomputable section

open scoped ZeroAtInfty ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott
open Analysis.Exterior (V)
open Module (finrank)

universe u

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-! ### The coordinate maps -/

section Coord

/-- `ε_A⁻¹ : 𝒞_0 ⊗̂ A → A`, as a Real homomorphism. -/
def rbpPointInv : cliffCoeffAlg A 0 →⋆ᵍʳ A :=
  ⟨bpPointInv A, isReal_gradedHomInverse _ (isReal_cliffPointHom A)⟩

/-- The Real coordinate Bott map: `β^n_{0,A}` for `n ≥ 1`, `(ε_A)_*` for `n = 0`. -/
def rbpBottCoord : (n : ℕ) → KR A →+ KR (cliffCoeffAlg A n)
  | 0 => KR.map (rcliffPointHom A)
  | n + 1 => rcliffBottHom0 (n + 1) A

/-- The Real coordinate Dirac map: `α^n_{0,A}` for `n ≥ 1`, `(ε_A⁻¹)_*` for `n = 0`. -/
def rbpDiracCoord : (n : ℕ) → KR (cliffCoeffAlg A n) →+ KR A
  | 0 => KR.map (rbpPointInv A)
  | n + 1 => rdiracKMap (n + 1) A

theorem rbpCoord_inverse (n : ℕ) :
    (∀ x, rbpDiracCoord A n (rbpBottCoord A n x) = x) ∧
      (∀ y, rbpBottCoord A n (rbpDiracCoord A n y) = y) := by
  cases n with
  | zero =>
    exact ⟨KR.map_comp_map_of_comp_eq_id (bpPointInv_comp (A := A)),
      KR.map_comp_map_of_comp_eq_id (comp_bpPointInv (A := A))⟩
  | succ m => exact rbott_periodicity_for_coordinate_spaces A (m + 1)

lemma forget_rbpBottCoord (n : ℕ) (x : KR A) :
    KR.forget (rbpBottCoord A n x) = bpBottCoord A n (KR.forget x) := by
  cases n with
  | zero => exact DFunLike.congr_fun (KR.forgetHom_comp_map (rcliffPointHom A)) x
  | succ m => exact forget_rcliffBottHom0 x

end Coord

/-! ### General spaces -/

section General

variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable {W} in
/-- `ρ_ι : 𝒞(ℝⁿ) ⊗̂ A → 𝒞(W) ⊗̂ A`, as a Real homomorphism. -/
def rcliffCoeffAlgRhoOfCoord {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) :
    cliffCoeffAlg A n →⋆ᵍʳ cliffCoeffAlgV A W :=
  ⟨cliffCoeffAlgRhoOfCoord A ι, isReal_cliffFunMap A A _ _ _⟩

variable {W} in
/-- `ρ_ι : 𝒞(W) ⊗̂ A → 𝒞(ℝⁿ) ⊗̂ A`, as a Real homomorphism. -/
def rcliffCoeffAlgRhoToCoord {n : ℕ} (ι : W ≃ₗᵢ[ℝ] V n) :
    cliffCoeffAlgV A W →⋆ᵍʳ cliffCoeffAlg A n :=
  ⟨cliffCoeffAlgRhoToCoord A ι, isReal_cliffFunMap A A _ _ _⟩

/-- Vault `bott_map` (Real version): `β_A = (ρ_ι)_* ∘ β^n_{0,A} : KR(A) → KR(𝒞(W) ⊗̂ A)`. -/
def rbottMap : KR A →+ KR (cliffCoeffAlgV A W) :=
  (KR.map (rcliffCoeffAlgRhoOfCoord A (bpIso W))).comp (rbpBottCoord A (finrank ℝ W))

/-- Vault `dirac_inverse_map` (Real version): `α_A = α^n_{0,A} ∘ (ρ_{ι⁻¹})_*`. -/
def rdiracInverseMap : KR (cliffCoeffAlgV A W) →+ KR A :=
  (rbpDiracCoord A (finrank ℝ W)).comp (KR.map (rcliffCoeffAlgRhoToCoord A (bpIso W).symm))

/-- **Real Bott periodicity** (vault `bott_periodicity`, Real assertion): for every
finite-dimensional Euclidean space `W`, `β_A` and `α_A` are mutually inverse on `KR`. -/
theorem rbott_periodicity :
    (∀ x, rdiracInverseMap A W (rbottMap A W x) = x) ∧
      (∀ y, rbottMap A W (rdiracInverseMap A W y) = y) := by
  have h1 : ∀ z, KR.map (rcliffCoeffAlgRhoToCoord A (bpIso W).symm)
      (KR.map (rcliffCoeffAlgRhoOfCoord A (bpIso W)) z) = z :=
    KR.map_comp_map_of_comp_eq_id (cliffCoeffAlgRhoToCoord_comp_ofCoord (A := A) (bpIso W))
  have h2 : ∀ z, KR.map (rcliffCoeffAlgRhoOfCoord A (bpIso W))
      (KR.map (rcliffCoeffAlgRhoToCoord A (bpIso W).symm) z) = z :=
    KR.map_comp_map_of_comp_eq_id (cliffCoeffAlgRhoOfCoord_comp_toCoord (A := A) (bpIso W))
  exact ⟨fun x => (congrArg (rbpDiracCoord A _) (h1 _)).trans ((rbpCoord_inverse A _).1 x),
    fun y => (congrArg (KR.map (rcliffCoeffAlgRhoOfCoord A (bpIso W)))
      ((rbpCoord_inverse A _).2 _)).trans (h2 y)⟩

/-- `KR → K` intertwines the Real and the plain Bott maps. -/
theorem forget_rbottMap (x : KR A) : KR.forget (rbottMap A W x) = bottMap W A (KR.forget x) :=
  (DFunLike.congr_fun (KR.forgetHom_comp_map (rcliffCoeffAlgRhoOfCoord A (bpIso W))) _).trans
    (congrArg (K.map (cliffCoeffAlgRhoOfCoord A (bpIso W))) (forget_rbpBottCoord A _ x))

/-- Real Bott periodicity as an isomorphism `KR(A) ≅ KR(𝒞(W) ⊗̂ A)`. -/
def rbottEquiv : KR A ≃+ KR (cliffCoeffAlgV A W) where
  toFun := rbottMap A W
  invFun := rdiracInverseMap A W
  left_inv := (rbott_periodicity A W).1
  right_inv := (rbott_periodicity A W).2
  map_add' := map_add _

end General

end IndexTheory.Real
