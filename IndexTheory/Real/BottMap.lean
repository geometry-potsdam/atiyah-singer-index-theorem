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

/-! ### Independence of coordinates -/

section Coordinates

/-- Real version of `cliffKRho_comp_cliffBottHom0`: `R_g β^n_{0,A} = β^n_{0,A}` on `KR` for
`g ∈ O(n)` (every class is `[Θ]_0`, and `R_g[β^n Θ]_n = [ρ_g β^n Θ]_n = [β^n Θ]_n`). -/
theorem rcliffKRho_comp_rcliffBottHom0 {n : ℕ} (g : V n ≃ₗᵢ[ℝ] V n) :
    (rcliffKRho A g).comp (rcliffBottHom0 n A) = rcliffBottHom0 n A := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass0_surjective A x
  -- `H` and the degree `n + 0` of the Bott family are pinned: inferring them unfolds large types
  have hβ := isReal_cliffBottFamily (H := RGHilb.of StdHilb) n hΘ
  have e1 := rcliffBottHom0_rcliffFamilyClass0 (k := n) (H := RGHilb.of StdHilb) hΘ
  have e2 := rcliffKRho_rcliffFamilyClass (m := n + 0) (H := RGHilb.of StdHilb) g hβ
  have e3 := rcliffFamilyClass_congr (H := RGHilb.of StdHilb)
    (cliffFamilyRho_cliffBottFamily (H := (RGHilb.of StdHilb).toGHilb) (k := n) g Θ)
    (isReal_cliffFamilyRho g hβ) hβ
  exact (congrArg (rcliffKRho A g) e1).trans (e2.trans (e3.trans e1.symm))

/-- `R_g` fixes the Real coordinate Bott map, `g ∈ O(n)` (for `n = 0`, `g = 1`). -/
theorem rcliffKRho_comp_rbpBottCoord {n : ℕ} (g : V n ≃ₗᵢ[ℝ] V n) :
    (rcliffKRho A g).comp (rbpBottCoord A n) = rbpBottCoord A n := by
  cases n with
  | zero =>
    have hg : g = 1 := LinearIsometryEquiv.ext fun x => Subsingleton.elim _ _
    rw [hg, rcliffKRho_one]
    rfl
  | succ m => exact rcliffKRho_comp_rcliffBottHom0 A g

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Change of the isometry `ℝⁿ → W` on `KR`: `(ρ_{ι'})_* = (ρ_ι)_* ∘ R_{ι⁻¹ ι'}`. -/
theorem KR_map_rcliffCoeffAlgRhoOfCoord_eq_comp {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    KR.map (rcliffCoeffAlgRhoOfCoord A ι') =
      (KR.map (rcliffCoeffAlgRhoOfCoord A ι)).comp (rcliffKRho A (ι'.trans ι.symm)) :=
  (KR.map_congr (ψ' := (rcliffCoeffAlgRhoOfCoord A ι).comp (rcliffCoeffAlgRho A (ι'.trans ι.symm)))
    (cliffCoeffAlgRhoOfCoord_eq_comp (A := A) ι ι')).trans (KR.map_comp _ _)

/-- Vault `bott_map_independent_of_coordinates` (Real version, first identity):
`(ρ_ι)_* β^n_{0,A} = (ρ_{ι'})_* β^n_{0,A}` on `KR` for bijective linear isometries
`ι, ι' : ℝⁿ → W`. -/
theorem rbott_map_independent_of_coordinates {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    (KR.map (rcliffCoeffAlgRhoOfCoord A ι)).comp (rcliffBottHom0 n A) =
      (KR.map (rcliffCoeffAlgRhoOfCoord A ι')).comp (rcliffBottHom0 n A) := by
  refine AddMonoidHom.ext fun x => ?_
  have h := DFunLike.congr_fun (KR_map_rcliffCoeffAlgRhoOfCoord_eq_comp A ι ι')
    (rcliffBottHom0 n A x)
  have hR : rcliffKRho A (ι'.trans ι.symm) (rcliffBottHom0 n A x) = rcliffBottHom0 n A x :=
    DFunLike.congr_fun (rcliffKRho_comp_rcliffBottHom0 A (ι'.trans ι.symm)) x
  exact (h.trans (congrArg (KR.map (rcliffCoeffAlgRhoOfCoord A ι)) hR)).symm

/-- Vault `bott_map_independent_of_coordinates` (Real version, second identity):
`α^n_{0,A} (ρ_{ι⁻¹})_* = α^n_{0,A} (ρ_{ι'⁻¹})_*` on `KR`. -/
theorem rdirac_map_independent_of_coordinates {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    (rdiracKMap n A).comp (KR.map (rcliffCoeffAlgRhoToCoord A ι.symm)) =
      (rdiracKMap n A).comp (KR.map (rcliffCoeffAlgRhoToCoord A ι'.symm)) := by
  have hc := rbott_periodicity_for_coordinate_spaces A n
  have h1 : ∀ z, KR.map (rcliffCoeffAlgRhoToCoord A ι'.symm)
      (KR.map (rcliffCoeffAlgRhoOfCoord A ι') z) = z :=
    KR.map_comp_map_of_comp_eq_id (cliffCoeffAlgRhoToCoord_comp_ofCoord (A := A) ι')
  have h2 : ∀ z, KR.map (rcliffCoeffAlgRhoOfCoord A ι)
      (KR.map (rcliffCoeffAlgRhoToCoord A ι.symm) z) = z :=
    KR.map_comp_map_of_comp_eq_id (cliffCoeffAlgRhoOfCoord_comp_toCoord (A := A) ι)
  refine bp_eq_of_inverse (rbott_map_independent_of_coordinates A ι ι') (fun x => ?_)
    (fun y => ?_)
  · change rdiracKMap n A (KR.map (rcliffCoeffAlgRhoToCoord A ι'.symm)
      (KR.map (rcliffCoeffAlgRhoOfCoord A ι') (rcliffBottHom0 n A x))) = x
    rw [h1, hc.1]
  · change KR.map (rcliffCoeffAlgRhoOfCoord A ι) (rcliffBottHom0 n A (rdiracKMap n A
      (KR.map (rcliffCoeffAlgRhoToCoord A ι.symm) y))) = y
    rw [hc.2, h2]

/-- The Real Bott map may be computed with any bijective linear isometry `ι : ℝⁿ → W`, not only
with the fixed `bpIso W`. -/
theorem rbottMap_eq_of_iso {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) :
    rbottMap A W = (KR.map (rcliffCoeffAlgRhoOfCoord A ι)).comp (rbpBottCoord A n) := by
  obtain rfl := bp_finrank_eq ι
  refine AddMonoidHom.ext fun x => ?_
  have h := DFunLike.congr_fun (KR_map_rcliffCoeffAlgRhoOfCoord_eq_comp A (bpIso W) ι)
    (rbpBottCoord A _ x)
  have hR : rcliffKRho A (ι.trans (bpIso W).symm) (rbpBottCoord A _ x) = rbpBottCoord A _ x :=
    DFunLike.congr_fun (rcliffKRho_comp_rbpBottCoord A (ι.trans (bpIso W).symm)) x
  exact (h.trans (congrArg (KR.map (rcliffCoeffAlgRhoOfCoord A (bpIso W))) hR)).symm

/-- The Real Dirac map may be computed with any bijective linear isometry `ι : ℝⁿ → W`. -/
theorem rdiracInverseMap_eq_of_iso {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) :
    rdiracInverseMap A W =
      (rbpDiracCoord A n).comp (KR.map (rcliffCoeffAlgRhoToCoord A ι.symm)) := by
  obtain rfl := bp_finrank_eq ι
  have h1 : ∀ z, KR.map (rcliffCoeffAlgRhoToCoord A ι.symm)
      (KR.map (rcliffCoeffAlgRhoOfCoord A ι) z) = z :=
    KR.map_comp_map_of_comp_eq_id (cliffCoeffAlgRhoToCoord_comp_ofCoord (A := A) ι)
  refine bp_eq_of_inverse (rbottMap_eq_of_iso A ι) (fun x => ?_) (rbott_periodicity A W).2
  change rbpDiracCoord A _ (KR.map (rcliffCoeffAlgRhoToCoord A ι.symm)
    (KR.map (rcliffCoeffAlgRhoOfCoord A ι) (rbpBottCoord A _ x))) = x
  rw [h1, (rbpCoord_inverse A _).1]

end Coordinates

end IndexTheory.Real
