/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.Periodicity
public import IndexTheory.Bott.DiracMap
public import IndexTheory.Bott.BottDiracLeftInverse
public import IndexTheory.Bott.BottDiracLeftInverseZero
public import IndexTheory.Bott.DiracFamilyFormula
public import IndexTheory.Bott.DiracBottCommutation

@[expose] public section

/-!
# Bott periodicity

Vault: `statements/bott_periodicity.md` (plain version), with
`statements/bott_periodicity_for_coordinate_spaces.md`, `statements/bott_dirac_left_inverse.md`,
`statements/dirac_bott_commutation.md`.

This file assembles the identities proved in the files of the campaign:

* `diracKMap_cliffBottHom0`: `α^n_{0,A} ∘ β^n_{0,A} = id` on `K(A)`, from the family formula
  `(d_{n,A})_*[Ψ]_n = ∂_δ(Ψ)` (`diracKMap_cliffFamilyClass`) and the Dirac–Bott identity for Bott
  families (`cliffDiracClass_cliffBottFamily`);
* `diracMap_cliffBottHom`: `α^n_{n,A} ∘ β^n_{n,A} = id` on `K(𝒞_n ⊗̂ A)`
  (`familyAlphaClass_cliffBottFamily`);
* `cliffBottHom0_diracKMap`: `β^n_{0,A} α^n_{0,A} = α^n_{n,A} R_h β^n_{n,A}`
  (`cliffBottHom0_cliffDiracClass`);

and concludes (vault `bott_periodicity_for_coordinate_spaces`, `bott_periodicity`):

* `bott_periodicity_for_coordinate_spaces`: `β^n_{0,A}` and `α^n_{0,A} = (d_{n,A})_*` are mutually
  inverse;
* `bott_periodicity`: for every finite-dimensional real inner product space `W`, the Bott map
  `β_A : K(A) → K(𝒞(W) ⊗̂ A)` and the Dirac map `α_A` are mutually inverse; `bottEquiv`;
  naturality is `bottMap_natural` (Periodicity.lean);
* `dirac_map_independent_of_coordinates`, `diracInverseMap_eq_of_pos`: the Dirac halves of vault
  `bott_map_independent_of_coordinates` and `dirac_inverse_map`;
* `bottCliffEquiv`: `K(A) ≅ K(C₀(ℝⁿ, Cliff(ℝⁿ) ⊗̂ A))`, via `D_{n,A} ≅ Cliff(ℝⁿ) ⊗̂ A`
  (CliffordComparison.lean), and `bottCliffEquivV`: `K(A) ≅ K(C₀(W, Cliff(ℝⁿ) ⊗̂ A))` for a space
  `W` of dimension `n` (`β_A` followed by `cliffCoeffAlgVKEquiv`).
-/

open scoped ZeroAtInfty

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory
open Analysis.Exterior (V)

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Vault `bott_dirac_left_inverse`, `l = l`: `α^k_{l,A} ∘ β^k_{l,A} = id` on `K(𝒞_l ⊗̂ A)`. -/
theorem diracMap_cliffBottHom (k l : ℕ) (x : K (cliffCoeffAlg A l)) :
    diracMap k l A (cliffBottHom k l A x) = x := by
  obtain ⟨Θ, rfl⟩ := cliffFamilyClass_surjective A l x
  exact (congrArg (diracMap k l A) (cliffBottHom_cliffFamilyClass Θ)).trans
    ((diracMap_cliffFamilyClass _).trans (familyAlphaClass_cliffBottFamily k Θ))

/-- Vault `bott_dirac_left_inverse`, `l = 0`: `α^n_{0,A} ∘ β^n_{0,A} = id` on `K(A)`, with
`α^n_{0,A} = (d_{n,A})_*`. -/
theorem diracKMap_cliffBottHom0 (n : ℕ) (x : K A) : diracKMap n A (cliffBottHom0 n A x) = x := by
  obtain ⟨Θ, rfl⟩ := cliffFamilyClass0_surjective A x
  exact (congrArg (diracKMap n A) (cliffBottHom0_cliffFamilyClass0 Θ)).trans
    ((diracKMap_cliffFamilyClass _).trans (cliffDiracClass_cliffBottFamily n Θ))

/-- Vault `dirac_bott_commutation`: `β^n_{0,A} ∘ α^n_{0,A} = α^n_{n,A} ∘ R_h ∘ β^n_{n,A}` for the
block exchange `h`. -/
theorem cliffBottHom0_diracKMap (n : ℕ) (x : K (cliffCoeffAlg A n)) :
    cliffBottHom0 n A (diracKMap n A x) =
      diracMap n n A (cliffKRho A (blockSwap n) (cliffBottHom n n A x)) := by
  obtain ⟨Θ, rfl⟩ := cliffFamilyClass_surjective A n x
  refine ((congrArg (cliffBottHom0 n A) (diracKMap_cliffFamilyClass Θ)).trans
    (cliffBottHom0_cliffDiracClass (blockSwap n) blockSwap_appendVec Θ)).trans ?_
  exact ((congrArg (fun y => diracMap n n A (cliffKRho A (blockSwap n) y))
    (cliffBottHom_cliffFamilyClass Θ)).trans
    ((congrArg (diracMap n n A) (cliffKRho_cliffFamilyClass (blockSwap n) _)).trans
      (diracMap_cliffFamilyClass _))).symm

/-- Vault `bott_periodicity_for_coordinate_spaces`: `β^n_{0,A} : K(A) → K(𝒞_n ⊗̂ A)` and
`α^n_{0,A} = (d_{n,A})_*` are mutually inverse. -/
theorem bott_periodicity_for_coordinate_spaces (n : ℕ) :
    (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y) :=
  bott_periodicity_for_coordinate_spaces_of (diracMap n n A) (diracKMap_cliffBottHom0 A n)
    (diracMap_cliffBottHom A n n) (cliffBottHom0_diracKMap A n)

/-- Bott periodicity in coordinates as an isomorphism `K(A) ≅ K(𝒞_n ⊗̂ A)`. -/
def bottEquivCoord (n : ℕ) : K A ≃+ K (cliffCoeffAlg A n) :=
  bottEquivOf A (bott_periodicity_for_coordinate_spaces A n)

/-- Vault `bott_periodicity` (plain version): for every finite-dimensional real inner product space
`W`, the Bott map `β_A : K(A) → K(𝒞(W) ⊗̂ A)` and the Dirac map `α_A` are mutually inverse.
(Naturality in `A`: `bottMap_natural`.) -/
theorem bott_periodicity (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] :
    (∀ x, diracInverseMap W A (bottMap W A x) = x) ∧
      (∀ y, bottMap W A (diracInverseMap W A y) = y) :=
  bott_periodicity_of fun n _ => bott_periodicity_for_coordinate_spaces A n

/-- Bott periodicity as an isomorphism `K(A) ≅ K(𝒞(W) ⊗̂ A)`. -/
def bottEquiv (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    K A ≃+ K (cliffCoeffAlgV A W) :=
  bottEquivVOf W A fun n _ => bott_periodicity_for_coordinate_spaces A n

/-- Bott periodicity with Clifford algebras: `K(A) ≅ K(C₀(ℝⁿ, Cliff(ℝⁿ) ⊗̂ A))`, the composite of
`β^n_{0,A}` and the comparison `D_{n,A} ≅ Cliff(ℝⁿ) ⊗̂ A`. -/
def bottCliffEquiv (n : ℕ) : K A ≃+ K (C₀(V n, CliffTensor A n)) :=
  bottCliffEquivOf' A (fun n _ => bott_periodicity_for_coordinate_spaces A n) n

section General

/-- Mutually inverse graded ⋆-homomorphisms induce mutually inverse maps on `K`. -/
def bpKEquiv {B C : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Grading B] [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
    (φ : B →⋆ᵍ C) (ψ : C →⋆ᵍ B) (h1 : ψ.comp φ = GradedHom.id B)
    (h2 : φ.comp ψ = GradedHom.id C) : K B ≃+ K C where
  toFun := K.map φ
  invFun := K.map ψ
  left_inv x := (K.map_comp_apply ψ φ x).symm.trans
    ((congrArg (fun χ => K.map χ x) h1).trans (DFunLike.congr_fun K.map_id x))
  right_inv x := (K.map_comp_apply φ ψ x).symm.trans
    ((congrArg (fun χ => K.map χ x) h2).trans (DFunLike.congr_fun K.map_id x))
  map_add' := map_add _

variable {A}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Vault `bott_map_independent_of_coordinates` (Dirac half): `α^n_{0,A} ∘ (ρ_{ι⁻¹})_*` does not
depend on the isometry `ι : ℝⁿ → W`. -/
theorem dirac_map_independent_of_coordinates {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    (diracKMap n A).comp (K.map (cliffCoeffAlgRhoToCoord A ι.symm)) =
      (diracKMap n A).comp (K.map (cliffCoeffAlgRhoToCoord A ι'.symm)) :=
  dirac_map_independent_of_coordinates_of (bott_periodicity_for_coordinate_spaces A n) ι ι'

/-- Vault `dirac_inverse_map` (`n = dim W ≥ 1`): `α_A = (d_{n,A})_* ∘ (ρ_{ι⁻¹})_*` for every
isometry `ι : ℝⁿ → W`. -/
theorem diracInverseMap_eq_of_pos {n : ℕ} (hn : 1 ≤ n) (ι : V n ≃ₗᵢ[ℝ] W) :
    diracInverseMap W A = (diracKMap n A).comp (K.map (cliffCoeffAlgRhoToCoord A ι.symm)) :=
  diracInverseMap_eq_of_pos_of hn ι (bott_periodicity_for_coordinate_spaces A n)

variable (A W)

/-- `K(𝒞(W) ⊗̂ A) ≅ K(C₀(W, Cliff(ℝⁿ) ⊗̂ A))`, `n = dim W`, induced by the pointwise comparison
`D_{W,A} = D_{n,A} ≅ Cliff(ℝⁿ) ⊗̂ A`. -/
def cliffCoeffAlgVKEquiv :
    K (cliffCoeffAlgV A W) ≃+ K (C₀(W, CliffTensor A (Module.finrank ℝ W))) :=
  bpKEquiv (C0.map (cliffComparisonInv A (Module.finrank ℝ W)))
    (C0.map (cliffComparison A (Module.finrank ℝ W)))
    ((C0.map_comp _ _).symm.trans
      ((congrArg C0.map cliffComparison_comp_inv).trans C0.map_id))
    ((C0.map_comp _ _).symm.trans
      ((congrArg C0.map cliffComparisonInv_comp).trans C0.map_id))

/-- Bott periodicity with Clifford algebras for a general space `W` of dimension `n`:
`K(A) ≅ K(C₀(W, Cliff(ℝⁿ) ⊗̂ A))`, the Bott map `β_A` followed by the comparison
`D_{W,A} ≅ Cliff(ℝⁿ) ⊗̂ A`. -/
def bottCliffEquivV : K A ≃+ K (C₀(W, CliffTensor A (Module.finrank ℝ W))) :=
  (bottEquiv A W).trans (cliffCoeffAlgVKEquiv A W)

end General

end IndexTheory.Bott
