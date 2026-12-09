/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.BottFamily
public import IndexTheory.Bott.CliffordFamilyNaturality
public import IndexTheory.Bott.CliffordComparison
public import IndexTheory.Bott.DiracMorphism

@[expose] public section

/-!
# Bott periodicity

Vault: `statements/bott_periodicity_for_coordinate_spaces.md` (with
`proofs/bott_periodicity_for_coordinate_spaces_proof.md`), `definitions/bott_map.md`,
`definitions/dirac_inverse_map.md`, `statements/bott_map_independent_of_coordinates.md` (with its
proof), `statements/bott_periodicity.md` (with `proofs/bott_periodicity_proof.md`). Plain (complex)
versions only.

## Main definitions

* `blockSwap n = h ∈ O(2n)`, `(x, y) ↦ (y, x)` (`blockSwap_appendVec`), and the rotation path
  `bpRot n θ = g_θ`, `g_θ(x, y) = (s x + c y, c x - s y)` with `s = sin(πθ/2)`, `c = cos(πθ/2)`.
* `bottEquivOf h : K(A) ≃+ K(𝒞_n ⊗̂ A)` (with inverse `α^n_{0,A} = diracKMap n A`), given the two
  inverse identities `h` (coordinate periodicity).
* General spaces `W`: `bottMap W A = β_A : K(A) → K(𝒞(W) ⊗̂ A)` and
  `diracInverseMap W A = α_A : K(𝒞(W) ⊗̂ A) → K(A)` (vault `bott_map`, `dirac_inverse_map`), both
  computed with the fixed coordinates `bpIso W : ℝⁿ ≃ W` (`n = dim W`); `bpBottOfIso A ι`,
  `bpDiracOfIso A ι` are the same maps computed with an arbitrary isometry `ι : ℝⁿ ≃ W`.
  The coordinate maps are `bpBottCoord A n` (`β^n_{0,A}` for `n ≥ 1`, `(ε_A)_*` for `n = 0`) and
  `bpDiracCoord A n` (`α^n_{0,A}` for `n ≥ 1`, `(ε_A⁻¹)_*` for `n = 0`).
  `bpPointInv A = ε_A⁻¹` (`gradedHomInverse`).
* `bottEquivVOf W A hcoord : K(A) ≃+ K(𝒞(W) ⊗̂ A)`; `bottEquivZero A : K(A) ≃+ K(𝒞_0 ⊗̂ A)`.
* Restatement with Clifford algebras: `bottCliffEquivOf A h : K(A) ≃+ K(C₀(ℝⁿ, Cliff(ℝⁿ) ⊗̂ A))`
  (`bottEquivOf A h` followed by `cliffCoeffAlgKEquiv`), `bottCliffEquivZero` for `n = 0`
  (unconditional), and `bottCliffEquivOf' A hcoord n` for all `n` at once.

## Main statements

* `cliffKRho_blockSwap`: `R_h = R_{1 ⊕ (-1)}` (rotation, vault
  `clifford_orthogonal_action_properties`, item 3, along `g_θ`).
* `bott_periodicity_for_coordinate_spaces_of`: vault `bott_periodicity_for_coordinate_spaces`, from
  the three identities `α₀ β₀ = id`, `α β = id` (vault `bott_dirac_left_inverse`, `l = 0, n`) and
  `β₀ α₀ = α R_h β` (vault `dirac_bott_commutation`), which are hypotheses here (discharged in
  `Bott/BottPeriodicity.lean`).
* `bott_map_independent_of_coordinates` (unconditional) and
  `dirac_map_independent_of_coordinates_of` (given coordinate periodicity): vault
  `bott_map_independent_of_coordinates`; `bottMap_eq_of_pos`, `bottMap_eq_of_zero`,
  `diracInverseMap_eq_of_pos_of`, `diracInverseMap_eq_of_zero`: the maps of the vault definitions
  for any choice of `ι` (via `bpBottOfIso_eq`, `bpDiracOfIso_eq`, `bottMap_eq_bpBottOfIso`,
  `diracInverseMap_eq_bpDiracOfIso_of`). Ingredients: `cliffKRho_comp_cliffBottHom0`
  (`R_g β^n_{0,A} = β^n_{0,A}`), `cliffCoeffAlgRhoToCoord_eq_comp`.
* `bott_periodicity_of`: vault `bott_periodicity` (both inverse identities for every `W` and `A`),
  given coordinate periodicity for all `n ≥ 1` (`bott_periodicity_of'`: only in degree `dim W`);
  `bott_periodicity_of_finrank_eq_zero`: the case `dim W = 0`, unconditional
  (`bpBottCoord_zero_inverse`).
* `cliffBottHom0_natural`: `(id ⊗ ψ)_* β^n_{0,A} = β^n_{0,A'} ψ_*`; `cliffPointHom_natural`:
  `(id ⊗ ψ) ε_A = ε_{A'} ψ`; `bottMap_natural`: vault `bott_periodicity`, naturality.

## Deviations

* General spaces (DESIGN decision 4): `𝒞(W) ⊗̂ A` is `cliffCoeffAlgV A W = C₀(W, D_{dim W, A})`.
  `W` lives in `Type` (`K.map` needs domain and codomain in one universe; `ℝⁿ` is in `Type`).
* Since `𝒞(W) ⊗̂ A` for `dim W = 0` is not literally `𝒞_0 ⊗̂ A = C₀(ℝ⁰, D_{0,A})`, the vault's
  `β_A = (ε_A)_*` (resp. `α_A = (ε_A⁻¹)_*`) for `dim W = 0` is modelled as `(ρ_ι)_* (ε_A)_*`
  (resp. `(ε_A⁻¹)_* (ρ_{ι⁻¹})_*`) for the (unique) isometry `ι : ℝ⁰ ≃ W`. The maps are defined
  uniformly with the fixed coordinates `bpIso W` and a case split on `n = dim W` at coordinate
  level (`bpBottCoord`, `bpDiracCoord`).
* Everything that depends on the Dirac map side of the theory enters here as hypotheses:
  coordinate periodicity (`hcoord`) for `bott_periodicity_of`, and for
  `bott_periodicity_for_coordinate_spaces_of` the map `α = α^n_{n,A}` with the identities of
  `bott_dirac_left_inverse` and `dirac_bott_commutation`. They are discharged in
  `Bott/BottPeriodicity.lean` (`bott_periodicity_for_coordinate_spaces`, `bott_periodicity`,
  `bottEquiv`, `bottCliffEquiv`, `dirac_map_independent_of_coordinates`,
  `diracInverseMap_eq_of_pos`).
* `bott_map_independent_of_coordinates` is stated (and proved) for all `n`, including `n = 0`;
  likewise the vault's `n ≥ 1` is not assumed in `bott_periodicity_for_coordinate_spaces_of`,
  `bottEquivOf`, `cliffBottHom0_natural`, `dirac_map_independent_of_coordinates_of`,
  `bottCliffEquivOf` (for `n = 0` they concern `β^0_{0,A}`, not `(ε_A)_*`).
* The block exchange `h` is the concrete `blockSwap n`; the vault's `1 ⊕ (-1)` is
  `cliffBottOplus n (LinearIsometryEquiv.neg ℝ)`.
* `(id ⊗ ψ) ε_A = ε_{A'} ψ` (`n = 0` naturality) is proved on the products `b c⋆`, where both sides
  are rank-one operators `θ_{e_∅ ⊗ ψ(b), e_∅ ⊗ ψ(c)}`, and extended by continuity along an
  approximate unit (`a = lim a e`), instead of the vault's invariant-submodule argument.
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V appendVec)

/-! ### The block exchange and the rotation `g_θ` -/

section BlockSwap

variable {n : ℕ}

/-- `⟨(x, y), (x', y')⟩ = ⟨x, x'⟩ + ⟨y, y'⟩` in `ℝ^{k+l}`. -/
lemma bp_inner_appendVec {k l : ℕ} (x x' : V k) (y y' : V l) :
    inner ℝ (appendVec x y) (appendVec x' y') = inner ℝ x x' + inner ℝ y y' := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, Analysis.Exterior.appendVec_castAdd,
    Analysis.Exterior.appendVec_natAdd]

variable (n) in
/-- The block exchange `h ∈ O(2n)`, `h(x, y) = (y, x)`. -/
def blockSwap : V (n + n) ≃ₗᵢ[ℝ] V (n + n) where
  toLinearEquiv := ((cliffBottSplitEquiv n n).toLinearEquiv.trans
    (LinearEquiv.prodComm ℝ (V n) (V n))).trans (cliffBottSplitEquiv n n).symm.toLinearEquiv
  norm_map' z := by
    change ‖appendVec (cliffBottSplitR z) (cliffBottSplitL z)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), cliffBott_norm_sq_appendVec, add_comm,
      ← cliffBott_norm_sq_appendVec, appendVec_cliffBottSplit]

/-- `h(x, y) = (y, x)`. -/
@[simp] lemma blockSwap_appendVec (x y : V n) : blockSwap n (appendVec x y) = appendVec y x := by
  change appendVec (cliffBottSplitR (appendVec x y)) (cliffBottSplitL (appendVec x y)) = _
  rw [cliffBottSplitL_appendVec, cliffBottSplitR_appendVec]

/-- `(1 ⊕ (-1)) z ⊥ h z`. -/
lemma bp_inner_oplus_blockSwap (z : V (n + n)) :
    inner ℝ (cliffBottOplus n (LinearIsometryEquiv.neg ℝ) z) (blockSwap n z) = 0 := by
  rw [← appendVec_cliffBottSplit z, cliffBottOplus_appendVec, blockSwap_appendVec,
    bp_inner_appendVec]
  change inner ℝ _ _ + inner ℝ (-cliffBottSplitR z) _ = 0
  rw [inner_neg_left, real_inner_comm, add_neg_cancel]

variable (n) in
/-- The rotation `g_θ = sin(πθ/2) (1 ⊕ (-1)) + cos(πθ/2) h`, i.e.
`g_θ(x, y) = (s x + c y, c x - s y)`, as a linear isometry. -/
def bpRotLI (θ : ℝ) : V (n + n) →ₗᵢ[ℝ] V (n + n) where
  toLinearMap := Real.sin (Real.pi * θ / 2) •
      (cliffBottOplus n (LinearIsometryEquiv.neg ℝ)).toLinearEquiv.toLinearMap +
    Real.cos (Real.pi * θ / 2) • (blockSwap n).toLinearEquiv.toLinearMap
  norm_map' z := by
    change ‖Real.sin (Real.pi * θ / 2) • cliffBottOplus n (LinearIsometryEquiv.neg ℝ) z +
      Real.cos (Real.pi * θ / 2) • blockSwap n z‖ = ‖z‖
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ / 2)
    have key : ‖Real.sin (Real.pi * θ / 2) • cliffBottOplus n (LinearIsometryEquiv.neg ℝ) z +
        Real.cos (Real.pi * θ / 2) • blockSwap n z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        bp_inner_oplus_blockSwap, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      linear_combination ‖z‖ ^ 2 * hsc
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

variable (n) in
/-- The vault's path `g_θ ∈ O(2n)`, `θ ∈ [0, 1]`. -/
def bpRot (θ : unitInterval) : V (n + n) ≃ₗᵢ[ℝ] V (n + n) :=
  (bpRotLI n θ).toLinearIsometryEquiv rfl

lemma bpRot_apply (θ : unitInterval) (z : V (n + n)) :
    bpRot n θ z = Real.sin (Real.pi * θ / 2) • cliffBottOplus n (LinearIsometryEquiv.neg ℝ) z +
      Real.cos (Real.pi * θ / 2) • blockSwap n z := rfl

/-- `g_0 = h`. -/
lemma bpRot_zero : bpRot n 0 = blockSwap n :=
  LinearIsometryEquiv.ext fun z => by
    rw [bpRot_apply, Set.Icc.coe_zero, mul_zero, zero_div, Real.sin_zero, Real.cos_zero, zero_smul,
      one_smul, zero_add]

/-- `g_1 = 1 ⊕ (-1)`. -/
lemma bpRot_one : bpRot n 1 = cliffBottOplus n (LinearIsometryEquiv.neg ℝ) :=
  LinearIsometryEquiv.ext fun z => by
    rw [bpRot_apply, Set.Icc.coe_one, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two,
      zero_smul, one_smul, add_zero]

/-- `θ ↦ g_θ` is continuous (as bounded operators). -/
lemma continuous_bpRot :
    Continuous fun θ : unitInterval => (bpRot n θ : V (n + n) →L[ℝ] V (n + n)) := by
  have h : (fun θ : unitInterval => (bpRot n θ : V (n + n) →L[ℝ] V (n + n))) =
      fun θ : unitInterval =>
      Real.sin (Real.pi * (θ : ℝ) / 2) •
        ((cliffBottOplus n (LinearIsometryEquiv.neg ℝ : V n ≃ₗᵢ[ℝ] V n)).toContinuousLinearEquiv :
          V (n + n) →L[ℝ] V (n + n)) +
      Real.cos (Real.pi * (θ : ℝ) / 2) •
        ((blockSwap n).toContinuousLinearEquiv : V (n + n) →L[ℝ] V (n + n)) :=
    funext fun θ => ContinuousLinearMap.ext fun z => rfl
  rw [h]
  fun_prop

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Vault `bott_periodicity_for_coordinate_spaces_proof` (rotation): `R_h = R_{1 ⊕ (-1)}`. -/
theorem cliffKRho_blockSwap :
    cliffKRho A (blockSwap n) = cliffKRho A (cliffBottOplus n (LinearIsometryEquiv.neg ℝ)) := by
  have h := cliffKRho_eq_of_path (A := A) (continuous_bpRot (n := n))
  rwa [bpRot_zero, bpRot_one] at h

end BlockSwap

/-! ### Bott periodicity for coordinate spaces -/

section Coordinate

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- `(-1)(-1) = 1` in `O(n)`. -/
lemma bp_neg_mul_neg {n : ℕ} :
    (LinearIsometryEquiv.neg ℝ : V n ≃ₗᵢ[ℝ] V n) * LinearIsometryEquiv.neg ℝ = 1 :=
  LinearIsometryEquiv.ext fun x => by simp [LinearIsometryEquiv.mul_def]

/-- `R_{-1} R_{-1} = id`. -/
lemma bp_cliffKRho_neg_neg {n : ℕ} (x : K (cliffCoeffAlg A n)) :
    cliffKRho A (LinearIsometryEquiv.neg ℝ) (cliffKRho A (LinearIsometryEquiv.neg ℝ) x) = x := by
  have h := DFunLike.congr_fun (cliffKRho_mul (A := A) (LinearIsometryEquiv.neg ℝ : V n ≃ₗᵢ[ℝ] V n)
    (LinearIsometryEquiv.neg ℝ)) x
  rw [AddMonoidHom.comp_apply] at h
  rw [h, bp_neg_mul_neg, cliffKRho_one]
  rfl

variable {A}

/-- The group-theoretic core of the rotation argument (vault
`bott_periodicity_for_coordinate_spaces_proof`): for homomorphisms `β₀ : G₀ → G`, `α₀ : G → G₀`,
`β : G → G'`, `α : G' → G` and `R_h, R_{1 ⊕ (-1)} : G' → G'`, `R_{-1} : G → G` with
`α₀ β₀ = id`, `α β = id`, `β₀ α₀ = α R_h β`, `R_h = R_{1 ⊕ (-1)}`, `β R_{-1} = R_{1 ⊕ (-1)} β` and
`R_{-1}² = id`, also `β₀ α₀ = id`. -/
theorem bp_rightInverse_of {G₀ G G' : Type*} [AddCommGroup G₀] [AddCommGroup G]
    [AddCommGroup G'] (β₀ : G₀ →+ G) (α₀ : G →+ G₀) (β : G →+ G') (α : G' →+ G)
    (Rh R : G' →+ G') (Rn : G →+ G) (h0 : ∀ x, α₀ (β₀ x) = x) (h1 : ∀ x, α (β x) = x)
    (h2 : ∀ x, β₀ (α₀ x) = α (Rh (β x))) (hRh : Rh = R) (hc : ∀ x, β (Rn x) = R (β x))
    (hn : ∀ x, Rn (Rn x) = x) (y : G) : β₀ (α₀ y) = y := by
  -- `β₀ α₀ = α R_h β = α R_{1 ⊕ (-1)} β = α β R_{-1} = R_{-1}`
  have hR : ∀ x, β₀ (α₀ x) = Rn x := fun x => by rw [h2, hRh, ← hc, h1]
  have hy : y = β₀ (α₀ (Rn y)) := by rw [hR, hn]
  rw [hy, h0]

/-- Vault `bott_periodicity_for_coordinate_spaces` (with its rotation proof), with the Dirac-side
inputs as hypotheses: if `α₀ β₀ = id` (`h0`, vault `bott_dirac_left_inverse` with `l = 0`),
`α β = id` for some `α : K_{2n}(A) → K_n(A)` (`h1`, `l = n`, `α = α^n_{n,A}`) and
`β₀ α₀ = α R_h β` (`h2`, vault `dirac_bott_commutation`), then `β^n_{0,A}` and `α^n_{0,A}` are
mutually inverse. -/
theorem bott_periodicity_for_coordinate_spaces_of {n : ℕ}
    (α : K (cliffCoeffAlg A (n + n)) →+ K (cliffCoeffAlg A n))
    (h0 : ∀ x, diracKMap n A (cliffBottHom0 n A x) = x)
    (h1 : ∀ x, α (cliffBottHom n n A x) = x)
    (h2 : ∀ x, cliffBottHom0 n A (diracKMap n A x) =
      α (cliffKRho A (blockSwap n) (cliffBottHom n n A x))) :
    (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y) :=
  ⟨h0, bp_rightInverse_of _ _ _ α _ _ (cliffKRho A (LinearIsometryEquiv.neg ℝ)) h0 h1 h2
    (cliffKRho_blockSwap A) (fun x => DFunLike.congr_fun (cliffBottHom_comp_cliffKRho (k := n)
      (A := A) (LinearIsometryEquiv.neg ℝ : V n ≃ₗᵢ[ℝ] V n)) x) (bp_cliffKRho_neg_neg A)⟩

variable (A)

/-- Vault `bott_periodicity_for_coordinate_spaces` as an isomorphism: given the two inverse
identities, `β^n_{0,A} : K(A) ≅ K(𝒞_n ⊗̂ A)` with inverse `α^n_{0,A}`. -/
def bottEquivOf {n : ℕ} (h : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
    (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) : K A ≃+ K (cliffCoeffAlg A n) where
  toFun := cliffBottHom0 n A
  invFun := diracKMap n A
  left_inv := h.1
  right_inv := h.2
  map_add' := map_add _

@[simp] lemma bottEquivOf_apply {n : ℕ} (h : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
    (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) (x : K A) :
    bottEquivOf A h x = cliffBottHom0 n A x := rfl

@[simp] lemma bottEquivOf_symm_apply {n : ℕ}
    (h : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) (y : K (cliffCoeffAlg A n)) :
    (bottEquivOf A h).symm y = diracKMap n A y := rfl

end Coordinate

/-! ### The coordinate maps, including `n = 0` -/

section CoordMaps

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- `ε_A⁻¹ : 𝒞_0 ⊗̂ A → A`, the inverse of the graded ⋆-isomorphism `ε_A` (`cliffPointHom`). -/
def bpPointInv : cliffCoeffAlg A 0 →⋆ᵍ A :=
  gradedHomInverse (cliffPointHom A) cliffPointHom_bijective

/-- The coordinate Bott map `K(A) → K(𝒞_n ⊗̂ A)`: `β^n_{0,A}` for `n ≥ 1` and `(ε_A)_*` for `n = 0`
(vault `bott_map` for `V = ℝⁿ`). -/
def bpBottCoord : (n : ℕ) → K A →+ K (cliffCoeffAlg A n)
  | 0 => K.map (cliffPointHom A)
  | n + 1 => cliffBottHom0 (n + 1) A

/-- The coordinate Dirac map `K(𝒞_n ⊗̂ A) → K(A)`: `α^n_{0,A}` for `n ≥ 1` and `(ε_A⁻¹)_*` for
`n = 0` (vault `dirac_inverse_map` for `V = ℝⁿ`). -/
def bpDiracCoord : (n : ℕ) → K (cliffCoeffAlg A n) →+ K A
  | 0 => K.map (bpPointInv A)
  | n + 1 => diracKMap (n + 1) A

variable {A}

lemma bpPointInv_comp : (bpPointInv A).comp (cliffPointHom A) = GradedHom.id A :=
  GradedHom.ext fun a => gradedHomInverse_apply (cliffPointHom A) cliffPointHom_bijective a

lemma comp_bpPointInv : (cliffPointHom A).comp (bpPointInv A) = GradedHom.id _ :=
  GradedHom.ext fun a => apply_gradedHomInverse (cliffPointHom A) cliffPointHom_bijective a

/-- The case `n = 0` of Bott periodicity (vault `bott_periodicity_proof`, case `n = 0`): `(ε_A)_*`
and `(ε_A⁻¹)_*` are mutually inverse (functoriality). -/
theorem bpBottCoord_zero_inverse :
    (∀ x, bpDiracCoord A 0 (bpBottCoord A 0 x) = x) ∧
      (∀ y, bpBottCoord A 0 (bpDiracCoord A 0 y) = y) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · change K.map (bpPointInv A) (K.map (cliffPointHom A) x) = x
    rw [← K.map_comp_apply, bpPointInv_comp, K.map_id]
    rfl
  · change K.map (cliffPointHom A) (K.map (bpPointInv A) y) = y
    rw [← K.map_comp_apply, comp_bpPointInv, K.map_id]
    rfl

/-- The coordinate maps are mutually inverse, given coordinate periodicity in degree `n ≥ 1`. -/
theorem bpCoord_inverse {n : ℕ} (hc : 1 ≤ n → (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) :
    (∀ x, bpDiracCoord A n (bpBottCoord A n x) = x) ∧
      (∀ y, bpBottCoord A n (bpDiracCoord A n y) = y) := by
  cases n with
  | zero => exact bpBottCoord_zero_inverse
  | succ m => exact hc (Nat.succ_pos m)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 4, on `K`:
`R_g β^n_{0,A} = β^n_{0,A}` for `g ∈ O(n)` (every class is `[Θ]_0`, and
`R_g[β^n Θ]_n = [ρ_g β^n Θ]_n = [β^n Θ]_n`). -/
theorem cliffKRho_comp_cliffBottHom0 {n : ℕ} (g : V n ≃ₗᵢ[ℝ] V n) :
    (cliffKRho A g).comp (cliffBottHom0 n A) = cliffBottHom0 n A := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Θ, rfl⟩ := cliffFamilyClass0_surjective A x
  have e1 : cliffBottHom0 n A (cliffFamilyClass0 Θ) =
      cliffFamilyClass (cliffBottFamily (l := 0) n Θ) :=
    cliffBottHom0_cliffFamilyClass0 (k := n) Θ
  have e2 : cliffKRho A g (cliffFamilyClass (cliffBottFamily (l := 0) n Θ)) =
      cliffFamilyClass (cliffFamilyRho g (cliffBottFamily (l := 0) n Θ)) :=
    cliffKRho_cliffFamilyClass (m := n) g (cliffBottFamily (l := 0) n Θ)
  have e3 := congrArg cliffFamilyClass (cliffFamilyRho_cliffBottFamily (k := n) g Θ)
  exact (congrArg (cliffKRho A g) e1).trans (e2.trans (e3.trans e1.symm))

/-- `R_g` fixes the coordinate Bott map, `g ∈ O(n)` (for `n = 0`, `g = 1`). -/
theorem cliffKRho_comp_bpBottCoord {n : ℕ} (g : V n ≃ₗᵢ[ℝ] V n) :
    (cliffKRho A g).comp (bpBottCoord A n) = bpBottCoord A n := by
  cases n with
  | zero =>
    have hg : g = 1 := LinearIsometryEquiv.ext fun x => Subsingleton.elim _ _
    rw [hg, cliffKRho_one]
    rfl
  | succ m => exact cliffKRho_comp_cliffBottHom0 g

end CoordMaps

/-! ### General finite-dimensional spaces: the Bott map and the Dirac map -/

section General

variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

open Module (finrank)

/-- The fixed bijective linear isometry `ι : ℝⁿ → W`, `n = dim W` (the inverse of the coordinates
`cliffBasis W` of the model `𝒞(W) ⊗̂ A`). -/
abbrev bpIso : V (finrank ℝ W) ≃ₗᵢ[ℝ] W := (cliffBasis W).repr.symm

variable {W}

/-- The Bott map computed with a bijective linear isometry `ι : ℝⁿ → W`:
`(ρ_ι)_* ∘ β^n_{0,A}` for `n ≥ 1`, `(ρ_ι)_* ∘ (ε_A)_*` for `n = 0`. -/
def bpBottOfIso {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) : K A →+ K (cliffCoeffAlgV A W) :=
  (K.map (cliffCoeffAlgRhoOfCoord A ι)).comp (bpBottCoord A n)

/-- The Dirac map computed with a bijective linear isometry `ι : ℝⁿ → W`:
`α^n_{0,A} ∘ (ρ_{ι⁻¹})_*` for `n ≥ 1`, `(ε_A⁻¹)_* ∘ (ρ_{ι⁻¹})_*` for `n = 0`. -/
def bpDiracOfIso {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) : K (cliffCoeffAlgV A W) →+ K A :=
  (bpDiracCoord A n).comp (K.map (cliffCoeffAlgRhoToCoord A ι.symm))

variable (W)

/-- Vault `bott_map`: the **Bott map** `β_A : K(A) → K(𝒞(W) ⊗̂ A)`, `β_A = (ρ_ι)_* ∘ β^n_{0,A}`
(`n = dim W ≥ 1`), resp. `(ε_A)_*` (`n = 0`, transported to `𝒞(W) ⊗̂ A` by `ρ_ι`), computed with
the fixed isometry `ι = bpIso W`; by `bottMap_eq_of_pos` / `bottMap_eq_of_zero` any `ι` gives the
same map. -/
def bottMap : K A →+ K (cliffCoeffAlgV A W) := bpBottOfIso A (bpIso W)

/-- Vault `dirac_inverse_map`: the **Dirac map** `α_A : K(𝒞(W) ⊗̂ A) → K(A)`,
`α_A = α^n_{0,A} ∘ (ρ_{ι⁻¹})_*` (`n = dim W ≥ 1`; `α^n_{0,A} = (d_{n,A})_*`), resp. `(ε_A⁻¹)_*`
(`n = 0`), computed with the fixed isometry `ι = bpIso W`; see `diracInverseMap_eq_of_pos_of`,
`diracInverseMap_eq_of_zero` for other choices of `ι`. -/
def diracInverseMap : K (cliffCoeffAlgV A W) →+ K A := bpDiracOfIso A (bpIso W)

variable {A W}

/-- `ρ_{ι'⁻¹} = ρ_{ι'⁻¹ ι} ρ_{ι⁻¹}` (`ι'⁻¹ ι ∈ O(n)`). -/
theorem cliffCoeffAlgRhoToCoord_eq_comp {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    cliffCoeffAlgRhoToCoord A ι'.symm =
      (cliffCoeffAlgRho A (ι.trans ι'.symm)).comp (cliffCoeffAlgRhoToCoord A ι.symm) := by
  rw [cliffCoeffAlgRho_eq_cliffFunIso, cliffFunIso_comp]
  congr 1
  ext v
  simp

/-- `(ρ_{ι⁻¹})_* (ρ_ι)_* = id`. -/
lemma bp_map_toCoord_ofCoord {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) (x : K (cliffCoeffAlg A n)) :
    K.map (cliffCoeffAlgRhoToCoord A ι.symm) (K.map (cliffCoeffAlgRhoOfCoord A ι) x) = x := by
  rw [← K.map_comp_apply, cliffCoeffAlgRhoToCoord_comp_ofCoord, K.map_id]
  rfl

/-- `(ρ_ι)_* (ρ_{ι⁻¹})_* = id`. -/
lemma bp_map_ofCoord_toCoord {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) (y : K (cliffCoeffAlgV A W)) :
    K.map (cliffCoeffAlgRhoOfCoord A ι) (K.map (cliffCoeffAlgRhoToCoord A ι.symm) y) = y := by
  rw [← K.map_comp_apply, cliffCoeffAlgRhoOfCoord_comp_toCoord, K.map_id]
  rfl

/-- Vault `bott_map_independent_of_coordinates` (first identity):
`(ρ_ι)_* β^n_{0,A} = (ρ_{ι'})_* β^n_{0,A}` for bijective linear isometries `ι, ι' : ℝⁿ → W`. -/
theorem bott_map_independent_of_coordinates {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    (K.map (cliffCoeffAlgRhoOfCoord A ι)).comp (cliffBottHom0 n A) =
      (K.map (cliffCoeffAlgRhoOfCoord A ι')).comp (cliffBottHom0 n A) := by
  rw [cliffCoeffAlgRhoOfCoord_eq_comp ι ι', K.map_comp, AddMonoidHom.comp_assoc]
  exact congrArg _ (cliffKRho_comp_cliffBottHom0 (ι'.trans ι.symm)).symm

/-- The Bott map does not depend on the isometry `ι` (all `n`, including `n = 0`). -/
theorem bpBottOfIso_eq {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    bpBottOfIso A ι = bpBottOfIso A ι' :=
  ((congrArg ((K.map (cliffCoeffAlgRhoOfCoord A ι)).comp)
    (cliffKRho_comp_bpBottCoord (ι'.trans ι.symm)).symm).trans
    (AddMonoidHom.comp_assoc _ _ _).symm).trans
    ((congrArg (fun f => AddMonoidHom.comp f (bpBottCoord A n)) (K.map_comp _ _)).symm.trans
      (congrArg (fun f => AddMonoidHom.comp (K.map f) (bpBottCoord A n))
        (cliffCoeffAlgRhoOfCoord_eq_comp ι ι').symm))

/-- The maps computed with `ι` are mutually inverse, given coordinate periodicity in degree
`n ≥ 1`. -/
theorem bpOfIso_inverse {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W)
    (hc : 1 ≤ n → (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) :
    (∀ x, bpDiracOfIso A ι (bpBottOfIso A ι x) = x) ∧
      (∀ y, bpBottOfIso A ι (bpDiracOfIso A ι y) = y) := by
  obtain ⟨h1, h2⟩ := bpCoord_inverse (A := A) hc
  refine ⟨fun x => ?_, fun y => ?_⟩
  · exact (congrArg (bpDiracCoord A n) (bp_map_toCoord_ofCoord ι _)).trans (h1 x)
  · exact (congrArg (K.map (cliffCoeffAlgRhoOfCoord A ι)) (h2 _)).trans
      (bp_map_ofCoord_toCoord ι y)

/-- A left inverse of `β'` that is a right inverse of `β = β'` is the given left inverse. -/
lemma bp_eq_of_inverse {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {β β' : X →+ Y}
    {α α' : Y →+ X} (hβ : β = β') (h1 : ∀ x, α' (β' x) = x) (h2 : ∀ y, β (α y) = y) :
    α = α' :=
  AddMonoidHom.ext fun y => by
    have h := h1 (α y)
    rw [← hβ, h2] at h
    exact h.symm

/-- The Dirac map does not depend on `ι`, given coordinate periodicity in degree `n ≥ 1`. -/
theorem bpDiracOfIso_eq {n : ℕ} (ι ι' : V n ≃ₗᵢ[ℝ] W)
    (hc : 1 ≤ n → (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) :
    bpDiracOfIso A ι = bpDiracOfIso A ι' :=
  bp_eq_of_inverse (bpBottOfIso_eq ι ι') (bpOfIso_inverse ι' hc).1 (bpOfIso_inverse ι hc).2

/-- Vault `bott_map_independent_of_coordinates` (second identity), given coordinate periodicity
(vault `bott_periodicity_for_coordinate_spaces`) in degree `n`:
`α^n_{0,A} (ρ_{ι⁻¹})_* = α^n_{0,A} (ρ_{ι'⁻¹})_*`. -/
theorem dirac_map_independent_of_coordinates_of {n : ℕ}
    (hc : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    (diracKMap n A).comp (K.map (cliffCoeffAlgRhoToCoord A ι.symm)) =
      (diracKMap n A).comp (K.map (cliffCoeffAlgRhoToCoord A ι'.symm)) := by
  refine bp_eq_of_inverse (bott_map_independent_of_coordinates (A := A) ι ι') (fun x => ?_)
    (fun y => ?_)
  · change diracKMap n A (K.map (cliffCoeffAlgRhoToCoord A ι'.symm)
      (K.map (cliffCoeffAlgRhoOfCoord A ι') (cliffBottHom0 n A x))) = x
    rw [bp_map_toCoord_ofCoord, hc.1]
  · change K.map (cliffCoeffAlgRhoOfCoord A ι) (cliffBottHom0 n A (diracKMap n A
      (K.map (cliffCoeffAlgRhoToCoord A ι.symm) y))) = y
    rw [hc.2, bp_map_ofCoord_toCoord]

/-- `n = dim W` for an isometry `ℝⁿ ≃ W`. -/
lemma bp_finrank_eq {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) : n = finrank ℝ W :=
  dim_eq_of_iso (ι.trans (bpIso W).symm)

/-- The Bott map may be computed with any bijective linear isometry `ι : ℝⁿ → W`. -/
theorem bottMap_eq_bpBottOfIso {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W) : bottMap W A = bpBottOfIso A ι := by
  obtain rfl := bp_finrank_eq ι
  exact bpBottOfIso_eq _ _

/-- Vault `bott_map`, `n ≥ 1`: `β_A = (ρ_ι)_* ∘ β^n_{0,A}` for any bijective linear isometry
`ι : ℝⁿ → W`. -/
theorem bottMap_eq_of_pos {n : ℕ} (hn : 1 ≤ n) (ι : V n ≃ₗᵢ[ℝ] W) :
    bottMap W A = (K.map (cliffCoeffAlgRhoOfCoord A ι)).comp (cliffBottHom0 n A) := by
  rw [bottMap_eq_bpBottOfIso ι]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Vault `bott_map`, `n = 0`: `β_A = (ε_A)_*`, transported along `ρ_ι` for the isometry
`ι : ℝ⁰ → W`. -/
theorem bottMap_eq_of_zero (ι : V 0 ≃ₗᵢ[ℝ] W) :
    bottMap W A = (K.map (cliffCoeffAlgRhoOfCoord A ι)).comp (K.map (cliffPointHom A)) :=
  bottMap_eq_bpBottOfIso ι

/-- The Dirac map may be computed with any bijective linear isometry `ι : ℝⁿ → W`, given coordinate
periodicity in degree `n ≥ 1`. -/
theorem diracInverseMap_eq_bpDiracOfIso_of {n : ℕ} (ι : V n ≃ₗᵢ[ℝ] W)
    (hc : 1 ≤ n → (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) :
    diracInverseMap W A = bpDiracOfIso A ι := by
  obtain rfl := bp_finrank_eq ι
  exact bpDiracOfIso_eq _ _ hc

/-- Vault `dirac_inverse_map`, `n ≥ 1`: `α_A = α^n_{0,A} ∘ (ρ_{ι⁻¹})_*` for any bijective linear
isometry `ι : ℝⁿ → W`, given coordinate periodicity in degree `n` (vault
`bott_map_independent_of_coordinates`). -/
theorem diracInverseMap_eq_of_pos_of {n : ℕ} (hn : 1 ≤ n) (ι : V n ≃ₗᵢ[ℝ] W)
    (hc : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) :
    diracInverseMap W A = (diracKMap n A).comp (K.map (cliffCoeffAlgRhoToCoord A ι.symm)) := by
  rw [diracInverseMap_eq_bpDiracOfIso_of ι fun _ => hc]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Vault `dirac_inverse_map`, `n = 0`: `α_A = (ε_A⁻¹)_*`, after `ρ_{ι⁻¹}` for the isometry
`ι : ℝ⁰ → W`. -/
theorem diracInverseMap_eq_of_zero (ι : V 0 ≃ₗᵢ[ℝ] W) :
    diracInverseMap W A =
      (K.map (bpPointInv A)).comp (K.map (cliffCoeffAlgRhoToCoord A ι.symm)) :=
  diracInverseMap_eq_bpDiracOfIso_of ι fun h => absurd h (by decide)

/-- Vault `bott_periodicity` (inverse identities), assuming Bott periodicity for coordinate spaces
(vault `bott_periodicity_for_coordinate_spaces`) in the degree `dim W` if it is `≥ 1`. -/
theorem bott_periodicity_of' (hW : 1 ≤ finrank ℝ W →
    (∀ x, diracKMap (finrank ℝ W) A (cliffBottHom0 (finrank ℝ W) A x) = x) ∧
      (∀ y, cliffBottHom0 (finrank ℝ W) A (diracKMap (finrank ℝ W) A y) = y)) :
    (∀ x, diracInverseMap W A (bottMap W A x) = x) ∧
      (∀ y, bottMap W A (diracInverseMap W A y) = y) :=
  bpOfIso_inverse (bpIso W) hW

/-- Vault `bott_periodicity` (inverse identities): for every finite-dimensional real inner product
space `W` and every graded C⋆-algebra `A`, the Bott map `β_A` and the Dirac map `α_A` are mutually
inverse, assuming Bott periodicity for coordinate spaces (vault
`bott_periodicity_for_coordinate_spaces`) for all `n ≥ 1` (`hcoord`). -/
theorem bott_periodicity_of
    (hcoord : ∀ n, 1 ≤ n → (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) :
    (∀ x, diracInverseMap W A (bottMap W A x) = x) ∧
      (∀ y, bottMap W A (diracInverseMap W A y) = y) :=
  bott_periodicity_of' (hcoord _)

/-- Vault `bott_periodicity`, case `dim W = 0` (unconditional). -/
theorem bott_periodicity_of_finrank_eq_zero (h : finrank ℝ W = 0) :
    (∀ x, diracInverseMap W A (bottMap W A x) = x) ∧
      (∀ y, bottMap W A (diracInverseMap W A y) = y) :=
  bott_periodicity_of' fun h1 => absurd h1 (by rw [h]; decide)

variable (A W)

/-- Vault `bott_periodicity` as an isomorphism `β_A : K(A) ≅ K(𝒞(W) ⊗̂ A)` (inverse `α_A`), given
coordinate periodicity for all `n ≥ 1`. -/
def bottEquivVOf (hcoord : ∀ n, 1 ≤ n → (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) : K A ≃+ K (cliffCoeffAlgV A W) where
  toFun := bottMap W A
  invFun := diracInverseMap W A
  left_inv := (bott_periodicity_of hcoord).1
  right_inv := (bott_periodicity_of hcoord).2
  map_add' := map_add _

end General

/-! ### Naturality in the coefficients -/

section Naturality

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']

/-- Vault `bott_periodicity_proof` (naturality, coordinate form):
`(id ⊗ ψ)_* β^n_{0,A} = β^n_{0,A'} ψ_*` on `K(A)` (all `n`). -/
theorem cliffBottHom0_natural (ψ : A →⋆ᵍ A') (n : ℕ) :
    (K.map (cliffCoeffAlgHom ψ n)).comp (cliffBottHom0 n A) =
      (cliffBottHom0 n A').comp (K.map ψ) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Θ, rfl⟩ := cliffFamilyClass0_surjective A x
  have e1 : cliffBottHom0 n A (cliffFamilyClass0 Θ) =
      cliffFamilyClass (cliffBottFamily (l := 0) n Θ) :=
    cliffBottHom0_cliffFamilyClass0 (k := n) Θ
  have e2 : K.map (cliffCoeffAlgHom ψ n) (cliffFamilyClass (cliffBottFamily (l := 0) n Θ)) =
      cliffFamilyClass (cliffFamilyHom ψ (cliffBottFamily (l := 0) n Θ)) :=
    cliffFamilyClass_cliffFamilyHom (n := n) ψ (cliffBottFamily (l := 0) n Θ)
  have e3 := congrArg cliffFamilyClass (cliffFamilyHom_cliffBottFamily (k := n) ψ Θ)
  have e4 : cliffBottHom0 n A' (cliffFamilyClass0 (cliffFamilyHom ψ Θ)) =
      cliffFamilyClass (cliffBottFamily (l := 0) n (cliffFamilyHom ψ Θ)) :=
    cliffBottHom0_cliffFamilyClass0 (k := n) (cliffFamilyHom ψ Θ)
  have e5 : K.map ψ (cliffFamilyClass0 Θ) = cliffFamilyClass0 (cliffFamilyHom ψ Θ) :=
    cliffFamilyClass0_cliffFamilyHom ψ Θ
  exact (congrArg (K.map (cliffCoeffAlgHom ψ n)) e1).trans (e2.trans (e3.trans
    (e4.symm.trans (congrArg (cliffBottHom0 n A') e5.symm))))

/-- `ε_A(b c⋆) = θ_{e_∅ ⊗ b, e_∅ ⊗ c}` on `Λ_0 ⊗ A`. -/
lemma bp_incl_pointHom_mul_star (b c : A) :
    (cliffCoeff A 0).incl (pointHom A (b * star c)) =
      θ A (HilbTensor.tmul A extUnit0 b) (HilbTensor.tmul A extUnit0 c) := by
  have hP : ∀ d : A, (pointUnitary A A).symm d = HilbTensor.tmul A extUnit0 d := fun d => by
    have h := (pointUnitary A A).symm_apply_apply (HilbTensor.tmul A extUnit0 d)
    rwa [pointUnitary_tmul, extEv0_unit0, one_smul] at h
  rw [incl_pointHom, ← θ_self_eq_leftMul]
  refine (EvenUnitary.embCompacts_toIsometry (pointUnitary A A).symm
    ⟨θ A b c, θ_mem_compacts b c⟩).symm.trans ?_
  rw [EvenIsometry.embCompacts_θ, EvenUnitary.toIsometry_apply, EvenUnitary.toIsometry_apply,
    hP, hP]

/-- `(id ⊗ ψ)(ε_A(b c⋆)) = ε_{A'}(ψ(b c⋆))`. -/
theorem bp_cliffCoeffHom_pointHom_mul_star (ψ : A →⋆ᵍ A') (b c : A) :
    cliffCoeffHom ψ 0 (pointHom A (b * star c)) = pointHom A' (ψ (b * star c)) := by
  apply GradedSubalgebra.incl_injective (S := cliffCoeff A' 0)
  have hK : GradedSubalgebra.infIdealToIdeal (cliffCommutant A A 0) 𝒦[A](ExtH 0 ⊗ᴴ[A] A)
      (pointHom A (b * star c)) =
      ⟨θ A (HilbTensor.tmul A extUnit0 b) (HilbTensor.tmul A extUnit0 c), θ_mem_compacts _ _⟩ :=
    Subtype.ext (bp_incl_pointHom_mul_star b c)
  refine (incl_cliffCoeffHom ψ _).trans ?_
  rw [hK, coeffCompacts_θ, coeffMap_tmul, coeffMap_tmul, map_mul, map_star,
    bp_incl_pointHom_mul_star]

/-- Graded ⋆-homomorphisms out of a C⋆-algebra that agree on all products `b c⋆` are equal
(`a = lim a e` along an approximate unit of self-adjoint elements). -/
theorem bp_gradedHom_ext_mul_star {B D : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] [NonUnitalCStarAlgebra D] [Grading D] {f g : B →⋆ᵍ D}
    (h : ∀ b c : B, f (b * star c) = g (b * star c)) : f = g := by
  refine GradedHom.ext fun a => ?_
  have hl := CStarAlgebra.increasingApproximateUnit (A := B)
  have _ := hl.neBot
  have ht : Filter.Tendsto (fun e : B => a * e) (CStarAlgebra.approximateUnit B) (nhds a) :=
    hl.tendsto_mul_left a
  have hf := ((NonUnitalStarAlgHom.continuous_of_cstar f.toNonUnitalStarAlgHom).tendsto a).comp ht
  have hg := ((NonUnitalStarAlgHom.continuous_of_cstar g.toNonUnitalStarAlgHom).tendsto a).comp ht
  refine tendsto_nhds_unique hf (hg.congr' ?_)
  filter_upwards [hl.eventually_isSelfAdjoint] with e he
  have h1 : a * e = a * star e := by rw [he.star_eq]
  change g (a * e) = f (a * e)
  rw [h1, h]

/-- Vault `bott_periodicity_proof` (case `n = 0`): `(id ⊗ ψ) ε_A = ε_{A'} ψ` on values. -/
theorem cliffCoeffHom_comp_pointHom (ψ : A →⋆ᵍ A') :
    (cliffCoeffHom ψ 0).comp (pointHom A) = (pointHom A').comp ψ :=
  bp_gradedHom_ext_mul_star fun b c => bp_cliffCoeffHom_pointHom_mul_star ψ b c

/-- Vault `bott_periodicity_proof` (case `n = 0`): `(id ⊗ ψ) ε_A = ε_{A'} ψ`. -/
theorem cliffPointHom_natural (ψ : A →⋆ᵍ A') :
    (cliffCoeffAlgHom ψ 0).comp (cliffPointHom A) = (cliffPointHom A').comp ψ :=
  GradedHom.ext fun a => ZeroAtInftyContinuousMap.ext fun _ =>
    DFunLike.congr_fun (cliffCoeffHom_comp_pointHom ψ) a

/-- Naturality of the coordinate Bott maps (`n ≥ 1`: `cliffBottHom0_natural`; `n = 0`:
functoriality and `cliffPointHom_natural`). -/
theorem bpBottCoord_natural (ψ : A →⋆ᵍ A') (n : ℕ) :
    (K.map (cliffCoeffAlgHom ψ n)).comp (bpBottCoord A n) =
      (bpBottCoord A' n).comp (K.map ψ) := by
  cases n with
  | zero =>
    exact ((K.map_comp _ _).symm.trans (congrArg K.map (cliffPointHom_natural ψ))).trans
      (K.map_comp _ _)
  | succ m => exact cliffBottHom0_natural ψ (m + 1)

/-- Vault `bott_periodicity` (naturality): `(id ⊗ ψ)_* ∘ β_A = β_{A'} ∘ ψ_*` for every graded
⋆-homomorphism `ψ : A → A'`, with `id ⊗ ψ : 𝒞(W) ⊗̂ A → 𝒞(W) ⊗̂ A'`. -/
theorem bottMap_natural (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (ψ : A →⋆ᵍ A') :
    (K.map (cliffCoeffAlgHomV ψ W)).comp (bottMap W A) = (bottMap W A').comp (K.map ψ) := by
  have h1 : (cliffCoeffAlgHomV ψ W).comp (cliffCoeffAlgRhoOfCoord A (bpIso W)) =
      (cliffCoeffAlgRhoOfCoord A' (bpIso W)).comp
        (cliffCoeffAlgHom ψ (Module.finrank ℝ W)) :=
    cliffCoeffFunHom_comp_cliffFunIso ψ _ _ _
  have h2 : (K.map (cliffCoeffAlgHomV ψ W)).comp (K.map (cliffCoeffAlgRhoOfCoord A (bpIso W))) =
      (K.map (cliffCoeffAlgRhoOfCoord A' (bpIso W))).comp
        (K.map (cliffCoeffAlgHom ψ (Module.finrank ℝ W))) :=
    ((K.map_comp _ _).symm.trans (congrArg K.map h1)).trans (K.map_comp _ _)
  exact (AddMonoidHom.comp_assoc _ _ _).symm.trans
    ((congrArg (fun f => AddMonoidHom.comp f (bpBottCoord A (Module.finrank ℝ W))) h2).trans
      ((AddMonoidHom.comp_assoc _ _ _).trans
        ((congrArg ((K.map (cliffCoeffAlgRhoOfCoord A' (bpIso W))).comp)
          (bpBottCoord_natural ψ (Module.finrank ℝ W))).trans
          (AddMonoidHom.comp_assoc _ _ _).symm)))

end Naturality

/-! ### Restatement with Clifford algebras: `K(A) ≅ K(C₀(ℝⁿ, Cliff(ℝⁿ) ⊗̂ A))` -/

section CliffordRestatement

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Bott periodicity for coordinate spaces with Clifford algebras: given the two inverse identities
of `bott_periodicity_for_coordinate_spaces`, `K(A) ≅ K(C₀(ℝⁿ, Cliff(ℝⁿ) ⊗̂ A))`, the composite of
`β^n_{0,A}` and the comparison `cliffCoeffAlgKEquiv : K(𝒞_n ⊗̂ A) ≅ K(C₀(ℝⁿ, Cliff_n ⊗̂ A))`. -/
def bottCliffEquivOf {n : ℕ} (h : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
    (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) : K A ≃+ K (C₀(V n, CliffTensor A n)) :=
  (bottEquivOf A h).trans (cliffCoeffAlgKEquiv A n)

lemma bottCliffEquivOf_apply {n : ℕ} (h : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
    (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) (x : K A) :
    bottCliffEquivOf A h x = cliffCoeffAlgKEquiv A n (cliffBottHom0 n A x) := rfl

lemma bottCliffEquivOf_symm_apply {n : ℕ}
    (h : (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
      (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) (y : K (C₀(V n, CliffTensor A n))) :
    (bottCliffEquivOf A h).symm y = diracKMap n A ((cliffCoeffAlgKEquiv A n).symm y) := rfl

/-- The case `n = 0` (unconditional): `(ε_A)_* : K(A) ≅ K(𝒞_0 ⊗̂ A)`. -/
def bottEquivZero : K A ≃+ K (cliffCoeffAlg A 0) where
  toFun := K.map (cliffPointHom A)
  invFun := K.map (bpPointInv A)
  left_inv := bpBottCoord_zero_inverse.1
  right_inv := bpBottCoord_zero_inverse.2
  map_add' := map_add _

/-- The case `n = 0` with Clifford algebras: `K(A) ≅ K(C₀(ℝ⁰, Cliff(ℝ⁰) ⊗̂ A))`. -/
def bottCliffEquivZero : K A ≃+ K (C₀(V 0, CliffTensor A 0)) :=
  (bottEquivZero A).trans (cliffCoeffAlgKEquiv A 0)

/-- Bott periodicity with Clifford algebras in every degree, given coordinate periodicity for all
`n ≥ 1`: `K(A) ≅ K(C₀(ℝⁿ, Cliff(ℝⁿ) ⊗̂ A))` (`β^n_{0,A}` for `n ≥ 1`, `(ε_A)_*` for `n = 0`,
followed by `cliffCoeffAlgKEquiv`). -/
def bottCliffEquivOf' (hcoord : ∀ n, 1 ≤ n → (∀ x, diracKMap n A (cliffBottHom0 n A x) = x) ∧
    (∀ y, cliffBottHom0 n A (diracKMap n A y) = y)) (n : ℕ) :
    K A ≃+ K (C₀(V n, CliffTensor A n)) :=
  ({ toFun := bpBottCoord A n
     invFun := bpDiracCoord A n
     left_inv := (bpCoord_inverse (hcoord n)).1
     right_inv := (bpCoord_inverse (hcoord n)).2
     map_add' := map_add _ } : K A ≃+ K (cliffCoeffAlg A n)).trans (cliffCoeffAlgKEquiv A n)

end CliffordRestatement

end IndexTheory.Bott
