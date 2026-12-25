/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.BottDiracLeftInverse
public import IndexTheory.Real.DiracBottCommutation
public import IndexTheory.Bott.BottPeriodicity

@[expose] public section

/-!
# Real Bott periodicity

Vault: `statements/bott_periodicity.md`, `statements/bott_periodicity_for_coordinate_spaces.md`
(Real versions, identity base involution).

* `rdiracKMap_rcliffBottHom0`, `rdiracMap_rcliffBottHom`, `rcliffBottHom0_rdiracKMap`: the three
  identities on `KR` (Real `bott_dirac_left_inverse` for `l = 0` and `l = n`, Real
  `dirac_bott_commutation`);
* the orthogonal action on `KR`: `rcliffKRho_mul`, `rcliffKRho_one`, `rcliffKRho_eq_of_path`,
  `rcliffKRho_blockSwap` (`R_h = R_{1 ⊕ (-1)}`), `rcliffBottHom_comp_rcliffKRho`;
* **`rbott_periodicity_for_coordinate_spaces`**: `β^n_{0,A} : KR(A) → KR(𝒞_n ⊗̂ A)` and
  `α^n_{0,A} = (d_{n,A})_*` are mutually inverse (from the plain group-theoretic core
  `bp_rightInverse_of`); `rbottEquivCoord : KR(A) ≃+ KR(𝒞_n ⊗̂ A)`, whose inverse is
  compatible with `KR → K` (`forget_rbottEquivCoord_symm`).
-/

noncomputable section

open scoped ZeroAtInfty ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott
open Analysis.Exterior (V)

universe u

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-! ### The orthogonal action on `KR` -/

section Orthogonal

variable {m : ℕ}

theorem rcliffKRho_mul (g g' : V m ≃ₗᵢ[ℝ] V m) :
    (rcliffKRho A g).comp (rcliffKRho A g') = rcliffKRho A (g * g') :=
  (KR.map_comp (rcliffCoeffAlgRho A g) (rcliffCoeffAlgRho A g')).symm.trans
    (KR.map_congr (cliffCoeffAlgRho_mul g g').symm)

theorem rcliffKRho_one : rcliffKRho A (1 : V m ≃ₗᵢ[ℝ] V m) = AddMonoidHom.id _ :=
  (KR.map_congr (ψ' := RGradedHom.id _) (cliffCoeffAlgRho_one (A := A) (m := m))).trans KR.map_id

/-- For a continuous path `θ ↦ g_θ` in `O(m)`, `R_{g_0} = R_{g_1}` on `KR`. -/
theorem rcliffKRho_eq_of_path {g : unitInterval → V m ≃ₗᵢ[ℝ] V m}
    (hg : Continuous fun s => (g s : V m →L[ℝ] V m)) : rcliffKRho A (g 0) = rcliffKRho A (g 1) :=
  KR.map_eq_of_homotopic ⟨fun s => cliffCoeffAlgRho A (g s),
    fun f => continuous_cliffRhoFun hg f, rfl, rfl⟩
    fun s => (rcliffCoeffAlgRho A (g s)).isReal

/-- `R_h = R_{1 ⊕ (-1)}` on `KR`. -/
theorem rcliffKRho_blockSwap {n : ℕ} :
    rcliffKRho A (blockSwap n) = rcliffKRho A (cliffBottOplus n (LinearIsometryEquiv.neg ℝ)) := by
  have h := rcliffKRho_eq_of_path A (continuous_bpRot (n := n))
  rwa [bpRot_zero, bpRot_one] at h

lemma rbp_cliffKRho_neg_neg {n : ℕ} (x : KR (cliffCoeffAlg A n)) :
    rcliffKRho A (LinearIsometryEquiv.neg ℝ) (rcliffKRho A (LinearIsometryEquiv.neg ℝ) x) = x := by
  have h := DFunLike.congr_fun (rcliffKRho_mul A (LinearIsometryEquiv.neg ℝ : V n ≃ₗᵢ[ℝ] V n)
    (LinearIsometryEquiv.neg ℝ)) x
  rw [AddMonoidHom.comp_apply] at h
  rw [h, bp_neg_mul_neg, rcliffKRho_one]
  rfl

theorem rcliffBottHom_rcliffKRho_rcliffFamilyClass (k : ℕ) {l : ℕ} (r : V l ≃ₗᵢ[ℝ] V l)
    {H : RGHilb ℂ} [TopologicalSpace.SeparableSpace H] {Θ : CliffFamily H.toGHilb A l}
    (hΘ : Θ.IsReal) :
    rcliffBottHom k l A (rcliffKRho A r (rcliffFamilyClass H hΘ)) =
      rcliffKRho A (cliffBottOplus k r) (rcliffBottHom k l A (rcliffFamilyClass H hΘ)) := by
  have e5 := rcliffFamilyClass_congr (H := H)
    (cliffBottFamily_cliffFamilyRho (k := k) r Θ)
    (isReal_cliffBottFamily (H := H) k (isReal_cliffFamilyRho r hΘ))
    (isReal_cliffFamilyRho (cliffBottOplus k r) (isReal_cliffBottFamily k hΘ))
  exact (congrArg (rcliffBottHom k l A) (rcliffKRho_rcliffFamilyClass (H := H) r hΘ)).trans
    ((rcliffBottHom_rcliffFamilyClass (k := k) (H := H) (isReal_cliffFamilyRho r hΘ)).trans
      (e5.trans ((rcliffKRho_rcliffFamilyClass (H := H) (cliffBottOplus k r)
        (isReal_cliffBottFamily k hΘ)).symm.trans (congrArg (rcliffKRho A (cliffBottOplus k r))
          (rcliffBottHom_rcliffFamilyClass (k := k) (H := H) hΘ).symm))))

/-- `β^k_{l,A} ∘ R_r = R_{1⊕r} ∘ β^k_{l,A}` on `KR`. -/
theorem rcliffBottHom_comp_rcliffKRho (k : ℕ) {l : ℕ} (r : V l ≃ₗᵢ[ℝ] V l) :
    (rcliffBottHom k l A).comp (rcliffKRho A r) =
      (rcliffKRho A (cliffBottOplus k r)).comp (rcliffBottHom k l A) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass_surjective A l x
  exact rcliffBottHom_rcliffKRho_rcliffFamilyClass A k r (H := RGHilb.of StdHilb) hΘ

end Orthogonal

/-! ### The commutation identity on `KR` -/

theorem rcliffBottHom0_rdiracKMap_rcliffFamilyClass (n : ℕ) {H : RGHilb ℂ}
    [TopologicalSpace.SeparableSpace H] {Θ : CliffFamily H.toGHilb A n} (hΘ : Θ.IsReal) :
    rcliffBottHom0 n A (rdiracKMap n A (rcliffFamilyClass H hΘ)) =
      rdiracMap n n A
        (rcliffKRho A (blockSwap n) (rcliffBottHom n n A (rcliffFamilyClass H hΘ))) :=
  (congrArg (rcliffBottHom0 n A) (rdiracKMap_rcliffFamilyClass (H := H) hΘ)).trans
    ((rcliffBottHom0_rcliffDiracClass (blockSwap n) blockSwap_appendVec (H := H) hΘ).trans
      ((rdiracMap_rcliffFamilyClass (H := H)
        (isReal_cliffFamilyRho (blockSwap n) (isReal_cliffBottFamily n hΘ))).symm.trans
        (congrArg (rdiracMap n n A) ((rcliffKRho_rcliffFamilyClass (H := H) (blockSwap n)
          (isReal_cliffBottFamily n hΘ)).symm.trans (congrArg (rcliffKRho A (blockSwap n))
            (rcliffBottHom_rcliffFamilyClass (k := n) (H := H) hΘ).symm)))))

/-- Vault `dirac_bott_commutation` (Real version):
`β^n_{0,A} ∘ α^n_{0,A} = α^n_{n,A} ∘ R_h ∘ β^n_{n,A}` on `KR(𝒞_n ⊗̂ A)`. -/
theorem rcliffBottHom0_rdiracKMap (n : ℕ) (x : KR (cliffCoeffAlg A n)) :
    rcliffBottHom0 n A (rdiracKMap n A x) =
      rdiracMap n n A (rcliffKRho A (blockSwap n) (rcliffBottHom n n A x)) := by
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass_surjective A n x
  exact rcliffBottHom0_rdiracKMap_rcliffFamilyClass A n (H := RGHilb.of StdHilb) hΘ

/-! ### Real Bott periodicity in coordinates -/

/-- **Real Bott periodicity** (vault `bott_periodicity_for_coordinate_spaces`, Real version):
`β^n_{0,A} : KR(A) → KR(𝒞_n ⊗̂ A)` and `α^n_{0,A} = (d_{n,A})_*` are mutually inverse. -/
theorem rbott_periodicity_for_coordinate_spaces (n : ℕ) :
    (∀ x, rdiracKMap n A (rcliffBottHom0 n A x) = x) ∧
      (∀ y, rcliffBottHom0 n A (rdiracKMap n A y) = y) :=
  ⟨rdiracKMap_rcliffBottHom0 A n, bp_rightInverse_of _ _ _ (rdiracMap n n A) _ _
    (rcliffKRho A (LinearIsometryEquiv.neg ℝ)) (rdiracKMap_rcliffBottHom0 A n)
    (rdiracMap_rcliffBottHom (k := n) (l := n) (A := A)) (rcliffBottHom0_rdiracKMap A n)
    (rcliffKRho_blockSwap A)
    (fun x => DFunLike.congr_fun (rcliffBottHom_comp_rcliffKRho A n
      (LinearIsometryEquiv.neg ℝ : V n ≃ₗᵢ[ℝ] V n)) x) (rbp_cliffKRho_neg_neg A)⟩

/-- Real Bott periodicity in coordinates as an isomorphism `KR(A) ≅ KR(𝒞_n ⊗̂ A)`. -/
def rbottEquivCoord (n : ℕ) : KR A ≃+ KR (cliffCoeffAlg A n) where
  toFun := rcliffBottHom0 n A
  invFun := rdiracKMap n A
  left_inv := (rbott_periodicity_for_coordinate_spaces A n).1
  right_inv := (rbott_periodicity_for_coordinate_spaces A n).2
  map_add' := map_add _

@[simp] lemma rbottEquivCoord_apply (n : ℕ) (x : KR A) :
    rbottEquivCoord A n x = rcliffBottHom0 n A x := rfl

@[simp] lemma rbottEquivCoord_symm_apply (n : ℕ) (y : KR (cliffCoeffAlg A n)) :
    (rbottEquivCoord A n).symm y = rdiracKMap n A y := rfl

/-- `KR → K` intertwines the Real and the plain Bott isomorphisms (on the inverse side,
`forget_rdiracKMap`). -/
theorem forget_rbottEquivCoord_symm (n : ℕ) (y : KR (cliffCoeffAlg A n)) :
    KR.forget ((rbottEquivCoord A n).symm y) = (bottEquivCoord A n).symm (KR.forget y) :=
  forget_rdiracKMap n A y

end IndexTheory.Real
