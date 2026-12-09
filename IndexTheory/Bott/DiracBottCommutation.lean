/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.DiracConstruction
public import IndexTheory.Bott.DiracFamilyForm
public import IndexTheory.Bott.BottFamily
public import IndexTheory.Bott.CliffordFamilyNaturality
public import IndexTheory.Bott.BottDiracLeftInverseZero

@[expose] public section

/-!
# Dirac and Bott maps in different variables commute

Vault: `statements/dirac_bott_commutation.md`, with the proof
`proofs/dirac_bott_commutation_proof.md`. Plain (complex) version only, in family form.

## Main statement

* `cliffBottHom0_cliffDiracClass` (C1): for the block exchange `h` of `ℝ^{2n} = ℝⁿ × ℝⁿ`
  (`hh : h (x, y) = (y, x)`) and an `n`-family `Θ` on a separable `H`,
  `β^n_{0,A}(∂_δ Θ) = J(ρ_h β^n Θ)`; with `α^n_{0,A}[Θ]_n = ∂_δ Θ` (`cliffDiracClass`) and
  `α^n_{n,A}[Ψ]_{2n} = J(Ψ)` (`familyAlphaClass`) this is
  `β^n_{0,A} α^n_{0,A} = α^n_{n,A} R_h β^n_{n,A}` on classes of families.

## Proof structure

* `∂_δ Θ = [L²(ℝⁿ) ⊗ (Λ_n ⊗ (H ⊗ A)), χ⁰_1] = [Φ₀]_0` for a lift `χ⁰` of `σ^{Θ^♮}` in `𝒦` and
  `Φ_t = 𝗐 χ⁰_t 𝗐⁻¹` on `H' ⊗ A`, `H' = L²(ℝⁿ) ⊗ (Λ_n ⊗ H)` (`dbcW`, `dbcPhi`), so the left side
  is `[β^n Φ₁]_n` (`cliffBottHom0_cliffFamilyClass0`; `H'` is separable,
  `dbc_separableSpace_dcH'`).
* The lift `χ_t = α̂⁻¹(β^n Φ_t)` (`dbcLift`, with the inverse `dbcAlphaInv` of `α̂`, built from
  `piFamInv` and `dbc_mem_dcKG_of_alphaHatK`), so `α̂(χ_1) = β^n Φ₁` by construction and the right
  side is `[α̂(χ_1)]_n` (`cliffFamilyClass_alphaHat`) once `(χ_t)` lifts `σ^{Ψ^♮}`
  (`dbc_isLift`, `Ψ = ρ_h β^n Θ`).
* The lift property is checked on the generators `u`, `v` (`dbc_isLift_diracSum_iff`) by a
  pointwise-in-`y` estimate (`dbc_pointwise_u`, `dbc_pointwise_v`,
  `dbc_norm_sub_dbcAlphaInv_le`). The values at `y` of operators on `L²(ℝⁿ) ⊗ (E ⊗ C₀(ℝⁿ, A))`
  are taken with the evaluation homomorphisms `dbcEv`, `dbcEvL` (`T ↦ W_y (T ⊗ 1) W_y⁻¹`, defined
  on all adjointable operators; `dbcEvL_ampl`, `dbcEvL_idT`, `dbcEvL_mulHom`,
  `dbcEvL_diracCalc`, `dbcEvL_compacts`).
* The slice formula `dbc_key`: `α̂(f(D_t) M_{Ψ^♮(c)_t})(y) =
  (1 ⊗̂ 𝗐 f(D⁰_t) 𝗐⁻¹) (b_y ⋆ (1 ⊗̂ 𝗐 M_{Θ(·)_t} 𝗐⁻¹))(c)`, from the formula of `Ψ` at `(x, y)`
  (`dbc_coeffVal_famDatum`, via `Ω = 𝖺⁻¹ (Λ(h) ⊗ 1) 𝗃_H`, `dbcOmega`), the transport identity
  `𝗏 𝖺⁻¹ (1 ⊗ Ω) = (1 ⊗ 𝗐) 𝗌` (`dbc_transport`; its key input is `dbc_extFlip`:
  `𝗃⁻¹ Λ(h) 𝗃` is the graded flip of `Λ_n ⊗ Λ_n`, proved by the uniqueness principle
  `dbc_eq_extMapOp` for operators intertwining the creation operators) and the conjugation
  rules of the flip `𝗌` (`dbcU'_conj_ampl`, `dbcU'_conj_idT_oneTensor`,
  `dbcU'_conj_idT_tensorOne`, `dbcU'_conj_mulHom`).
* `dbc_li0Unitary_apply`: the unitary `𝗃_F (1 ⊗ P⁻¹) : Λ_n ⊗ F ≅ Λ_{n+0} ⊗ F` is the identity,
  so `β^n Φ_t` at `y` is `b_y ⋆ (1 ⊗̂ Φ_t)` (`dbc_incl_dbcBeta`).

## Deviations

* The vault's lift `χ_t = (ι χ⁰_t) ⋆ (1 ⊗ B̃)` is replaced by `χ_t = α̂⁻¹(β^n Φ_t)`; the two agree
  (`α̂` is injective), and the lift property is verified through `α̂` (pointwise in `y`) instead of
  through the multiplier-level graded sum `(ι χ⁰_t) ⋆ (1 ⊗ B̃)`. No commutativity of graded sums
  is needed: the identities are checked on the generators `u`, `v`.
* `h` enters only through `hh`.
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra HilbTensor
open Analysis.Exterior (V stdVec appendVec)

/-! ### Separability of Hilbert-space tensor products -/

section Separable

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul ℂᵐᵒᵖ E] [CStarModule ℂᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F]

/-- `E ⊗_ι F` is separable if `E` and `F` are (the simple tensors of countable dense subsets
span a dense subspace). -/
theorem dbc_separableSpace_tensor (ι : ℂ →⋆ᵍ 𝓛[B](F)) [TopologicalSpace.SeparableSpace E]
    [TopologicalSpace.SeparableSpace F] : TopologicalSpace.SeparableSpace (E ⊗_[ι] F) := by
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense E
  obtain ⟨t, ht, htd⟩ := TopologicalSpace.exists_countable_dense F
  set S : Set (E ⊗_[ι] F) := (fun p : E × F => InteriorTensor.tmul ι p.1 p.2) '' (s ×ˢ t)
  have hS : S.Countable := (hs.prod ht).image _
  set P := (Submodule.span ℂ S).topologicalClosure
  have hPc : IsClosed (P : Set (E ⊗_[ι] F)) := Submodule.isClosed_topologicalClosure _
  have hsnd : ∀ x : E, Continuous fun y : F => InteriorTensor.tmul ι x y := fun x =>
    AddMonoidHomClass.continuous_of_bound (InteriorTensor.tmulₗ ι x) ‖x‖ fun y =>
      InteriorTensor.norm_tmul_le_mul ι x y
  have h1 : ∀ y ∈ t, ∀ x : E, InteriorTensor.tmul ι x y ∈ P := fun y hy x => by
    have hcl : IsClosed {x : E | InteriorTensor.tmul ι x y ∈ P} :=
      hPc.preimage (InteriorTensor.continuous_tmul_fst ι y)
    have hsub : s ⊆ {x : E | InteriorTensor.tmul ι x y ∈ P} := fun x hx =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    have := hcl.closure_subset_iff.2 hsub
    rw [hsd.closure_eq] at this
    exact this (Set.mem_univ x)
  have h2 : ∀ x : E, ∀ y : F, InteriorTensor.tmul ι x y ∈ P := fun x y => by
    have hcl : IsClosed {y : F | InteriorTensor.tmul ι x y ∈ P} := hPc.preimage (hsnd x)
    have := hcl.closure_subset_iff.2 fun y hy => h1 y hy x
    rw [htd.closure_eq] at this
    exact this (Set.mem_univ y)
  have hle : Submodule.span ℂ (Set.range fun p : E × F => InteriorTensor.tmul ι p.1 p.2) ≤ P :=
    Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact h2 p.1 p.2)
  have hdense : Dense (P : Set (E ⊗_[ι] F)) := (InteriorTensor.dense_span_tmul ι).mono hle
  have huniv : (P : Set (E ⊗_[ι] F)) = Set.univ := by
    rw [← hPc.closure_eq]; exact hdense.closure_eq
  have hsep : TopologicalSpace.IsSeparable (P : Set (E ⊗_[ι] F)) :=
    (hS.isSeparable.span (R := ℂ)).closure
  rw [huniv] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep

/-- `H' = L²(ℝⁿ) ⊗ (Λ_n ⊗ H)` is separable for separable `H`. -/
instance dbc_separableSpace_dcH' (n : ℕ) (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H] :
    TopologicalSpace.SeparableSpace (dcH' n H) := by
  have : TopologicalSpace.SeparableSpace (L2H n) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (GHilb.L2 n))
  have : TopologicalSpace.SeparableSpace (ExtH n) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (GHilb.exterior n))
  have : TopologicalSpace.SeparableSpace (ExtH n ⊗ᴴ[ℂ] H) := dbc_separableSpace_tensor _
  exact dbc_separableSpace_tensor _

end Separable


/-! ### The inverse of `α̂` -/

section AlphaInv

variable (k l : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] (H : GHilb ℂ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

/-- The inverse `F ↦ 𝖺'⁻¹ Π_{E'}⁻¹(y ↦ 𝗏⁻¹ F(y) 𝗏) 𝖺'` of `alphaHatK`, on all compact
families. -/
def dbcAlphaInvK : C₀(Y, 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) →⋆ᵍ
    𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k) :=
  (dcAssocL k l A H Y).symm.toIsometry.embCompacts.comp
    ((piFamInv (dcE' k l H)).comp (C0.map (dcV k l A H).symm.toIsometry.embCompacts))

variable {k l A H Y}

theorem alphaHatK_dbcAlphaInvK (F : C₀(Y, 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)))) :
    alphaHatK k l A H Y (dbcAlphaInvK k l A H Y F) = F := by
  have h1 : (dcAssocL k l A H Y).toIsometry.embCompacts (dbcAlphaInvK k l A H Y F) =
      piFamInv (dcE' k l H) (C0.map (dcV k l A H).symm.toIsometry.embCompacts F) :=
    evenUnitary_embCompacts_symm _ _
  have h2 : alphaHatK k l A H Y (dbcAlphaInvK k l A H Y F) =
      C0.map (dcV k l A H).toIsometry.embCompacts (piFam (dcE' k l H)
        ((dcAssocL k l A H Y).toIsometry.embCompacts (dbcAlphaInvK k l A H Y F))) := rfl
  refine h2.trans ((congrArg (C0.map (dcV k l A H).toIsometry.embCompacts)
    ((congrArg (piFam (dcE' k l H)) h1).trans (piFam_piFamInv _))).trans ?_)
  exact ZeroAtInftyContinuousMap.ext fun y => evenUnitary_embCompacts_symm _ _

set_option maxHeartbeats 400000 in
-- unification through the `C₀(Y, A)`-module structures is slow
/-- A compact operator whose `α̂`-values graded-commute with all `ĉ(e_j) ⊗ 1` lies in `K^G`
(converse of `alphaHatK_mem`). -/
theorem dbc_mem_dcKG_of_alphaHatK (X : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k))
    (hX : ∀ y j, GradedCommutesWith
      (alphaHatK k l A H Y X y : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)))
      (cliffTensor A (dcH' k H ⊗ᴴ[A] A) l (stdVec j))) :
    (X : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) ∈ dcKG k l A H Y := by
  have hg : ∀ j : Fin l, GradedCommutesWith (X : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k))
      (idT (k := k) (gOp k l A H Y j)) := fun j => by
    have h3 : ∀ y, GradedCommutesWith (piFam (dcE' k l H)
        ((dcAssocL k l A H Y).toIsometry.embCompacts X) y : 𝓛[A](dcE' k l H ⊗ᴴ[A] A))
        (tensorOne A (dcE' k l H) A (oneTensor ℂ (L2H k) (dcE k l H)
          (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j)))))) := by
      intro y
      have e1 : (dcV k l A H).symm.conj
          (alphaHatK k l A H Y X y : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) =
          (piFam (dcE' k l H) ((dcAssocL k l A H Y).toIsometry.embCompacts X) y :
            𝓛[A](dcE' k l H ⊗ᴴ[A] A)) :=
        (congrArg (dcV k l A H).symm.conj (coe_alphaHatK_apply X y)).trans
          (EvenUnitary.conj_symm_conj _ _)
      have e2 : (dcV k l A H).symm.conj (cliffTensor A (dcH' k H ⊗ᴴ[A] A) l (stdVec j)) =
          tensorOne A (dcE' k l H) A (oneTensor ℂ (L2H k) (dcE k l H)
            (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j))))) :=
        EvenUnitary.symm_conj_eq_of_conj_eq _ (dcV_conj j)
      exact (congrArg₂ GradedCommutesWith e1 e2).mp ((hX y j).map (dcV k l A H).symm.conj)
    have h5 := (gradedCommutesWith_tensorOne_iff _ (Or.inr
      (((isOdd_cliffOp _).map (tensorOne ℂ (ExtH (k + l)) H)).map
        (oneTensor ℂ (L2H k) (dcE k l H))))).2 h3
    have e3 : (dcAssocL k l A H Y).symm.conj
        (((dcAssocL k l A H Y).toIsometry.embCompacts X :
          𝒦[C₀(Y, A)](dcE' k l H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
            𝓛[C₀(Y, A)](dcE' k l H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =
        (X : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) :=
      (congrArg (dcAssocL k l A H Y).symm.conj (EvenUnitary.embCompacts_toIsometry _ X)).trans
        (EvenUnitary.conj_symm_conj _ _)
    have e4 : (dcAssocL k l A H Y).symm.conj
        (tensorOne C₀(Y, A) (dcE' k l H) C₀(Y, A) (oneTensor ℂ (L2H k) (dcE k l H)
          (tensorOne ℂ (ExtH (k + l)) H (cliffOp (k + l) (stdVec (Fin.natAdd k j)))))) =
        idT (k := k) (gOp k l A H Y j) :=
      EvenUnitary.symm_conj_eq_of_conj_eq _ (dcAssocL_conj_idT j)
    exact (congrArg₂ GradedCommutesWith e3 e4).mp (h5.map (dcAssocL k l A H Y).symm.conj)
  refine mem_compactCommutant.2 ⟨?_, X.2⟩
  rintro S ⟨j, rfl | rfl⟩
  · exact hg j
  · rw [idT_neg]; exact (hg j).neg_right

/-- The values of `dbcAlphaInvK` on families in `𝒦^{H'}_{l,A}` lie in `K^G`. -/
theorem dbcAlphaInvK_mem (F : C₀(Y, (cliffCompacts (dcH' k H) A l).Carrier)) :
    ((dbcAlphaInvK k l A H Y (C0.map (GradedSubalgebra.infIdealToIdeal
        (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l) 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) F)) :
      𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) ∈ dcKG k l A H Y := by
  have e := alphaHatK_dbcAlphaInvK (k := k) (l := l) (A := A) (H := H) (Y := Y)
    (C0.map (GradedSubalgebra.infIdealToIdeal
        (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l) 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) F)
  refine dbc_mem_dcKG_of_alphaHatK _ fun y j => ?_
  have e' : (alphaHatK k l A H Y (dbcAlphaInvK k l A H Y (C0.map (GradedSubalgebra.infIdealToIdeal
        (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l) 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) F)) y :
      𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) = (cliffCompacts (dcH' k H) A l).incl (F y) :=
    congrArg (fun G : C₀(Y, 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) =>
      ((G y : 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) :
        𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)))) e
  exact (congrArg (fun T => GradedCommutesWith T
    (cliffTensor A (dcH' k H ⊗ᴴ[A] A) l (stdVec j))) e').mpr
    ((GradedCommutesWith.iff_of_isOdd (isOdd_cliffTensor A _ _)).2
      ((mem_cliffCompactsGen_iff_basis.1 (F y).2).2 j))

variable (k l A H Y) in
/-- The inverse `α̂⁻¹ : C₀(Y, 𝒦^{H'}_{l,A}) → K^G` of `α̂`. -/
def dbcAlphaInv : C₀(Y, (cliffCompacts (dcH' k H) A l).Carrier) →⋆ᵍ (dcKG k l A H Y).Carrier :=
  (dcKG k l A H Y).lift ((𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)).incl.comp
    ((dbcAlphaInvK k l A H Y).comp (C0.map (GradedSubalgebra.infIdealToIdeal
        (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l) 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))))))
    dbcAlphaInvK_mem

/-- `α̂ ∘ α̂⁻¹ = id`. -/
theorem alphaHatHom_dbcAlphaInv (F : C₀(Y, (cliffCompacts (dcH' k H) A l).Carrier)) :
    alphaHatHom k l A H Y (dbcAlphaInv k l A H Y F) = F := by
  refine ZeroAtInftyContinuousMap.ext fun y => Subtype.ext ?_
  have hα := alphaHatK_dbcAlphaInvK (k := k) (l := l) (A := A) (H := H) (Y := Y)
    (C0.map (GradedSubalgebra.infIdealToIdeal
        (cliffCommutant A (dcH' k H ⊗ᴴ[A] A) l) 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) F)
  exact congrArg (fun G : C₀(Y, 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) =>
    ((G y : 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)))) hα

theorem dbc_alphaHatK_injective : Function.Injective (alphaHatK k l A H Y) := fun _ _ hX =>
  EvenIsometry.embCompacts_injective (dcAssocL k l A H Y).toIsometry
    (piFam_injective (K := dcE' k l H) (ZeroAtInftyContinuousMap.ext fun y =>
      EvenIsometry.embCompacts_injective (dcV k l A H).toIsometry (DFunLike.congr_fun hX y)))

theorem dbcAlphaInvK_alphaHatK (X : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) :
    dbcAlphaInvK k l A H Y (alphaHatK k l A H Y X) = X :=
  dbc_alphaHatK_injective (alphaHatK_dbcAlphaInvK _)

/-- If `‖α̂(X)(y) - F(y)‖ ≤ ε` for all `y`, then `‖X - α̂⁻¹(F)‖ ≤ ε`. -/
theorem dbc_norm_sub_dbcAlphaInvK_le (X : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k))
    (F : C₀(Y, 𝒦[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)))) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ y, ‖(alphaHatK k l A H Y X y : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) -
      (F y : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A)))‖ ≤ ε) :
    ‖(X : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) -
      (dbcAlphaInvK k l A H Y F : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k))‖ ≤ ε := by
  have e : X - dbcAlphaInvK k l A H Y F =
      dbcAlphaInvK k l A H Y (alphaHatK k l A H Y X - F) :=
    ((map_sub (dbcAlphaInvK k l A H Y) _ _).trans
      (congrArg (· - dbcAlphaInvK k l A H Y F) (dbcAlphaInvK_alphaHatK X))).symm
  have h1 : ‖X - dbcAlphaInvK k l A H Y F‖ ≤ ‖alphaHatK k l A H Y X - F‖ :=
    (congrArg (‖·‖) e).trans_le
      (NonUnitalStarAlgHom.norm_apply_le (dbcAlphaInvK k l A H Y).toNonUnitalStarAlgHom _)
  exact h1.trans (C0.norm_le_of_forall hε fun y => hX y)

/-- `dbc_norm_sub_dbcAlphaInvK_le` for `α̂⁻¹` on `C₀(Y, 𝒦^{H'}_{l,A})`. -/
theorem dbc_norm_sub_dbcAlphaInv_le (X : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k))
    (F : C₀(Y, (cliffCompacts (dcH' k H) A l).Carrier)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ y, ‖(alphaHatK k l A H Y X y : 𝓛[A](ExtH l ⊗ᴴ[A] (dcH' k H ⊗ᴴ[A] A))) -
      (cliffCompacts (dcH' k H) A l).incl (F y)‖ ≤ ε) :
    ‖(X : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (dcF k l A H Y) k)) -
      (dcKG k l A H Y).incl (dbcAlphaInv k l A H Y F)‖ ≤ ε :=
  dbc_norm_sub_dbcAlphaInvK_le X _ hε hX

end AlphaInv

/-! ### Evaluation of operators on `K ⊗ C₀(Y, A)` at a point -/

section Eval

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K]
  [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- The value `S_y = W_y (S ⊗ 1) W_y⁻¹ ∈ 𝓛_A(K ⊗ A)` at `y` of an adjointable operator `S` on
`K ⊗ C₀(Y, A)` (vault `evaluation_of_continuous_families`), a graded ⋆-homomorphism. -/
def dbcEv (y : Y) : 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) →⋆ᵍ 𝓛[A](K ⊗ᴴ[A] A) :=
  (C0.stdEvalUnitary A K y).conj.comp
    (InteriorTensor.tensorOneHom (leftMulHom.comp (C0.ev A y)))

variable {K}

lemma dbcEv_apply_apply (y : Y) (S : 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)))
    (u : (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (C0.ev A y)] A) :
    dbcEv K y S (C0.stdEvalUnitary A K y u) =
      C0.stdEvalUnitary A K y (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev A y)) S u) :=
  EvenUnitary.conj_apply_apply _ _ _

set_option maxHeartbeats 400000 in
-- the `C₀(Y, K ⊗ A)`-module structures are slow to unify
/-- `S_y = T(y)` if `Y_K S Y_K⁻¹ = M_T`. -/
theorem dbcEv_of_conj (y : Y) {S : 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A))}
    {T : Y →ᵇ 𝓛[A](K ⊗ᴴ[A] A)} (h : (C0.stdUnitary K).conj S = C0.mulOp T) :
    dbcEv K y S = T y :=
  (EvenUnitary.conj_eq_iff _).2 fun u => by
    change C0.stdEvalUnitary A K y
      (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev A y)) S u) = _
    rw [C0.stdEvalUnitary_apply, C0.stdEvalUnitary_apply,
      InteriorTensor.unitaryTensor_tensorOne _ _ S (C0.mulOp T)
        ((EvenUnitary.conj_eq_iff _).1 h), C0.evalUnitary_tensorOne_mulOp]

/-- `(X ⊗ 1)_y = X ⊗ 1`. -/
theorem dbcEv_tensorOne (y : Y) (X : 𝓛[ℂ](K)) :
    dbcEv K y (tensorOne C₀(Y, A) K C₀(Y, A) X) = tensorOne A K A X :=
  dbcEv_of_conj y (stdUnitary_conj_tensorOne X)

/-- On compact operators, `S_y = Π_K(S)(y)`. -/
theorem dbcEv_compacts (y : Y) (S : 𝒦[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
    dbcEv K y (S : 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =
      (piFam K S y : 𝓛[A](K ⊗ᴴ[A] A)) := by
  have h1 := C0.stdUnitary_conj_familyOfHom K
    (GradedHom.id 𝒦[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) S
  rw [C0.coe_famHom] at h1
  exact dbcEv_of_conj y h1

/-- `y ↦ x ⊗ y` is continuous. -/
lemma dbc_continuous_tmul_snd {B B' : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] [NonUnitalCStarAlgebra B'] [PartialOrder B']
    [StarOrderedRing B'] [Grading B'] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule B E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B'ᵐᵒᵖ F] [CStarModule B'ᵐᵒᵖ F]
    [CompleteSpace F] [GradedHilbertModule B' F] (ι : B →⋆ᵍ 𝓛[B'](F)) (x : E) :
    Continuous fun y : F => InteriorTensor.tmul ι x y :=
  AddMonoidHomClass.continuous_of_bound (InteriorTensor.tmulₗ ι x) ‖x‖ fun y =>
    InteriorTensor.norm_tmul_le_mul ι x y

variable (K) in
/-- The even unitary `Φ_y : (L²(ℝᵏ) ⊗ (K ⊗ C₀(Y, A))) ⊗_{ev_y} A ≅ L²(ℝᵏ) ⊗ (K ⊗ A)`,
`(ξ ⊗ z) ⊗ a ↦ ξ ⊗ W_y(z ⊗ a)` (`dbcPhiU_tmul`). -/
def dbcPhiU (y : Y) (k : ℕ) :
    EvenUnitary A ((L2F C₀(Y, A) (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) k) ⊗_[leftMulHom.comp (C0.ev A y)] A)
      (L2F A (K ⊗ᴴ[A] A) k) :=
  (InteriorTensor.unitaryTensor (leftMulHom.comp (C0.ev A y))
    (HilbTensor.assoc C₀(Y, A) (L2H k) K C₀(Y, A)).symm).trans
    ((C0.stdEvalUnitary A (L2H k ⊗ᴴ[ℂ] K) y).trans (HilbTensor.assoc A (L2H k) K A))

set_option maxHeartbeats 400000 in
-- the `C₀(Y, A)`-module structures are slow to unify
theorem dbcPhiU_tmul (y : Y) (k : ℕ) (ξ : L2H k) (z : K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) (a : A) :
    dbcPhiU K y k (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y))
      (HilbTensor.tmul C₀(Y, A) ξ z) a) =
      HilbTensor.tmul A ξ (C0.stdEvalUnitary A K y
        (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y)) z a)) := by
  refine InteriorTensor.eq_of_tmul (scalarHom C₀(Y, A) C₀(Y, A))
    (f := fun z => dbcPhiU K y k (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y))
      (HilbTensor.tmul C₀(Y, A) ξ z) a))
    (g := fun z => HilbTensor.tmul A ξ (C0.stdEvalUnitary A K y
        (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y)) z a)))
    ((EvenUnitary.continuous_coe _).comp ((InteriorTensor.continuous_tmul_fst _ a).comp
      (dbc_continuous_tmul_snd _ ξ)))
    ((dbc_continuous_tmul_snd _ ξ).comp ((EvenUnitary.continuous_coe _).comp
      (InteriorTensor.continuous_tmul_fst _ a)))
    (fun u v => by
      simp only [InteriorTensor.tmul_add_right, InteriorTensor.tmul_add_left,
        EvenUnitary.map_add])
    (fun u v => by
      simp only [InteriorTensor.tmul_add_right, InteriorTensor.tmul_add_left,
        EvenUnitary.map_add])
    (fun e f => ?_) z
  change dbcPhiU K y k (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y))
      (HilbTensor.tmul C₀(Y, A) ξ (HilbTensor.tmul C₀(Y, A) e f)) a) =
    HilbTensor.tmul A ξ (C0.stdEvalUnitary A K y
        (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y)) (HilbTensor.tmul C₀(Y, A) e f) a))
  rw [dbcPhiU, EvenUnitary.trans_apply, EvenUnitary.trans_apply,
    InteriorTensor.unitaryTensor_tmul, HilbTensor.assoc_symm_tmul_tmul, C0.stdEvalUnitary_tmul,
    C0.stdEvalUnitary_tmul, HilbTensor.assoc_tmul_tmul]

variable (K) in
/-- The value `S_y = Φ_y (S ⊗ 1) Φ_y⁻¹` at `y` of an adjointable operator on
`L²(ℝᵏ) ⊗ (K ⊗ C₀(Y, A))`, in the frame `L²(ℝᵏ) ⊗ (K ⊗ A)`. -/
def dbcEvL (y : Y) (k : ℕ) :
    𝓛[C₀(Y, A)](L2F C₀(Y, A) (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) k) →⋆ᵍ 𝓛[A](L2F A (K ⊗ᴴ[A] A) k) :=
  (dbcPhiU K y k).conj.comp (InteriorTensor.tensorOneHom (leftMulHom.comp (C0.ev A y)))

lemma dbcEvL_eq_iff (y : Y) (k : ℕ) (S : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) k))
    (T : 𝓛[A](L2F A (K ⊗ᴴ[A] A) k))
    (h : ∀ (ξ : L2H k) (z : K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) (a : A),
      dbcPhiU K y k (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y)) (S (tmul _ ξ z)) a) =
        T (dbcPhiU K y k (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y))
          (HilbTensor.tmul C₀(Y, A) ξ z) a))) :
    dbcEvL K y k S = T :=
  (EvenUnitary.conj_eq_iff _).2 fun u =>
    InteriorTensor.eq_of_tmul_tmul_left _ _
      (f := fun u => dbcPhiU K y k
        (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev A y)) S u))
      (g := fun u => T (dbcPhiU K y k u))
      ((EvenUnitary.continuous_coe _).comp (InteriorTensor.continuous_tensorOne _ S))
      (T.continuous.comp (EvenUnitary.continuous_coe _))
      (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
      (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
      (fun ξ z a => by
        change dbcPhiU K y k (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev A y)) S
          (InteriorTensor.tmul (leftMulHom.comp (C0.ev A y)) (HilbTensor.tmul C₀(Y, A) ξ z) a)) = _
        rw [InteriorTensor.tensorOne_tmul]
        exact h ξ z a) u

/-- `(X ⊗ 1)_y = X ⊗ 1` for `X` on `L²(ℝᵏ)`. -/
theorem dbcEvL_ampl (y : Y) (k : ℕ) (X : L2 k →L[ℂ] L2 k) :
    dbcEvL K y k (ampl (C := C₀(Y, A)) (F := K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) X) =
      ampl (C := A) (F := K ⊗ᴴ[A] A) X :=
  dbcEvL_eq_iff y k _ _ fun ξ z a => by
    rw [ampl_tmul, dbcPhiU_tmul, dbcPhiU_tmul, ampl_tmul]

/-- `(1 ⊗ T)_y = 1 ⊗ T_y`. -/
theorem dbcEvL_idT (y : Y) (k : ℕ) (T : 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
    dbcEvL K y k (idT (k := k) T) = idT (k := k) (dbcEv K y T) :=
  dbcEvL_eq_iff y k _ _ fun ξ z a => by
    rw [idT_tmul, dbcPhiU_tmul, dbcPhiU_tmul, idT_tmul, dbcEv_apply_apply,
      InteriorTensor.tensorOne_tmul]

lemma dbcEv_one (y : Y) : dbcEv K y (1 : 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) = 1 := by
  change (C0.stdEvalUnitary A K y).conj
    (InteriorTensor.tensorOneHom (leftMulHom.comp (C0.ev A y)) 1) = 1
  rw [tensorOneHom_one]
  exact EvenUnitary.conj_one' _

set_option maxHeartbeats 1600000 in
-- the `C₀(Y, A)`-module structures are slow to unify (fails at 400000)
/-- On compact operators, `S_y` is the `y`-value of the family `Π(𝖺' S 𝖺'⁻¹)`. -/
theorem dbcEvL_compacts (y : Y) (k : ℕ)
    (X : 𝒦[C₀(Y, A)](L2F C₀(Y, A) (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) k)) :
    dbcEvL K y k (X : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) k)) =
      (HilbTensor.assoc A (L2H k) K A).conj (piFam (L2H k ⊗ᴴ[ℂ] K)
        ((HilbTensor.assoc C₀(Y, A) (L2H k) K C₀(Y, A)).symm.toIsometry.embCompacts X) y :
          𝓛[A]((L2H k ⊗ᴴ[ℂ] K) ⊗ᴴ[A] A)) := by
  have h1 : (InteriorTensor.unitaryTensor (leftMulHom.comp (C0.ev A y))
      (HilbTensor.assoc C₀(Y, A) (L2H k) K C₀(Y, A)).symm).conj
      (InteriorTensor.tensorOneHom (leftMulHom.comp (C0.ev A y))
        (X : 𝓛[C₀(Y, A)](L2F C₀(Y, A) (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) k))) =
      InteriorTensor.tensorOneHom (leftMulHom.comp (C0.ev A y))
        (((HilbTensor.assoc C₀(Y, A) (L2H k) K C₀(Y, A)).symm.toIsometry.embCompacts X : 𝒦[C₀(Y,
            A)]((L2H k ⊗ᴴ[ℂ] K) ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
          𝓛[C₀(Y, A)]((L2H k ⊗ᴴ[ℂ] K) ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) := by
    rw [EvenUnitary.embCompacts_toIsometry]
    exact (EvenUnitary.conj_eq_iff _).2 fun u =>
      InteriorTensor.unitaryTensor_tensorOne _ _ _ _ (fun e => (EvenUnitary.conj_apply_apply _ _
          _).symm) u
  exact (EvenUnitary.conj_trans _ _ _).trans ((EvenUnitary.conj_trans _ _ _).trans
    (congrArg (HilbTensor.assoc A (L2H k) K A).conj
      ((congrArg (C0.stdEvalUnitary A (L2H k ⊗ᴴ[ℂ] K) y).conj h1).trans (dbcEv_compacts y _))))

set_option maxHeartbeats 400000 in
-- the `C₀(Y, A)`-module structures are slow to unify
theorem dbcEvL_mulHom (y : Y) (k : ℕ) (h : C₀(Rk k, 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)))) :
    dbcEvL K y k (mulHom h) = mulHom (C0.map (dbcEv K y) h) := by
  refine induction_elem (P := fun h : C₀(Rk k, 𝓛[C₀(Y, A)](K ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =>
      dbcEvL K y k (mulHom h) = mulHom (C0.map (dbcEv K y) h))
    (isClosed_eq ((gradedHom_continuous _).comp (gradedHom_continuous _))
      ((gradedHom_continuous _).comp (gradedHom_continuous _)))
    (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha]) (fun φ T _ => ?_) h
  have e : C0.map (dbcEv K y) (elem φ T) = elem φ (dbcEv K y T) :=
    ZeroAtInftyContinuousMap.ext fun x => map_smul (dbcEv K y) (φ x) T
  change dbcEvL K y k (mulHom (elem φ T)) = mulHom (C0.map (dbcEv K y) (elem φ T))
  rw [e, mulHom_elem, mulHom_elem, map_mul, dbcEvL_ampl, dbcEvL_idT]

/-- Generic transport of the Dirac calculus: a graded ⋆-homomorphism fixing `X ⊗ 1` and carrying
`1 ⊗ δ_j` to `1 ⊗ δ'_j` carries `f(D_t)` to `f(D'_t)`. -/
theorem dbc_map_diracCalc {k : ℕ} {C C' : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] [NonUnitalCStarAlgebra C'] [PartialOrder C']
    [StarOrderedRing C'] [Grading C'] {F F' : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul C'ᵐᵒᵖ F'] [CStarModule C'ᵐᵒᵖ F']
    [CompleteSpace F'] [GradedHilbertModule C' F'] {B : Type*} [NonUnitalCStarAlgebra B]
    [Grading B] (δ : CliffordSystem k C F) (δ' : CliffordSystem k C' F')
    (ρ : 𝓛[C](L2F C F k) →⋆ᵍ B) (σ : 𝓛[C'](L2F C' F' k) →⋆ᵍ B)
    (hampl : ∀ X, ρ (ampl X) = σ (ampl X)) (hδ : ∀ j, ρ (idT (δ.δ j)) = σ (idT (δ'.δ j)))
    {t : ℝ} (ht : 0 < t) (f : 𝒮) : ρ (δ.diracCalc t f) = σ (δ'.diracCalc t f) := by
  rw [δ.diracCalc_eq ht, δ'.diracCalc_eq ht, map_add, map_add, map_sum, map_sum, hampl]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, hampl, hδ]

/-- `f(D_t)_y = f(D^{δ_y}_t)` for the Clifford system `δ_y = (δ_j)_y`. -/
theorem dbcEvL_diracCalc (y : Y) {k : ℕ} (δ : CliffordSystem k C₀(Y, A) (K ⊗ᴴ[C₀(Y, A)] C₀(Y, A)))
    {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    dbcEvL K y k (δ.diracCalc t f) = (δ.map (dbcEv K y) (dbcEv_one y)).diracCalc t f :=
  dbc_map_diracCalc δ _ (dbcEvL K y k) (GradedHom.id _) (fun X => dbcEvL_ampl y k X)
    (fun _ => dbcEvL_idT y k _) ht f

end Eval

/-! ### The lift `χ_t = α̂⁻¹(β^n Φ_t)` -/

section Lift

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {n : ℕ} {H : GHilb ℂ}

variable (n A H) in
/-- The associativity unitary `𝗐 : L²(ℝⁿ) ⊗ (Λ_n ⊗ (H ⊗ A)) ≅ H' ⊗ A`,
`H' = L²(ℝⁿ) ⊗ (Λ_n ⊗ H)`. -/
def dbcW : EvenUnitary A (L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n) (dcH' n H ⊗ᴴ[A] A) :=
  (moduleUnitary A (L2H n) (HilbTensor.assoc A (ExtH n) H A).symm).trans
    (HilbTensor.assoc A (L2H n) (ExtH n ⊗ᴴ[ℂ] H) A).symm

/-- `Φ_t = 𝗐 χ⁰_t 𝗐⁻¹ : 𝒮 → 𝒦_A(H' ⊗ A)`. -/
def dbcPhi (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) (t : Ray) :
    𝒮 →⋆ᵍ 𝒦[A](dcH' n H ⊗ᴴ[A] A) :=
  (dbcW A n H).toIsometry.embCompacts.comp ((BoundedPath.eval t).comp χ0)

/-- `β^n Φ_t`, the Bott family of the `0`-family of `Φ_t`, an `n`-family on `H'`. -/
def dbcBeta (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) (t : Ray) :
    CliffFamily (dcH' n H) A n :=
  cliffBottFamily n (cliffFamilyOfHom0 (dcH' n H) A (dbcPhi χ0 t))

lemma continuous_dbcOfHom0 (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)))
    (f : 𝒮) : Continuous fun t : Ray => cliffFamilyOfHom0 (dcH' n H) A (dbcPhi χ0 t) f := by
  have hG : Continuous fun K : 𝒦[A](dcH' n H ⊗ᴴ[A] A) =>
      C0const (V 0) (cliffCompacts (dcH' n H) A 0).Carrier ((cliffCompacts (dcH' n H) A 0).of
        ((pointUnitary A (dcH' n H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts K :
          𝓛[A](ExtH 0 ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A)))
        (mem_cliffCompactsGen_dim_zero.mpr
          ((pointUnitary A (dcH' n H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts K).2)) :=
    (gradedHom_continuous (C0const (V 0) (cliffCompacts (dcH' n H) A 0).Carrier)).comp
      (GradedSubalgebra.continuous_iff.2 (show Continuous fun K : 𝒦[A](dcH' n H ⊗ᴴ[A] A) =>
        (((pointUnitary A (dcH' n H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts K :
          𝒦[A](ExtH 0 ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) : 𝓛[A](ExtH 0 ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) from
        continuous_subtype_val.comp
          (gradedHom_continuous (pointUnitary A (dcH' n H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts)))
  exact hG.comp (show Continuous fun t : Ray => (dbcW A n H).toIsometry.embCompacts (χ0 f t) from
    (gradedHom_continuous (dbcW A n H).toIsometry.embCompacts).comp (χ0 f).continuous)

lemma continuous_dbcBeta (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)))
    (f : 𝒮) : Continuous fun t : Ray =>
      dbcAlphaInv n n A H (V n) (dbcBeta χ0 t f) :=
  (gradedHom_continuous _).comp
    (continuous_cliffBottFamily (k := n) _ (continuous_dbcOfHom0 χ0) f)

/-- The lift `χ_t = α̂⁻¹(β^n Φ_t)` with values in `K^G` (for `k = l = n`, `Y = ℝⁿ`). -/
def dbcLift (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) :
    𝒮 →⋆ᵍ (Ray →ᵇ (dcKG n n A H (V n)).Carrier) :=
  BoundedPath.ofHomFamily (fun t => (dbcAlphaInv n n A H (V n)).comp (dbcBeta χ0 t))
    (continuous_dbcBeta χ0)

theorem alphaHat_dbcLift (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)))
    (t : Ray) : alphaHat ((BoundedPath.eval t).comp (dbcLift χ0)) = dbcBeta χ0 t :=
  GradedHom.ext fun _ => alphaHatHom_dbcAlphaInv _

end Lift

/-! ### The transport unitaries -/

section Unitaries

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {n : ℕ} {H : GHilb ℂ}

/-- A bounded operator `L` on `Λ_m` with `L ε(v) = ε(gv) L` for all `v` and `L e_∅ = e_∅` is
`Λ(g)` (the wedges `v₁ ∧ ⋯ ∧ v_p = ε(v₁) ⋯ ε(v_p) e_∅` span `Λ_m`). -/
theorem dbc_eq_extMapOp {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m)
    (L : Analysis.Exterior.Λ m →L[ℂ] Analysis.Exterior.Λ m)
    (hL : ∀ v x, L (Analysis.Exterior.eps m v x) = Analysis.Exterior.eps m (g v) (L x))
    (h0 : L (Analysis.Exterior.basisVec ∅) = Analysis.Exterior.basisVec ∅) :
    L = Analysis.Exterior.extMapOp g := by
  have aux : ∀ (p : ℕ) (w : Fin p → V m),
      L (Analysis.Exterior.wedge w) = Analysis.Exterior.wedge (g ∘ w) := by
    intro p
    induction p with
    | zero => intro w; exact h0
    | succ p ih =>
      intro w
      rw [Analysis.Exterior.wedge_succ, hL, ih, Analysis.Exterior.wedge_succ]
      rfl
  refine Analysis.Exterior.ext_basisVec fun I => ?_
  rw [Analysis.Exterior.basisVec_eq_wedge, aux, Analysis.Exterior.extMapOp_apply,
    Analysis.Exterior.extMap_wedge]

/-- The two packagings `extSumUnitary`, `cliffBottSumUnitary` of `𝗃` agree. -/
lemma dbc_extSum_eq {k l : ℕ} (z : ExtH k ⊗ᴴ[ℂ] ExtH l) :
    extSumUnitary k l z = cliffBottSumUnitary k l z := by
  refine InteriorTensor.eq_of_tmul (scalarHom ℂ (ExtH l)) (f := fun z => extSumUnitary k l z)
    (g := fun z => cliffBottSumUnitary k l z) (EvenUnitary.continuous_coe _)
    (EvenUnitary.continuous_coe _) (fun u v => EvenUnitary.map_add _ u v)
    (fun u v => EvenUnitary.map_add _ u v) (fun a b => ?_) z
  change extSumUnitary k l (HilbTensor.tmul ℂ a b) = cliffBottSumUnitary k l (HilbTensor.tmul ℂ a b)
  rw [extSumUnitary_tmul, cliffBottSumUnitary_tmul']
  rfl

variable (n) in
/-- `𝗃 σ 𝗃⁻¹` on `Λ_{2n}`, `σ` the Koszul-signed flip of `Λ_n ⊗ Λ_n`. -/
def dbcFlipU : EvenUnitary ℂ (ExtH (n + n)) (ExtH (n + n)) :=
  (cliffBottSumUnitary n n).symm.trans ((hilbFlip (ExtH n) (ExtH n)).trans (cliffBottSumUnitary n
      n))

/-- `𝗃 σ 𝗃⁻¹ (X(x, y)) (𝗃 σ 𝗃⁻¹)⁻¹ = X(y, x)` for `X = c₊`, `c₋` (given the corresponding
`𝗃`-relations). -/
lemma dbcFlipU_conj {X : ∀ m, V m → 𝓛[ℂ](ExtH m)}
    (hX : ∀ x y : V n, (cliffBottSumUnitary n n).conj (tensorOne ℂ (ExtH n) (ExtH n) (X n x) +
      oneTensor ℂ (ExtH n) (ExtH n) (X n y)) = X (n + n) (appendVec x y)) (x y : V n) :
    (dbcFlipU n).conj (X (n + n) (appendVec x y)) = X (n + n) (appendVec y x) := by
  refine (EvenUnitary.conj_trans _ _ _).trans ((EvenUnitary.conj_trans _ _ _).trans ?_)
  rw [EvenUnitary.symm_conj_eq_of_conj_eq _ (hX x y), map_add, hilbFlip_conj_tensorOne,
    hilbFlip_conj_oneTensor]
  exact (congrArg (cliffBottSumUnitary n n).conj (add_comm _ _)).trans (hX y x)

/-- Vault `exterior_algebra_of_a_sum` for the block exchange: `𝗃⁻¹ Λ(h) 𝗃` is the (Koszul-signed)
flip of `Λ_n ⊗ Λ_n`. -/
theorem dbc_extFlip {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (w : ExtH n ⊗ᴴ[ℂ] ExtH n) :
    (extSumUnitary n n).symm (extUnitary h (cliffBottSumUnitary n n w)) =
      hilbFlip (ExtH n) (ExtH n) w := by
  have hP := dbcFlipU_conj (n := n) (X := fun m v => ScalarHilb.toAdjointable _
    (Analysis.Exterior.cPlus m v)) cliffBottSumUnitary_conj_cPlus
  have hM := dbcFlipU_conj (n := n) (X := fun m v => cliffOp m v) cliffBottSumUnitary_conj_cliffOp
  set L : Analysis.Exterior.Λ (n + n) →L[ℂ] Analysis.Exterior.Λ (n + n) :=
    ⟨(dbcFlipU n).toLinearMap, (dbcFlipU n).continuous_coe⟩ with hLdef
  have e2 : ∀ u : V (n + n), Analysis.Exterior.cPlus (n + n) u +
      Analysis.Exterior.cMinus (n + n) u = (2 : ℂ) • Analysis.Exterior.eps (n + n) u := fun u => by
    simp only [Analysis.Exterior.cPlus, Analysis.Exterior.cMinus, LinearMap.add_apply,
      LinearMap.sub_apply]
    rw [two_smul]
    abel
  have e : ∀ u : V (n + n), Analysis.Exterior.eps (n + n) u =
      (2 : ℂ)⁻¹ • (Analysis.Exterior.cPlus (n + n) u + Analysis.Exterior.cMinus (n + n) u) :=
    fun u => by rw [e2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hE : ∀ (v : V (n + n)) (z : Analysis.Exterior.Λ (n + n)),
      L (Analysis.Exterior.eps (n + n) v z) = Analysis.Exterior.eps (n + n) (h v) (L z) :=
    fun v z => by
    have hv : v = appendVec (cliffBottSplitL v) (cliffBottSplitR v) :=
      (appendVec_cliffBottSplit v).symm
    have hP' := (EvenUnitary.conj_eq_iff _).1 (hP (cliffBottSplitL v) (cliffBottSplitR v)) z
    have hM' := (EvenUnitary.conj_eq_iff _).1 (hM (cliffBottSplitL v) (cliffBottSplitR v)) z
    rw [← hv, ← hh, ← hv] at hP' hM'
    rw [e, e, _root_.smul_apply, _root_.smul_apply,
      _root_.add_apply, _root_.add_apply, map_smul, map_add]
    exact congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· + ·) hP' hM')
  have hvac : cliffBottSumUnitary n n (HilbTensor.tmul ℂ
      (cliffBottExtEquiv n (Analysis.Exterior.basisVec ∅))
      (cliffBottExtEquiv n (Analysis.Exterior.basisVec ∅))) =
      cliffBottExtEquiv (n + n) (Analysis.Exterior.basisVec ∅) := by
    rw [cliffBottSumUnitary_tmul, Analysis.Exterior.tmul_basisVec,
      Analysis.Exterior.sumMap_single]
    congr 2
  have hev : gradingOp (A := ℂ) (cliffBottExtEquiv n (Analysis.Exterior.basisVec ∅)) =
      cliffBottExtEquiv n (Analysis.Exterior.basisVec ∅) := by
    rw [cliffBottGradingOp_eq, LinearIsometryEquiv.symm_apply_apply,
      Analysis.Exterior.grading_basisVec, Finset.card_empty, pow_zero, one_smul]
  have h0 : L (Analysis.Exterior.basisVec ∅) = Analysis.Exterior.basisVec ∅ := by
    change cliffBottSumUnitary n n (hilbFlip (ExtH n) (ExtH n)
      ((cliffBottSumUnitary n n).symm (cliffBottExtEquiv (n + n) (Analysis.Exterior.basisVec ∅)))) =
      cliffBottExtEquiv (n + n) (Analysis.Exterior.basisVec ∅)
    rw [← hvac, EvenUnitary.symm_apply_apply, hilbFlip_tmul_of_even hev]
  have hL := dbc_eq_extMapOp h L hE h0
  have e1 : extUnitary h (cliffBottSumUnitary n n w) =
      cliffBottSumUnitary n n (hilbFlip (ExtH n) (ExtH n) w) := by
    refine (DFunLike.congr_fun hL (cliffBottSumUnitary n n w)).symm.trans ?_
    change cliffBottSumUnitary n n (hilbFlip (ExtH n) (ExtH n)
      ((cliffBottSumUnitary n n).symm (cliffBottSumUnitary n n w))) = _
    rw [EvenUnitary.symm_apply_apply]
  rw [e1, ← dbc_extSum_eq, EvenUnitary.symm_apply_apply]

/-- The Hilbert-space part of the transport: `dcShuffle` undoes `𝗃⁻¹ Λ(h) 𝗃`. -/
theorem dbc_dcShuffle_tmul {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (ξ : L2H n) (μ ν : ExtH n) (η : H) :
    dcShuffle n n H (HilbTensor.tmul ℂ ξ (HilbTensor.tmul ℂ
      (extUnitary h (cliffBottSumUnitary n n (HilbTensor.tmul ℂ μ ν))) η)) =
      HilbTensor.tmul ℂ μ (HilbTensor.tmul ℂ ξ (HilbTensor.tmul ℂ ν η)) := by
  have e1 : HilbTensor.assoc ℂ (ExtH n) (ExtH n) H (HilbTensor.tmul ℂ
      (hilbFlip (ExtH n) (ExtH n) (HilbTensor.tmul ℂ μ ν)) η) =
      flipUnitary ℂ (ExtH n) (ExtH n) H (HilbTensor.tmul ℂ μ (HilbTensor.tmul ℂ ν η)) := by
    rw [flipUnitary_apply, HilbTensor.assoc_symm_tmul_tmul, InteriorTensor.unitaryTensor_tmul]
  rw [dcShuffle, EvenUnitary.trans_apply, EvenUnitary.trans_apply, EvenUnitary.trans_apply,
    moduleUnitary_tmul, InteriorTensor.unitaryTensor_tmul, dbc_extFlip hh, moduleUnitary_tmul, e1,
    moduleUnitary_tmul]
  exact (congrArg (fun w => flipUnitary ℂ (L2H n) (ExtH n) (ExtH n ⊗ᴴ[ℂ] H)
    (HilbTensor.tmul ℂ ξ w)) (HilbTensor.flip_flip ℂ _)).trans (flip_tmul_of_even ℂ rfl _ _)

variable (A n H) in
/-- `Ω = 𝖺⁻¹ (Λ(h) ⊗ 1) 𝗃_H : Λ_n ⊗ (Λ_n ⊗ (H ⊗ A)) ≅ (Λ_{2n} ⊗ H) ⊗ A`. -/
def dbcOmega (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)) :
    EvenUnitary A (ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (dcE n n H ⊗ᴴ[A] A) :=
  (cliffBottSumTensor A (H ⊗ᴴ[A] A) n n).trans
    ((extTensor A (H ⊗ᴴ[A] A) h).trans (HilbTensor.assoc A (ExtH (n + n)) H A).symm)

lemma dbcOmega_tmul (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)) (μ ν : ExtH n) (η : H) (a : A) :
    dbcOmega A n H h (HilbTensor.tmul A μ (HilbTensor.tmul A ν (HilbTensor.tmul A η a))) =
      HilbTensor.tmul A (HilbTensor.tmul ℂ
        (extUnitary h (cliffBottSumUnitary n n (HilbTensor.tmul ℂ μ ν))) η) a := by
  rw [dbcOmega, EvenUnitary.trans_apply, EvenUnitary.trans_apply, cliffBottSumTensor_tmul_tmul,
    extTensor_tmul, HilbTensor.assoc_symm_tmul_tmul]

lemma dbcW_tmul (ξ : L2H n) (ν : ExtH n) (η : H) (a : A) :
    dbcW A n H (HilbTensor.tmul A ξ (HilbTensor.tmul A ν (HilbTensor.tmul A η a))) =
      HilbTensor.tmul A (HilbTensor.tmul ℂ ξ (HilbTensor.tmul ℂ ν η)) a := by
  rw [dbcW, EvenUnitary.trans_apply, moduleUnitary_tmul, HilbTensor.assoc_symm_tmul_tmul,
    HilbTensor.assoc_symm_tmul_tmul]

theorem dbc_transport_tmul {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (ξ : L2H n) (μ ν : ExtH n) (η : H)
    (a : A) :
    dcV n n A H ((HilbTensor.assoc A (L2H n) (dcE n n H) A).symm
      (ampU n (dbcOmega A n H h) (HilbTensor.tmul A ξ (HilbTensor.tmul A μ
        (HilbTensor.tmul A ν (HilbTensor.tmul A η a)))))) =
    moduleUnitary A (ExtH n) (dbcW A n H)
      (flipUnitary A (L2H n) (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))
        (HilbTensor.tmul A ξ (HilbTensor.tmul A μ (HilbTensor.tmul A ν
          (HilbTensor.tmul A η a))))) := by
  have e1 := moduleUnitary_tmul A (dbcOmega A n H h) ξ
    (HilbTensor.tmul A μ (HilbTensor.tmul A ν (HilbTensor.tmul A η a)))
  refine (congrArg (fun z => dcV n n A H ((HilbTensor.assoc A (L2H n) (dcE n n H) A).symm z))
    e1).trans ?_
  refine (congrArg (fun z => dcV n n A H ((HilbTensor.assoc A (L2H n) (dcE n n H) A).symm
    (HilbTensor.tmul A ξ z))) (dbcOmega_tmul h μ ν η a)).trans ?_
  refine (congrArg (dcV n n A H) (HilbTensor.assoc_symm_tmul_tmul (B := A) ξ _ a)).trans ?_
  refine (EvenUnitary.trans_apply _ _ _).trans ?_
  refine (congrArg (HilbTensor.assoc A (ExtH n) (dcH' n H) A)
    (InteriorTensor.unitaryTensor_tmul _ _ _ _)).trans ?_
  refine (congrArg (fun w => HilbTensor.assoc A (ExtH n) (dcH' n H) A (HilbTensor.tmul A w a))
    (dbc_dcShuffle_tmul hh ξ μ ν η)).trans ?_
  refine (HilbTensor.assoc_tmul_tmul (B := A) μ _ a).trans ?_
  refine Eq.symm ((congrArg (moduleUnitary A (ExtH n) (dbcW A n H))
    (flip_tmul_of_even A rfl μ _)).trans ?_)
  exact (moduleUnitary_tmul A _ μ _).trans (congrArg (HilbTensor.tmul A μ) (dbcW_tmul ξ ν η a))

variable (A n H) in
/-- The composite `𝗏 𝖺⁻¹ (1 ⊗ Ω) : L²(ℝⁿ) ⊗ (Λ_n ⊗ (Λ_n ⊗ (H ⊗ A))) ≅ Λ_n ⊗ (H' ⊗ A)`. -/
def dbcU (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)) :
    EvenUnitary A (L2F A (ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) n)
      (ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A)) :=
  (ampU n (dbcOmega A n H h)).trans
    ((HilbTensor.assoc A (L2H n) (dcE n n H) A).symm.trans (dcV n n A H))

variable (A n H) in
/-- The composite `(1 ⊗ 𝗐) 𝗌`. -/
def dbcU' : EvenUnitary A (L2F A (ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) n)
      (ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A)) :=
  (flipUnitary A (L2H n) (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))).trans
    (moduleUnitary A (ExtH n) (dbcW A n H))

set_option maxHeartbeats 400000 in
-- elaboration through the nested tensor products is slow
/-- **The transport unitary identity** (vault `dirac_bott_commutation_proof`, "The transport
unitary"): `𝗏 𝖺⁻¹ (1 ⊗ Ω) = (1 ⊗ 𝗐) 𝗌`. -/
theorem dbc_transport {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) : dbcU A n H h = dbcU' A n H :=
  DFunLike.ext _ _ fun v => by
    refine InteriorTensor.eq_of_tmul_tmul_right _ _ (f := dbcU A n H h) (g := dbcU' A n H)
      (EvenUnitary.continuous_coe _) (EvenUnitary.continuous_coe _)
      (EvenUnitary.map_add _) (EvenUnitary.map_add _) (fun ξ μ g => ?_) v
    refine InteriorTensor.eq_of_tmul_tmul_right _ _
      (f := fun g => dbcU A n H h (HilbTensor.tmul A ξ (HilbTensor.tmul A μ g)))
      (g := fun g => dbcU' A n H (HilbTensor.tmul A ξ (HilbTensor.tmul A μ g)))
      ((EvenUnitary.continuous_coe _).comp
        ((dbc_continuous_tmul_snd _ ξ).comp (dbc_continuous_tmul_snd _ μ)))
      ((EvenUnitary.continuous_coe _).comp
        ((dbc_continuous_tmul_snd _ ξ).comp (dbc_continuous_tmul_snd _ μ)))
      (fun u v => by simp only [InteriorTensor.tmul_add_right, EvenUnitary.map_add])
      (fun u v => by simp only [InteriorTensor.tmul_add_right, EvenUnitary.map_add])
      (fun ν η a => ?_) g
    exact dbc_transport_tmul hh ξ μ ν η a

/-- `(1 ⊗ 𝗐) 𝗌 (X ⊗ 1) 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹ = 1 ⊗̂ 𝗐 (X ⊗ 1) 𝗐⁻¹` for `X` on `L²(ℝⁿ)`. -/
theorem dbcU'_conj_ampl (X : L2 n →L[ℂ] L2 n) :
    (dbcU' A n H).conj (ampl X) =
      oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj (ampl X)) := by
  exact (EvenUnitary.conj_trans (flipUnitary A (L2H n) (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
      (moduleUnitary A (ExtH n) (dbcW A n H)) _).trans
    ((congrArg (moduleUnitary A (ExtH n) (dbcW A n H)).conj (flip_conj_tensorOne A _)).trans
      (cliffBottModuleUnitary_conj_oneTensor _ _))

/-- `(1 ⊗ 𝗐) 𝗌 (1 ⊗ (1 ⊗̂ T)) 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹ = 1 ⊗̂ 𝗐 (1 ⊗ T) 𝗐⁻¹`. -/
theorem dbcU'_conj_idT_oneTensor (T : 𝓛[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) :
    (dbcU' A n H).conj (idT (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) T)) =
      oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj (idT (k := n) T)) := by
  exact (EvenUnitary.conj_trans (flipUnitary A (L2H n) (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
      (moduleUnitary A (ExtH n) (dbcW A n H)) _).trans
    ((congrArg (moduleUnitary A (ExtH n) (dbcW A n H)).conj
      (flip_conj_oneTensor_oneTensor A T)).trans (cliffBottModuleUnitary_conj_oneTensor _ _))

/-- `(1 ⊗ 𝗐) 𝗌 (1 ⊗ (B ⊗ 1)) 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹ = B ⊗ 1` for `B` on `Λ_n`. -/
theorem dbcU'_conj_idT_tensorOne (B : 𝓛[ℂ](ExtH n)) :
    (dbcU' A n H).conj (idT (k := n) (tensorOne A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) B)) =
      tensorOne A (ExtH n) (dcH' n H ⊗ᴴ[A] A) B := by
  exact (EvenUnitary.conj_trans (flipUnitary A (L2H n) (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
      (moduleUnitary A (ExtH n) (dbcW A n H)) _).trans
    ((congrArg (moduleUnitary A (ExtH n) (dbcW A n H)).conj
      (flip_conj_oneTensor_tensorOne A B)).trans (cliffBottModuleUnitary_conj_tensorOne _ _))

/-- `(1 ⊗ 𝗐) 𝗌 M_{1 ⊗̂ g} 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹ = 1 ⊗̂ 𝗐 M_g 𝗐⁻¹` (vault: `ι(M_{Θ^♮}) = M_{Θ̃}`). -/
theorem dbcU'_conj_mulHom (g : C₀(Rk n, 𝓛[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))) :
    (dbcU' A n H).conj (mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n)
      (C0.map (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) g)) =
      oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj
        (mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n) g)) := by
  refine induction_elem (P := fun g : C₀(Rk n, 𝓛[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) =>
      (dbcU' A n H).conj (mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
        (k := n) (C0.map (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) g)) =
      oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj
        (mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n) g))) ?_ ?_ ?_ ?_ ?_ g
  · exact isClosed_eq ((gradedHom_continuous _).comp ((gradedHom_continuous _).comp
      (gradedHom_continuous _)))
      ((gradedHom_continuous _).comp ((gradedHom_continuous _).comp (gradedHom_continuous _)))
  · simp only [map_zero]
  · intro a b ha hb; simp only [map_add, ha, hb]
  · intro c a ha; simp only [map_smul, ha]
  · intro φ T _
    have e : C0.map (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (elem φ T) =
        elem φ (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) T) :=
      ZeroAtInftyContinuousMap.ext fun x =>
        map_smul (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (φ x) T
    refine (congrArg (fun g => (dbcU' A n H).conj (mulHom (C := A)
      (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n) g)) e).trans ?_
    refine (congrArg (dbcU' A n H).conj (mulHom_elem φ _)).trans ?_
    refine (map_mul (dbcU' A n H).conj _ _).trans ?_
    refine (congrArg₂ (· * ·) (dbcU'_conj_ampl _) (dbcU'_conj_idT_oneTensor T)).trans ?_
    refine (map_mul (oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)) _ _).symm.trans ?_
    refine congrArg (oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A))
      ((map_mul (dbcW A n H).conj _ _).symm.trans ?_)
    exact congrArg (dbcW A n H).conj (mulHom_elem φ T).symm

/-- `Ω T Ω⁻¹ = 𝖺⁻¹ Λ(h) 𝗃_H T 𝗃_H⁻¹ Λ(h)⁻¹ 𝖺`. -/
lemma dbcOmega_conj (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n))
    (T : 𝓛[A](ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))) :
    (dbcOmega A n H h).conj T = (HilbTensor.assoc A (ExtH (n + n)) H A).symm.conj
      ((extTensor A (H ⊗ᴴ[A] A) h).conj ((cliffBottSumTensor A (H ⊗ᴴ[A] A) n n).conj T)) :=
  (EvenUnitary.conj_trans (cliffBottSumTensor A (H ⊗ᴴ[A] A) n n)
    ((extTensor A (H ⊗ᴴ[A] A) h).trans (HilbTensor.assoc A (ExtH (n + n)) H A).symm) T).trans
    (EvenUnitary.conj_trans _ _ _)

/-- `Ω (1 ⊗̂ (ĉ(v) ⊗ 1)) Ω⁻¹ = (ĉ(v, 0) ⊗ 1) ⊗ 1` (the Dirac variable is carried by the second
factor `Λ_n` of `Λ_n ⊗ Λ_n`). -/
theorem dbcOmega_conj_oneTensor_cliffTensor {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (v : V n) :
    (dbcOmega A n H h).conj (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))
        (cliffTensor A (H ⊗ᴴ[A] A) n v)) =
      tensorOne A (dcE n n H) A (tensorOne ℂ (ExtH (n + n)) H
        (cliffOp (n + n) (appendVec v 0))) := by
  have h1 : (cliffBottSumUnitary n n).conj (oneTensor ℂ (ExtH n) (ExtH n) (cliffOp n v)) =
      cliffOp (n + n) (appendVec 0 v) := by
    have := cliffBottSumUnitary_conj_cliffOp (k := n) (l := n) 0 v
    rwa [cliffOp_zero, map_zero, zero_add] at this
  have h2 : (cliffBottSumTensor A (H ⊗ᴴ[A] A) n n).conj (oneTensor A (ExtH n)
      (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffTensor A (H ⊗ᴴ[A] A) n v)) =
      cliffTensor A (H ⊗ᴴ[A] A) (n + n) (appendVec 0 v) :=
    (cliffBottSumTensor_conj_oneTensor_tensorOne _).trans
      (congrArg (tensorOne A (ExtH (n + n)) (H ⊗ᴴ[A] A)) h1)
  refine (dbcOmega_conj h _).trans ?_
  rw [h2, extTensor_conj_cliffTensor, hh]
  exact dcAssoc_symm_conj_cliffTensor _

/-- `(W⊗)⁻¹ = (W⁻¹)⊗` for `ampU`. -/
lemma dbc_ampU_symm {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F F' : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F'] [CStarModule Cᵐᵒᵖ F']
    [CompleteSpace F'] [GradedHilbertModule C F'] (W : EvenUnitary C F F') :
    (ampU k W).symm = ampU k W.symm :=
  DFunLike.ext _ _ fun v => (ampU k W).injective (by
    rw [EvenUnitary.apply_symm_apply]
    refine (InteriorTensor.eq_of_tmul _ (f := fun v => v) (g := fun v => ampU k W (ampU k W.symm v))
      continuous_id ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
      (fun _ _ => rfl) (fun _ _ => by simp only [EvenUnitary.map_add]) (fun ξ x => ?_) v)
    change _ = moduleUnitary C (L2H k) W (moduleUnitary C (L2H k) W.symm (tmul C ξ x))
    rw [moduleUnitary_tmul, moduleUnitary_tmul, EvenUnitary.apply_symm_apply])

/-- The coefficient form of `Ψ = ρ_h β^n Θ` at `(x, y)`:
`𝖺⁻¹ Ψ(f)(x, y) 𝖺 = Ω (b_y ⋆ (1 ⊗̂ Θ(·)(x)))(f) Ω⁻¹` (vault "The family `R_h β^n_{n,A} z`"). -/
theorem dbc_coeffVal_famDatum {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n) (f : 𝒮)
    (x y : V n) :
    (coeffVal n n A H (famDatum (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n Θ)) f
      (x, y)) : 𝓛[A](dcE n n H ⊗ᴴ[A] A)) =
      (dbcOmega A n H h).conj (cliffBottSumHom y (cliffBottFiber Θ x) f) := by
  have e1 : h.symm (appendVec x y) = appendVec y x := by
    rw [LinearIsometryEquiv.symm_apply_eq, hh]
  refine (coe_coeffVal _).trans ((congrArg (HilbTensor.assoc A (ExtH (n + n)) H A).symm.conj
    ((incl_cliffFamilyRho_apply h (cliffBottFamily n Θ) f (appendVec x y)).trans
      (congrArg (extTensor A (H ⊗ᴴ[A] A) h).conj ?_))).trans (dbcOmega_conj h _).symm)
  rw [e1]
  exact incl_cliffBottFamily_apply Θ f y x

end Unitaries

/-! ### The slice of the Dirac construction at `y` -/

section Slice

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {n : ℕ} {H : GHilb ℂ}

/-- `Ω⁻¹ (δ_j)_y Ω = 1 ⊗̂ δ⁰_j`: the Dirac system of `Ψ^♮` at `y`, transported by `Ω`, is the one of
`Θ^♮` with `Λ_n` inserted. -/
theorem dbc_Omega_symm_conj_δ {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (y : V n) (j : Fin n) :
    (dbcOmega A n H h).symm.conj (dbcEv (dcE n n H) y ((diracSystem n n A H (V n)).δ j)) =
      oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ((cliffSystemOf n A (H ⊗ᴴ[A] A)).δ j) := by
  refine EvenUnitary.symm_conj_eq_of_conj_eq _ ?_
  rw [cliffSystemOf_δ, map_smul, map_smul, dbcOmega_conj_oneTensor_cliffTensor hh]
  refine (congrArg (fun v => Complex.I • tensorOne A (dcE n n H) A
    (tensorOne ℂ (ExtH (n + n)) H (cliffOp (n + n) v))) (dcAppendVec_stdVec_zero (l := n) j)).trans
    (Eq.symm ((dbcEv_tensorOne (K := dcE n n H) y _).trans ?_))
  exact (congrArg (tensorOne A (dcE n n H) A)
    (map_smul (tensorOne ℂ (ExtH (n + n)) H) Complex.I _)).trans (map_smul _ _ _)

set_option maxHeartbeats 400000 in
-- the `C₀(ℝⁿ, A)`-module structures are slow to unify
/-- The Dirac part of the slice: `(1 ⊗ 𝗐) 𝗌 Ω⁻¹ f(D_t)_y Ω 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹ = 1 ⊗̂ 𝗐 f(D⁰_t) 𝗐⁻¹`
(vault: `ι(f(D_t)) = f(D_t)`). -/
theorem dbc_slice_diracCalc {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (y : V n) {t : ℝ} (ht : 0 < t)
    (a : 𝒮) :
    (dbcU' A n H).conj ((ampU n (dbcOmega A n H h).symm).conj
      (dbcEvL (dcE n n H) y n ((diracSystem n n A H (V n)).diracCalc t a))) =
      oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)
        ((dbcW A n H).conj ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t a)) := by
  refine (congrArg (fun T : 𝓛[A](L2F A (dcE n n H ⊗ᴴ[A] A) n) =>
    (dbcU' A n H).conj ((ampU n (dbcOmega A n H h).symm).conj T))
    (dbcEvL_diracCalc (K := dcE n n H) y (diracSystem n n A H (V n)) ht a)).trans ?_
  have e3 := ampU_conj_diracCalc (k := n) ((diracSystem n n A H (V n)).map
    (dbcEv (dcE n n H) y) (dbcEv_one y)) (dbcOmega A n H h).symm ht a
  refine (congrArg (dbcU' A n H).conj e3).trans ?_
  have hδ : ∀ j, (dbcU' A n H).conj (idT (k := n)
      ((((diracSystem n n A H (V n)).map (dbcEv (dcE n n H) y) (dbcEv_one y)).map
        (dbcOmega A n H h).symm.conj (EvenUnitary.conj_one' _)).δ j)) =
      oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)
        ((dbcW A n H).conj (idT (k := n) ((cliffSystemOf n A (H ⊗ᴴ[A] A)).δ j))) := fun j =>
    (congrArg (fun T : 𝓛[A](ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) =>
      (dbcU' A n H).conj (idT (k := n) T)) (dbc_Omega_symm_conj_δ hh y j)).trans
      (dbcU'_conj_idT_oneTensor _)
  exact dbc_map_diracCalc (((diracSystem n n A H (V n)).map (dbcEv (dcE n n H) y)
    (dbcEv_one y)).map (dbcOmega A n H h).symm.conj (EvenUnitary.conj_one' _))
    (cliffSystemOf n A (H ⊗ᴴ[A] A)) (dbcU' A n H).conj
    ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj)
    (fun X => dbcU'_conj_ampl X) hδ ht a

lemma dbc_dil_c0MulLeft {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F] (t : ℝ)
    (T : 𝓛[C](F)) (g : C₀(Rk k, 𝓛[C](F))) : dil t (c0MulLeft k T g) = c0MulLeft k T (dil t g) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [dil, dite_true]
    rfl
  · exact ZeroAtInftyContinuousMap.ext fun x => by
      rw [dil_apply ht, c0MulLeft_apply, c0MulLeft_apply, dil_apply ht]

/-- `(1 ⊗ 𝗐) 𝗌 M_{(B ⊗ 1)(1 ⊗̂ θ)_t} 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹ = (B ⊗ 1)(1 ⊗̂ 𝗐 M_{θ_t} 𝗐⁻¹)`. -/
theorem dbcU'_conj_mulHom_prod (t : ℝ) (B : 𝓛[ℂ](ExtH n))
    (θ : C₀(Rk n, 𝓛[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))) :
    (dbcU' A n H).conj (mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n)
      (dil t (c0MulLeft n (tensorOne A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) B)
        (C0.map (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) θ)))) =
      tensorOne A (ExtH n) (dcH' n H ⊗ᴴ[A] A) B *
        oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj
          (mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n) (dil t θ))) := by
  refine (congrArg (fun g => (dbcU' A n H).conj (mulHom (C := A)
    (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n) g))
    ((dbc_dil_c0MulLeft t _ _).trans (congrArg (c0MulLeft n _) (C0_map_dil _ t θ).symm))).trans ?_
  refine (congrArg (dbcU' A n H).conj (idT_mul_mulHom _ _).symm).trans ?_
  exact (map_mul (dbcU' A n H).conj _ _).trans
    (congrArg₂ (· * ·) (dbcU'_conj_idT_tensorOne B) (dbcU'_conj_mulHom _))

variable (H) in
/-- The slice at `y` of the coefficient form of `Ψ = ρ_h β^n Θ`, transported by `Ω`:
`x ↦ Ω⁻¹ (𝖺⁻¹ Ψ(f)(x, y) 𝖺) Ω = (b_y ⋆ (1 ⊗̂ Θ(·)(x)))(f)` (`dbcKfun_apply`). -/
def dbcKfun (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)) (Θ : CliffFamily H A n) (y : V n) :
    𝒮 →⋆ᵍ C₀(Rk n, 𝓛[A](ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))) :=
  (C0.map (dbcOmega A n H h).symm.conj).comp ((C0.map (dbcEv (A := A) (dcE n n H) y)).comp
    (coeffForm (famDatum (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n Θ)))))

set_option maxHeartbeats 400000 in
-- the `C₀(ℝⁿ, A)`-module structures are slow to unify
theorem dbcKfun_apply {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n) (y : V n)
    (f : 𝒮) (x : Rk n) :
    dbcKfun H h Θ y f x = cliffBottSumHom y (cliffBottFiber Θ x) f := by
  have e2 := congrArg (fun S : 𝒦[A](dcE n n H ⊗ᴴ[A] A) => (S : 𝓛[A](dcE n n H ⊗ᴴ[A] A)))
    (piFam_coeffForm_apply (famDatum (k := n) (l := n)
      (cliffFamilyRho h (cliffBottFamily n Θ))) f x y)
  have e3 := dbcEv_compacts (K := dcE n n H) y (piFamInv (dcE n n H) (C0.map (coeffVal n n A H)
    (C0curry ((famDatum (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n Θ))) f) x)))
  exact (congrArg (dbcOmega A n H h).symm.conj ((e3.trans e2).trans
    (dbc_coeffVal_famDatum hh Θ f x y))).trans (EvenUnitary.conj_symm_conj _ _)

/-- `x ↦ (b_y ⋆ (1 ⊗̂ Θ(·)(x)))(f)` at the generators `f = u`, `v` as products. -/
lemma dbcKfun_u {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n) (y : V n) :
    dbcKfun H h Θ y u = c0MulLeft n (tensorOne A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))
      ((cliffBottCliffSystem n).cliffHom y u))
      (C0.map (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (cliffNatForm Θ u)) :=
  ZeroAtInftyContinuousMap.ext fun x => (dbcKfun_apply hh Θ y u x).trans (cliffBottSumHom_u _ _)

lemma dbcKfun_v {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n) (y : V n) :
    dbcKfun H h Θ y v = c0MulLeft n (tensorOne A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))
      ((cliffBottCliffSystem n).cliffHom y v))
      (C0.map (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (cliffNatForm Θ u)) +
      c0MulLeft n (tensorOne A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))
      ((cliffBottCliffSystem n).cliffHom y u))
      (C0.map (oneTensor A (ExtH n) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (cliffNatForm Θ v)) :=
  ZeroAtInftyContinuousMap.ext fun x => (dbcKfun_apply hh Θ y v x).trans (cliffBottSumHom_v _ _)

/-- The multiplication part of the slice, as graded ⋆-homomorphisms of `f`:
`(1 ⊗ 𝗐) 𝗌 M_{(Ω⁻¹ Ψ^♮(f)_y Ω)_t} 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹ = (b_y ⋆ (1 ⊗̂ 𝗐 M_{Θ(·)_t} 𝗐⁻¹))(f)`. -/
theorem dbc_slice_mulHom_hom {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n) (y : V n)
    (t : ℝ) :
    (dbcU' A n H).conj.comp ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
      (k := n)).comp ((dil t).comp (dbcKfun H h Θ y))) =
      gradedSum (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y)
        (cliffBottRight A (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj.comp
          ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n)).comp
            ((dil t).comp (cliffNatForm Θ)))))
        (cliffBottLeft_gradedCommute _ _) := by
  refine gradedHom_ext_of_u_v ?_ ?_
  · refine (congrArg (fun g => (dbcU' A n H).conj (mulHom (C := A)
      (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n) (dil t g)))
      (dbcKfun_u hh Θ y)).trans ((dbcU'_conj_mulHom_prod t _ _).trans ?_)
    exact (gradedSum_u (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y)
      (cliffBottRight A (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj.comp
        ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n)).comp
          ((dil t).comp (cliffNatForm Θ))))) (cliffBottLeft_gradedCommute _ _)).symm
  · refine (congrArg (fun g => (dbcU' A n H).conj (mulHom (C := A)
      (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n) (dil t g)))
      (dbcKfun_v hh Θ y)).trans ?_
    refine (congrArg (dbcU' A n H).conj (congrArg (mulHom (C := A)
      (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n))
      (map_add (dil (k := n) (D := 𝓛[A](ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)))) t) _ _))).trans ?_
    refine (congrArg (dbcU' A n H).conj (map_add (mulHom (C := A)
      (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n)) _ _)).trans ?_
    refine (map_add (dbcU' A n H).conj _ _).trans ?_
    refine (congrArg₂ (· + ·) (dbcU'_conj_mulHom_prod t _ _)
      (dbcU'_conj_mulHom_prod t _ _)).trans ?_
    exact (gradedSum_v (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y)
      (cliffBottRight A (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj.comp
        ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n)).comp
          ((dil t).comp (cliffNatForm Θ))))) (cliffBottLeft_gradedCommute _ _)).symm

set_option maxHeartbeats 400000 in
-- the `C₀(ℝⁿ, A)`-module structures are slow to unify
/-- The slice at `y` of `M_{Ψ^♮(f)_t}`, transported by `Ω`. -/
theorem dbc_slice_mulHom (Θ : CliffFamily H A n) (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)) (y : V n)
    (t : ℝ) (c : 𝒮) :
    (ampU n (dbcOmega A n H h).symm).conj (dbcEvL (A := A) (dcE n n H) y n
      (mulHom (dil t (coeffForm (famDatum (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n
          Θ))) c)))) =
      mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n)
        (dil t (dbcKfun H h Θ y c)) := by
  refine (congrArg (ampU n (dbcOmega A n H h).symm).conj
    ((dbcEvL_mulHom (K := dcE n n H) y n _).trans (congrArg (mulHom (C := A)
      (F := dcE n n H ⊗ᴴ[A] A) (k := n)) (C0_map_dil _ t _)))).trans ?_
  exact (ampU_conj_mulHom _ _).trans (congrArg (mulHom (C := A)
    (F := ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) (k := n)) (C0_map_dil _ t _))

set_option maxHeartbeats 400000 in
-- the `C₀(ℝⁿ, A)`-module structures are slow to unify
/-- `α̂(X)(y) = (1 ⊗ 𝗐) 𝗌 Ω⁻¹ X_y Ω 𝗌⁻¹ (1 ⊗ 𝗐)⁻¹` for compact `X` (via the transport identity). -/
theorem dbc_alphaHatK_apply {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x)
    (X : 𝒦[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n)) (y : V n) :
    (alphaHatK n n A H (V n) X y : 𝓛[A](ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) =
      (dbcU' A n H).conj ((ampU n (dbcOmega A n H h).symm).conj
        (dbcEvL (A := A) (dcE n n H) y n
          (X : 𝓛[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n)))) := by
  have e1 := EvenUnitary.symm_conj_eq_of_conj_eq _ (dbcEvL_compacts (K := dcE n n H) y n X).symm
  refine (coe_alphaHatK_apply X y).trans ?_
  refine (congrArg (dcV n n A H).conj e1.symm).trans ?_
  refine Eq.symm ((congrArg (fun U : EvenUnitary A
      (L2F A (ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) n) (ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A)) =>
      U.conj ((ampU n (dbcOmega A n H h).symm).conj (dbcEvL (A := A) (dcE n n H) y n
        (X : 𝓛[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n)))))
    (dbc_transport hh).symm).trans ?_)
  refine (EvenUnitary.conj_trans (ampU n (dbcOmega A n H h))
    ((HilbTensor.assoc A (L2H n) (dcE n n H) A).symm.trans (dcV n n A H)) _).trans ?_
  refine (congrArg ((HilbTensor.assoc A (L2H n) (dcE n n H) A).symm.trans (dcV n n A H)).conj
    ((congrArg (fun U : EvenUnitary A (L2F A (dcE n n H ⊗ᴴ[A] A) n)
        (L2F A (ExtH n ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))) n) =>
      (ampU n (dbcOmega A n H h)).conj (U.conj (dbcEvL (A := A) (dcE n n H) y n
        (X : 𝓛[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n)))))
      (dbc_ampU_symm (dbcOmega A n H h)).symm).trans
      (evenUnitary_conj_symm_conj _ _))).trans ?_
  exact EvenUnitary.conj_trans _ _ _

/-- **The slice formula** (vault "The two families"): for `X = f(D_t) M_{Ψ^♮(c)_t}`,
`α̂(X)(y) = (1 ⊗̂ 𝗐 a(D⁰_t) 𝗐⁻¹) (b_y ⋆ (1 ⊗̂ 𝗐 M_{Θ(·)_t} 𝗐⁻¹))(c)`. -/
theorem dbc_key {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n) (y : V n)
    {t : ℝ} (ht : 0 < t) (a c : 𝒮)
    (hX : (diracSystem n n A H (V n)).diracCalc t a * mulHom (dil t (coeffForm (famDatum (k := n)
        (l := n) (cliffFamilyRho h (cliffBottFamily n Θ))) c)) ∈
      𝒦[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n)) :
    (alphaHatK n n A H (V n) ⟨_, hX⟩ y : 𝓛[A](ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) =
      oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)
        ((dbcW A n H).conj ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t a)) *
      gradedSum (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y)
        (cliffBottRight A (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj.comp
          ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n)).comp
            ((dil t).comp (cliffNatForm Θ))))) (cliffBottLeft_gradedCommute _ _) c := by
  refine (dbc_alphaHatK_apply hh _ y).trans ?_
  refine (congrArg (fun T => (dbcU' A n H).conj ((ampU n (dbcOmega A n H h).symm).conj T))
    (map_mul (dbcEvL (A := A) (dcE n n H) y n) _ _)).trans ?_
  refine (congrArg (dbcU' A n H).conj (map_mul (ampU n (dbcOmega A n H h).symm).conj _ _)).trans ?_
  refine (map_mul (dbcU' A n H).conj _ _).trans (congrArg₂ (· * ·)
    (dbc_slice_diracCalc hh y ht a) ?_)
  exact (congrArg (dbcU' A n H).conj (dbc_slice_mulHom Θ h y t c)).trans
    (DFunLike.congr_fun (dbc_slice_mulHom_hom hh Θ y t) c)

end Slice

/-! ### The Bott family of `Φ_t` -/

section BetaFormula

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {n : ℕ} {H : GHilb ℂ}

/-- `𝗃(λ ⊗ e_∅) = λ`. -/
lemma dbc_sumMap_zero (a : Analysis.Exterior.Λ n) :
    Analysis.Exterior.sumMap n 0 (Analysis.Exterior.tmul a
      (Analysis.Exterior.basisVec (∅ : Finset (Fin 0)))) = a := by
  refine PiLp.ext fun K => ?_
  obtain ⟨I, J, rfl⟩ := Analysis.Exterior.joinFinset_surjective (k := n) (l := 0) K
  have hJ : J = ∅ := Subsingleton.elim _ _
  subst hJ
  rw [Analysis.Exterior.sumMap_apply_joinFinset, Analysis.Exterior.tmul_apply,
    Analysis.Exterior.basisVec_apply, ite_eq_left_of_eq_true _ _ (eq_self _), mul_one]
  have hI : Analysis.Exterior.joinFinset I (∅ : Finset (Fin 0)) = I :=
    Finset.ext fun x => Analysis.Exterior.castAdd_mem_joinFinset I ∅ x
  rw [hI]

/-- `P⁻¹ x = e_∅ ⊗ x`. -/
lemma dbc_pointUnitary_symm {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F] (x : F) :
    (pointUnitary A F).symm x = HilbTensor.tmul A extUnit0 x :=
  (pointUnitary A F).injective (by
    rw [EvenUnitary.apply_symm_apply, pointUnitary_tmul, extEv0_unit0, one_smul])

/-- `𝗃_F (1 ⊗ P⁻¹) : Λ_n ⊗ F ≅ Λ_{n+0} ⊗ F` is the identity (`𝗃(λ ⊗ e_∅) = λ`). -/
theorem dbc_li0Unitary_apply {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]
    (w : ExtH n ⊗ᴴ[A] F) : li0Unitary A F n w = w := by
  refine InteriorTensor.eq_of_tmul _ (f := fun w => li0Unitary A F n w) (g := fun w => w)
    (EvenUnitary.continuous_coe _) continuous_id (EvenUnitary.map_add _) (fun _ _ => rfl)
    (fun μ x => ?_) w
  change li0Unitary A F n (HilbTensor.tmul A μ x) = HilbTensor.tmul A μ x
  rw [li0Unitary, EvenUnitary.trans_apply, moduleUnitary_tmul, dbc_pointUnitary_symm,
    cliffBottSumTensor_tmul_tmul, cliffBottSumUnitary_tmul']
  congr 1
  exact congrArg (cliffBottExtEquiv (n + 0)) (dbc_sumMap_zero _)

lemma dbc_li0Unitary_conj {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]
    (T : 𝓛[A](ExtH n ⊗ᴴ[A] F)) : (li0Unitary A F n).conj T = T :=
  (EvenUnitary.conj_eq_iff _).2 fun w => by rw [dbc_li0Unitary_apply, dbc_li0Unitary_apply]

/-- The values of `β^n Φ_t`: `(β^n Φ_t)(f)(y) = (b_y ⋆ (1 ⊗̂ Φ_t))(f)`. -/
theorem dbc_incl_dbcBeta
    (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) (t : Ray) (f : 𝒮)
    (y : V n) :
    (cliffCompacts (dcH' n H) A n).incl (dbcBeta χ0 t f y) =
      cliffBottSumHom y ((𝒦[A](dcH' n H ⊗ᴴ[A] A)).incl.comp (dbcPhi χ0 t)) f := by
  have hfib : (pointUnitary A (dcH' n H ⊗ᴴ[A] A)).conj.comp
      (cliffBottFiber (cliffFamilyOfHom0 (dcH' n H) A (dbcPhi χ0 t)) 0) =
      (𝒦[A](dcH' n H ⊗ᴴ[A] A)).incl.comp (dbcPhi χ0 t) :=
    GradedHom.ext fun g => (congrArg (pointUnitary A (dcH' n H ⊗ᴴ[A] A)).conj
      (EvenUnitary.embCompacts_toIsometry _ _)).trans (evenUnitary_conj_symm_conj _ _)
  have e1 := li0Unitary_conj_cliffBottSumHom (F := dcH' n H ⊗ᴴ[A] A) n y
    (cliffBottFiber (cliffFamilyOfHom0 (dcH' n H) A (dbcPhi χ0 t)) 0) f
  have e2 := ((dbc_li0Unitary_conj (F := dcH' n H ⊗ᴴ[A] A) _).symm.trans
    (congrArg (fun φ => (li0Unitary A (dcH' n H ⊗ᴴ[A] A) n).conj (cliffBottSumHom y φ f))
      hfib.symm)).trans e1
  refine Eq.trans ?_ e2.symm
  exact (incl_cliffBottFamily_apply' (k := n) (l := 0)
    (cliffFamilyOfHom0 (dcH' n H) A (dbcPhi χ0 t)) f y).trans
    (congrArg₂ (fun (x : V n) (z : V 0) => cliffBottValueAt n
      (cliffFamilyOfHom0 (dcH' n H) A (dbcPhi χ0 t)) x z f)
      (cliffBottSplitL_zero (k := n) y) (cliffBott_V_zero_eq _ 0))

end BetaFormula

/-! ### Lifts of asymptotic graded sums, at the generators -/

section LiftCriterion

/-- `(χ_t)` lifts `σ^Ψ = φ^D ⋆ φ^Ψ` iff `χ_t(u) - u(D_t) M_{Ψ(u)_t} → 0` and
`χ_t(v) - (v(D_t) M_{Ψ(u)_t} + u(D_t) M_{Ψ(v)_t}) → 0`. -/
theorem dbc_isLift_diracSum_iff {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    (δ : CliffordSystem k C F) (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (p : 𝒮 →⋆ᵍ (Ray →ᵇ 𝓛[C](L2F C F k))) :
    IsLift p (δ.diracSum Ψ hc) ↔
      Filter.Tendsto (fun t : Ray => ‖p u t - δ.diracCalc t u * mulHom (dil t (Ψ u))‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : Ray => ‖p v t - (δ.diracCalc t v * mulHom (dil t (Ψ u)) +
        δ.diracCalc t u * mulHom (dil t (Ψ v)))‖) Filter.atTop (nhds 0) := by
  have eu : δ.diracSum Ψ hc u = AsymptoticAlgebra.mk _ ((BoundedPath.ofHomFamily (fun t : Ray =>
      δ.diracCalc t)
        δ.continuous_diracCalc_ray) u * (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C)
            (F := F) (k := k)).comp (dil t))
        continuous_mulHom_dil_ray) (Ψ u)) :=
    (gradedSum_u _ _ _).trans
      (map_mul (AsymptoticAlgebra.mk 𝓛[C](L2F C F k)) ((BoundedPath.ofHomFamily (fun t : Ray =>
          δ.diracCalc t)
        δ.continuous_diracCalc_ray) u) ((BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C)
            (F := F) (k := k)).comp (dil t))
        continuous_mulHom_dil_ray) (Ψ u))).symm
  have ev : δ.diracSum Ψ hc v = AsymptoticAlgebra.mk _ ((BoundedPath.ofHomFamily (fun t : Ray =>
      δ.diracCalc t)
        δ.continuous_diracCalc_ray) v * (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C)
            (F := F) (k := k)).comp (dil t))
        continuous_mulHom_dil_ray) (Ψ u) +
      (BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t)
        δ.continuous_diracCalc_ray) u * (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C)
            (F := F) (k := k)).comp (dil t))
        continuous_mulHom_dil_ray) (Ψ v)) :=
    (gradedSum_v _ _ _).trans (by
      rw [map_add, map_mul, map_mul]
      rfl)
  have iu := AsymptoticAlgebra.mk_eq_mk_iff (f := p u) (g := (BoundedPath.ofHomFamily (fun t : Ray
      => δ.diracCalc t)
        δ.continuous_diracCalc_ray) u * (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C)
            (F := F) (k := k)).comp (dil t))
        continuous_mulHom_dil_ray) (Ψ u))
  have iv := AsymptoticAlgebra.mk_eq_mk_iff (f := p v)
    (g := (BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t)
        δ.continuous_diracCalc_ray) v * (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C)
            (F := F) (k := k)).comp (dil t))
        continuous_mulHom_dil_ray) (Ψ u) + (BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t)
        δ.continuous_diracCalc_ray) u * (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C)
            (F := F) (k := k)).comp (dil t))
        continuous_mulHom_dil_ray) (Ψ v))
  constructor
  · intro h
    exact ⟨iu.1 ((DFunLike.congr_fun h u).trans eu), iv.1 ((DFunLike.congr_fun h v).trans ev)⟩
  · rintro ⟨hu, hv⟩
    exact gradedHom_ext_of_u_v ((iu.2 hu).trans eu.symm) ((iv.2 hv).trans ev.symm)

/-- `‖O (L X) - L Y‖ ≤ ‖L‖ ‖O X - Y‖` if `O L = L O`. -/
lemma dbc_norm_le_u {R : Type*} [NonUnitalNormedRing R] (L O X Y : R) (hc : O * L = L * O) :
    ‖O * (L * X) - L * Y‖ ≤ ‖L‖ * ‖O * X - Y‖ := by
  have e : O * (L * X) - L * Y = L * (O * X - Y) := by
    rw [← mul_assoc, hc, mul_assoc, mul_sub]
  rw [e]
  exact norm_mul_le _ _

/-- The `v`-version of `dbc_norm_le_u`. -/
lemma dbc_norm_le_v {R : Type*} [NonUnitalNormedRing R] (L L' O O' X X' Y Y' : R)
    (h1 : O' * L = L * O') (h2 : O * L' = L' * O) (h3 : O * L = L * O) :
    ‖O' * (L * X) + O * (L' * X + L * X') - (L' * Y + L * Y')‖ ≤
      ‖L‖ * ‖O' * X + O * X' - Y'‖ + ‖L'‖ * ‖O * X - Y‖ := by
  have e : O' * (L * X) + O * (L' * X + L * X') - (L' * Y + L * Y') =
      L * (O' * X + O * X' - Y') + L' * (O * X - Y) := by
    have a1 : O' * (L * X) = L * (O' * X) := by rw [← mul_assoc, h1, mul_assoc]
    have a2 : O * (L' * X) = L' * (O * X) := by rw [← mul_assoc, h2, mul_assoc]
    have a3 : O * (L * X') = L * (O * X') := by rw [← mul_assoc, h3, mul_assoc]
    rw [mul_add, a1, a2, a3, mul_sub, mul_sub, mul_add]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

lemma dbc_tendsto_const_mul {f : Ray → ℝ} (c : ℝ)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => c * f t) Filter.atTop (nhds 0) := by
  simpa using hf.const_mul c

lemma dbc_tendsto_add_mul {f g : Ray → ℝ} (c d : ℝ)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => c * f t + d * g t) Filter.atTop (nhds 0) := by
  simpa using (hf.const_mul c).add (hg.const_mul d)

lemma dbc_squeeze {E : Type*} [SeminormedAddCommGroup E] {F : Ray → E} {g : Ray → ℝ}
    (hfg : ∀ t, ‖F t‖ ≤ g t) (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => ‖F t‖) Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => norm_nonneg _) hfg hg

end LiftCriterion

/-! ### The main theorem -/

section Main

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {n : ℕ} {H : GHilb ℂ}

lemma dbc_dil_coeffForm_mem (Θ : CliffFamily H A n) (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)) (t : ℝ)
    (c : 𝒮) (x : Rk n) : dil t (coeffForm (famDatum (k := n) (l := n) (cliffFamilyRho h
        (cliffBottFamily n Θ))) c) x ∈ 𝒦[C₀(V n, A)](dcF n n A H (V n)) := by
  obtain ⟨z, hz⟩ := exists_dil_apply_eq (k := n) t (coeffForm (famDatum (k := n) (l := n)
      (cliffFamilyRho h (cliffBottFamily n Θ))) c) x
  exact hz ▸ coeffForm_mem_compacts _ c z

/-- The pointwise estimate at `u` (vault "The two families"). -/
theorem dbc_pointwise_u {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n)
    (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) (t : Ray) (y : V n)
    (hX : (diracSystem n n A H (V n)).diracCalc t u * mulHom (dil t (coeffForm
      (famDatum (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n Θ))) u)) ∈
      𝒦[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n)) :
    ‖(alphaHatK n n A H (V n) ⟨_, hX⟩ y : 𝓛[A](ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) -
      (cliffCompacts (dcH' n H) A n).incl (dbcBeta χ0 t u y)‖ ≤
      ‖u‖ * ‖(χ0 u t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)) -
        (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u *
          mulHom (dil t (cliffNatForm Θ u))‖ := by
  have ht : (0 : ℝ) < t := lt_of_lt_of_le one_pos t.2
  have e1 := (dbc_key hh Θ y ht u u hX).trans (congrArg (oneTensor A (ExtH n)
    (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u)) * ·)
    (gradedSum_u (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y)
      (cliffBottRight A (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj.comp
        ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n)).comp
          ((dil (t : ℝ)).comp (cliffNatForm Θ))))) (cliffBottLeft_gradedCommute _ _)))
  have e2 := (dbc_incl_dbcBeta χ0 t u y).trans (cliffBottSumHom_u y _)
  have hc := (cliffBottLeft_gradedCommute (A := A) (G := dcH' n H ⊗ᴴ[A] A) y
    ((dbcW A n H).conj.comp ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t))).even_left u u
    isEven_u
  refine (congrArg₂ (fun a b => ‖a - b‖) e1 e2).trans_le ((dbc_norm_le_u _ _ _ _ hc).trans ?_)
  refine mul_le_mul (NonUnitalStarAlgHom.norm_apply_le
    (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y).toNonUnitalStarAlgHom u) ?_ (norm_nonneg _)
    (norm_nonneg _)
  have e3 := ((map_sub ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj)
    ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ u)))
    (χ0 u t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))).trans (congrArg₂ (· - ·)
      (map_mul ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj) _ _)
      (congrArg (oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A))
        (EvenUnitary.embCompacts_toIsometry (dbcW A n H) (χ0 u t)).symm))).symm
  exact ((congrArg norm e3).trans_le (NonUnitalStarAlgHom.norm_apply_le
    ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp
      (dbcW A n H).conj).toNonUnitalStarAlgHom _)).trans_eq (norm_sub_rev _ _)

/-- The pointwise estimate at `v`. -/
theorem dbc_pointwise_v {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n)
    (χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) (t : Ray) (y : V n)
    (hX1 : (diracSystem n n A H (V n)).diracCalc t v * mulHom (dil t (coeffForm (famDatum (k := n)
        (l := n) (cliffFamilyRho h (cliffBottFamily n Θ))) u)) ∈
      𝒦[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n))
    (hX2 : (diracSystem n n A H (V n)).diracCalc t u * mulHom (dil t (coeffForm (famDatum (k := n)
        (l := n) (cliffFamilyRho h (cliffBottFamily n Θ))) v)) ∈
      𝒦[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n)) :
    ‖(alphaHatK n n A H (V n) (⟨_, hX1⟩ + ⟨_, hX2⟩) y :
        𝓛[A](ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) -
      (cliffCompacts (dcH' n H) A n).incl (dbcBeta χ0 t v y)‖ ≤
      ‖u‖ * ‖(χ0 v t : (𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) - ((cliffSystemOf n A (H ⊗ᴴ[A]
          A)).diracCalc t v * mulHom (dil t (cliffNatForm Θ u)) +
          (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ v)))‖ +
      ‖v‖ * ‖(χ0 u t : (𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))) - (cliffSystemOf n A (H ⊗ᴴ[A]
          A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ u))‖ := by
  have ht : (0 : ℝ) < t := lt_of_lt_of_le one_pos t.2
  have e1 := (congrArg (fun G : C₀(V n, 𝒦[A](ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) =>
    ((G y : 𝒦[A](ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))) : 𝓛[A](ExtH n ⊗ᴴ[A] (dcH' n H ⊗ᴴ[A] A))))
    (map_add (alphaHatK n n A H (V n)) ⟨_, hX1⟩ ⟨_, hX2⟩)).trans
    (congrArg₂ (· + ·) ((dbc_key hh Θ y ht v u hX1).trans (congrArg
      (((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj) ((cliffSystemOf n A (H
          ⊗ᴴ[A] A)).diracCalc t v) * ·) (gradedSum_u (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y)
      (cliffBottRight A (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj.comp
        ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n)).comp
          ((dil (t : ℝ)).comp (cliffNatForm Θ))))) (cliffBottLeft_gradedCommute _ _))))
      ((dbc_key hh Θ y ht u v hX2).trans (congrArg
      (((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj) ((cliffSystemOf n A (H
          ⊗ᴴ[A] A)).diracCalc t u) * ·) (gradedSum_v (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y)
      (cliffBottRight A (dcH' n H ⊗ᴴ[A] A) ((dbcW A n H).conj.comp
        ((mulHom (C := A) (F := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (k := n)).comp
          ((dil (t : ℝ)).comp (cliffNatForm Θ))))) (cliffBottLeft_gradedCommute _ _)))))
  have e2 := (dbc_incl_dbcBeta χ0 t v y).trans (cliffBottSumHom_v y _)
  have hcomm := cliffBottLeft_gradedCommute (A := A) (G := dcH' n H ⊗ᴴ[A] A) y
    ((dbcW A n H).conj.comp ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t))
  refine (congrArg₂ (fun a b => ‖a - b‖) e1 e2).trans_le ((dbc_norm_le_v _ _ _ _ _ _ _ _
    (hcomm.even_left u v isEven_u) (hcomm.even_right v u isEven_u)
    (hcomm.even_left u u isEven_u)).trans ?_)
  refine add_le_add (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le
    (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y).toNonUnitalStarAlgHom u) ?_ (norm_nonneg _)
    (norm_nonneg _)) (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le
    (cliffBottLeft A (dcH' n H ⊗ᴴ[A] A) y).toNonUnitalStarAlgHom v) ?_ (norm_nonneg _)
    (norm_nonneg _))
  · have e3 := ((map_sub ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj)
      ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t v * mulHom (dil t (cliffNatForm Θ u)) +
        (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ v))) (χ0 v t
            : (𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)))).trans
      (congrArg₂ (· - ·) ((map_add ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n
          H).conj) _ _).trans (congrArg₂ (· + ·) (map_mul ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A]
              A)).comp (dbcW A n H).conj) _ _)
        (map_mul ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj) _ _)))
        (congrArg (oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)) (EvenUnitary.embCompacts_toIsometry
            (dbcW A n H) (χ0 v t)).symm))).symm
    exact ((congrArg norm e3).trans_le (NonUnitalStarAlgHom.norm_apply_le
      ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj).toNonUnitalStarAlgHom
          _)).trans_eq (norm_sub_rev _ _)
  · have e3 := ((map_sub ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj)
      ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ u))) (χ0 u t
          : (𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)))).trans
      (congrArg₂ (· - ·) (map_mul ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n
          H).conj) _ _)
        (congrArg (oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)) (EvenUnitary.embCompacts_toIsometry
            (dbcW A n H) (χ0 u t)).symm))).symm
    exact ((congrArg norm e3).trans_le (NonUnitalStarAlgHom.norm_apply_le
      ((oneTensor A (ExtH n) (dcH' n H ⊗ᴴ[A] A)).comp (dbcW A n H).conj).toNonUnitalStarAlgHom
          _)).trans_eq (norm_sub_rev _ _)


/-- **The lift property** (vault `dirac_bott_commutation_proof`, "Comparison with the Dirac
construction for `Θ`"): if `(χ⁰_t)` lifts `σ^{Θ^♮}` then `χ_t = α̂⁻¹(β^n(𝗐 χ⁰_t 𝗐⁻¹))` lifts
`σ^{Ψ^♮}` for `Ψ = ρ_h β^n Θ`. -/
theorem dbc_isLift {h : V (n + n) ≃ₗᵢ[ℝ] V (n + n)}
    (hh : ∀ x y : V n, h (appendVec x y) = appendVec y x) (Θ : CliffFamily H A n)
    {χ0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n))}
    (hχ0 : IsLift ((BoundedPath.map (𝒦[A](L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)).incl).comp χ0)
      ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracSum (cliffNatForm Θ) (cliffNatForm_mem_commutant Θ))) :
    IsLift ((BoundedPath.map (dcKG n n A H (V n)).incl).comp (dbcLift χ0))
      ((diracSystem n n A H (V n)).diracSum
        (coeffForm (famDatum (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n Θ))))
        (coeffForm_mem_commutant _)) := by
  have hX : ∀ (t : Ray) (a c : 𝒮), (diracSystem n n A H (V n)).diracCalc t a *
      mulHom (dil t (coeffForm (famDatum (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n
          Θ))) c)) ∈
      𝒦[C₀(V n, A)](L2F C₀(V n, A) (dcF n n A H (V n)) n) := fun t a c =>
    (diracSystem n n A H (V n)).diracCalc_mul_mulHom_mem_compacts (lt_of_lt_of_le one_pos t.2) a _
      (dbc_dil_coeffForm_mem Θ h t c)
  have pu := fun (t : Ray) (y : V n) => dbc_pointwise_u hh Θ χ0 t y (hX t u u)
  have pv := fun (t : Ray) (y : V n) => dbc_pointwise_v hh Θ χ0 t y (hX t v u) (hX t u v)
  have hbu := fun t : Ray => dbc_norm_sub_dbcAlphaInv_le (k := n) (l := n) (A := A) (H := H)
    (Y := V n) _ (dbcBeta χ0 t u) (by positivity) (pu t)
  have hbv := fun t : Ray => dbc_norm_sub_dbcAlphaInv_le (k := n) (l := n) (A := A) (H := H)
    (Y := V n) _ (dbcBeta χ0 t v) (by positivity) (pv t)
  have k1 : ∀ t : Ray, ‖((BoundedPath.map (dcKG n n A H (V n)).incl).comp (dbcLift χ0)) u t -
      (diracSystem n n A H (V n)).diracCalc t u * mulHom (dil t (coeffForm (famDatum (k := n) (l
          := n) (cliffFamilyRho h (cliffBottFamily n Θ))) u))‖ ≤
      ‖u‖ * ‖(χ0 u t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)) - (cliffSystemOf n A (H ⊗ᴴ[A]
          A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ u))‖ :=
    fun t => (norm_sub_rev _ _).trans_le (hbu t)
  have k2 : ∀ t : Ray, ‖((BoundedPath.map (dcKG n n A H (V n)).incl).comp (dbcLift χ0)) v t -
      ((diracSystem n n A H (V n)).diracCalc t v * mulHom (dil t (coeffForm (famDatum (k := n) (l
          := n) (cliffFamilyRho h (cliffBottFamily n Θ))) u)) +
      (diracSystem n n A H (V n)).diracCalc t u * mulHom (dil t (coeffForm (famDatum (k := n) (l
          := n) (cliffFamilyRho h (cliffBottFamily n Θ))) v)))‖ ≤
      ‖u‖ * ‖(χ0 v t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)) - ((cliffSystemOf n A (H ⊗ᴴ[A]
          A)).diracCalc t v * mulHom (dil t (cliffNatForm Θ u)) +
          (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ v)))‖ +
      ‖v‖ * ‖(χ0 u t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)) - (cliffSystemOf n A (H ⊗ᴴ[A]
          A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ u))‖ :=
    fun t => (norm_sub_rev _ _).trans_le (hbv t)
  have h0 := (dbc_isLift_diracSum_iff (cliffSystemOf n A (H ⊗ᴴ[A] A)) (cliffNatForm Θ)
      (cliffNatForm_mem_commutant Θ) _).1 hχ0
  have g1 : Filter.Tendsto (fun t : Ray => ‖u‖ * ‖(χ0 u t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A))
      n)) -
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ u))‖)
          Filter.atTop (nhds 0) :=
    dbc_tendsto_const_mul ‖u‖ h0.1
  have g2 : Filter.Tendsto (fun t : Ray =>
      ‖u‖ * ‖(χ0 v t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)) - ((cliffSystemOf n A (H ⊗ᴴ[A]
          A)).diracCalc t v * mulHom (dil t (cliffNatForm Θ u)) +
          (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ v)))‖ +
      ‖v‖ * ‖(χ0 u t : 𝓛[A](L2F A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)) - (cliffSystemOf n A (H ⊗ᴴ[A]
          A)).diracCalc t u * mulHom (dil t (cliffNatForm Θ u))‖)
      Filter.atTop (nhds 0) :=
    dbc_tendsto_add_mul ‖u‖ ‖v‖ h0.2 h0.1
  exact (dbc_isLift_diracSum_iff (diracSystem n n A H (V n)) (coeffForm (famDatum (k := n) (l :=
      n) (cliffFamilyRho h (cliffBottFamily n Θ)))) (coeffForm_mem_commutant _) ((BoundedPath.map
          (dcKG n n A H (V n)).incl).comp (dbcLift χ0))).2
    ⟨dbc_squeeze k1 g1, dbc_squeeze k2 g2⟩

/-- Vault `dirac_bott_commutation` (family form, C1): for the block exchange `h` and an
`n`-family `Θ` on a separable `H`,
`β^n_{0,A}(∂_δ Θ) = J(ρ_h β^n Θ)`, i.e. `β^n_{0,A} α^n_{0,A} [Θ]_n = α^n_{n,A} R_h β^n_{n,A} [Θ]_n`
(with `α^n_{0,A}[Θ]_n = ∂_δ Θ`). -/
theorem cliffBottHom0_cliffDiracClass {n : ℕ} (h : V (n + n) ≃ₗᵢ[ℝ] V (n + n))
    (hh : ∀ x y : V n, h (Analysis.Exterior.appendVec x y) = Analysis.Exterior.appendVec y x)
    {H : GHilb ℂ} [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H A n) :
    cliffBottHom0 n A (cliffDiracClass Θ) =
      familyAlphaClass (k := n) (l := n) (cliffFamilyRho h (cliffBottFamily n Θ)) := by
  obtain ⟨χ0, hχ0⟩ := (cliffSystemOf n A (H ⊗ᴴ[A] A)).exists_isLift_compacts (cliffNatForm Θ)
    (cliffNatForm_mem_commutant Θ) (cliffNatForm_mem_compacts Θ)
  have hL : cliffDiracClass Θ = cliffFamilyClass0 (cliffFamilyOfHom0 (dcH' n H) A
      (dbcPhi χ0 ⟨1, le_rfl⟩)) := by
    refine ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracClass_eq _ _ _ hχ0 ⟨1, le_rfl⟩).trans ?_
    refine (K.mk_embCompacts (G := L2FG A (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) n)
      (G' := GHilb.of (dcH' n H ⊗ᴴ[A] A)) (dbcW A n H).toIsometry ((BoundedPath.eval (⟨1, le_rfl⟩
          : Ray)).comp χ0)).symm.trans ?_
    exact congrArg (fun φ => K.mk (⟨GHilb.of (dcH' n H ⊗ᴴ[A] A), φ⟩ : KTheory.Cycle A))
      (cliffFamilyHom0_ofHom0 (dbcPhi χ0 ⟨1, le_rfl⟩)).symm
  rw [hL, cliffBottHom0_cliffFamilyClass0]
  refine Eq.trans ?_ (cliffFamilyClass_alphaHat _ (dbc_isLift hh Θ hχ0) ⟨1, le_rfl⟩)
  exact congrArg cliffFamilyClass (alphaHat_dbcLift χ0 ⟨1, le_rfl⟩).symm

end Main

end IndexTheory.Bott
