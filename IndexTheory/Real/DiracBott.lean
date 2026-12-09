/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Oscillator
public import IndexTheory.Real.DiracClass
public import IndexTheory.Real.BottFamily
public import IndexTheory.Bott.DiracBottIdentity

@[expose] public section

/-!
# The Real Dirac–Bott identity

Vault: `statements/dirac_bott_identity.md` (Real version).

* `ℋ_k` with the pointwise conjugation `K` is a Real graded Hilbert space; `g ↦ g(s⁻¹B)`
  (`oscHom`) is Real (`K f(B) K = f̄(B)`), so are `α^B_s ⋆ β_B` (`eta`), the Gaussian embedding
  `x ↦ γ_k ⊗ x` and `𝖺 : L²(ℝᵏ) ⊗ (Λ_k ⊗ F') ≅ ℋ_k ⊗ F'`.
* `δ_j = i ĉ(e_j) ⊗ 1` (`cliffSystemOf`) is anti-Real, `c(e_j) ⊗ 1` (`posSystemOf`) is Real;
  `Ψ^Θ` and the lift `χ_t = 𝖺⁻¹ η_t 𝖺` are Real for Real `Θ`.
* `rdiracClass_bottFamily`: `∂_δ(Ψ^Θ) = [F', Θ]` in `KR(C)`.
-/

noncomputable section

open MeasureTheory ComplexConjugate
open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor
open IndexTheory.Real.Oscillator
open IndexTheory.Real.Exterior (conjΛ conjΛ_apply)

universe u

/-! ### `ℋ_k` as a Real graded Hilbert space -/

section Hk

variable {k : ℕ}

lemma starH_gradingH (ξ : Analysis.Oscillator.ℋ k) :
    starH (Analysis.Oscillator.gradingH k ξ) = Analysis.Oscillator.gradingH k (starH ξ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_starH (Analysis.Oscillator.gradingH k ξ),
    (Analysis.Exterior.grading k).coeFn_compLpL (p := 2) (μ := volume) ξ,
    (Analysis.Exterior.grading k).coeFn_compLpL (p := 2) (μ := volume) (starH ξ),
    coeFn_starH ξ] with y h1 h2 h3 h4
  rw [h1]
  change conjΛ (((Analysis.Exterior.grading k).compLpL 2 volume ξ : _ → _) y) =
    ((Analysis.Exterior.grading k).compLpL 2 volume (starH ξ) : _ → _) y
  rw [h2, h3, h4]
  exact (Exterior.isRealOp_grading _).symm

/-- `ℋ_k` with the pointwise conjugation fixing the real wedges. -/
instance instRealHilbertModuleHk : RealHilbertModule ℂ (Hk k) :=
  RealHilbertModule.ofRealOp (starH (n := k))
    (fun ξ => starH_starH (show Analysis.Oscillator.ℋ k from ξ))
    (fun ξ a => starH.map_smulₛₗ a (show Analysis.Oscillator.ℋ k from ξ))
    (fun ξ η => inner_starH (show Analysis.Oscillator.ℋ k from ξ) η)
    (fun ξ => by
      change starH ((hkGrading k) (show Analysis.Oscillator.ℋ k from ξ)) =
        (hkGrading k) (starH (show Analysis.Oscillator.ℋ k from ξ))
      rw [← HilbGrading.toCLM_apply, hkGrading_toCLM, ← HilbGrading.toCLM_apply,
        hkGrading_toCLM]
      exact starH_gradingH _)

lemma realOp_Hk (ξ : Hk k) : realOp (A := ℂ) ξ = starH (show Analysis.Oscillator.ℋ k from ξ) :=
  rfl

lemma realConj_toAdjointable_Hk (X : Analysis.Oscillator.ℋ k →L[ℂ] Analysis.Oscillator.ℋ k)
    (Y : Analysis.Oscillator.ℋ k →L[ℂ] Analysis.Oscillator.ℋ k)
    (h : ∀ ξ, starH (X (starH ξ)) = Y ξ) :
    realConj (ScalarHilb.toAdjointable (hkGrading k) X : 𝓛[ℂ](Hk k)) =
      ScalarHilb.toAdjointable (hkGrading k) Y :=
  Adjointable.ext fun ξ => h ξ

lemma realConj_projZero : realConj (projZero k) = projZero k :=
  realConj_toAdjointable_Hk _ _ (starH_P 0)

lemma starH_gaussH : starH (Analysis.Oscillator.gaussH k) = Analysis.Oscillator.gaussH k :=
  starH_toLp (conjΛ_hermiteVec 0 ∅)

/-- `g ↦ g(s⁻¹B)` is Real. -/
theorem isReal_oscHom (s : ℝ) : (oscHom k s).IsReal := fun g => by
  rcases lt_or_ge 0 s with hs | hs
  · rw [oscHom_of_pos k hs, oscHom_of_pos k hs]
    refine (realConj_toAdjointable_Hk _ _ fun ξ => ?_).symm
    rw [Analysis.Oscillator.oscCalcScaled_eq _ (dilS s hs.ne' g) (dilS_apply s hs.ne' g),
      Analysis.Oscillator.oscCalcScaled_eq _ (dilS s hs.ne' (realConj g))
        (dilS_apply s hs.ne' (realConj g)), starH_oscCalc]
    congr 2
  · rw [oscHom_of_nonpos k hs, oscHom_of_nonpos k hs, realConj_smul, realConj_projZero,
      realConj_spectral]
    rfl

end Hk

/-! ### `η_s`, the Gaussian embedding and `𝖺` -/

section Eta

variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  [RealStructure C] (k : ℕ) {F' : RGHilb C}

lemma isReal_etaL {Θ : 𝒮 →⋆ᵍ 𝒦[C](F')} (hΘ : Θ.IsReal) (s : ℝ) : (etaL k Θ s).IsReal :=
  isReal_gradedSum _ ((isReal_tensorOne (B := C) (Hk k) F').comp (isReal_oscHom s))
    ((isReal_oneTensor (B := C) (Hk k) F').comp
      (GradedHom.IsReal.comp (show (𝒦[C](F')).incl.IsReal from fun _ => rfl) hΘ))

lemma isReal_eta {Θ : 𝒮 →⋆ᵍ 𝒦[C](F')} (hΘ : Θ.IsReal) (s : ℝ) : (eta k Θ s).IsReal :=
  fun f => Subtype.ext (isReal_etaL k hΘ s f)

lemma isReal_gaussIsometry : (gaussIsometry k F'.toGHilb).IsReal := fun e => by
  change HilbTensor.tmul C (gaussHk k) (realOp (A := C) e) =
    realOp (A := C) (HilbTensor.tmul C (gaussHk k) e)
  rw [realOp_hilbTensor_tmul, realOp_Hk]
  exact congrArg (fun ξ => HilbTensor.tmul C ξ (realOp (A := C) e)) starH_gaussH.symm

/-- Real Step 2–3: `[ℋ_k ⊗ F', η_s] = [F', Θ]` in `KR(C)` for `s ≥ 0`. -/
theorem KR_mk_oscCycle {Θ : 𝒮 →⋆ᵍ 𝒦[C](F')} (hΘ : Θ.IsReal) {s : ℝ} (hs : 0 ≤ s) :
    KR.mk ⟨RGHilb.of (Hk k ⊗ᴴ[C] F'), eta k Θ s, isReal_eta k hΘ s⟩ = KR.mk ⟨F', Θ, hΘ⟩ := by
  have h1 : RCycle.Equiv ⟨RGHilb.of (Hk k ⊗ᴴ[C] F'), eta k Θ s, isReal_eta k hΘ s⟩
      ⟨RGHilb.of (Hk k ⊗ᴴ[C] F'), eta k Θ 0, isReal_eta k hΘ 0⟩ :=
    (RCycle.Equiv.of_homFamily (H := RGHilb.of (Hk k ⊗ᴴ[C] F')) (etaFamily k Θ hs)
      (fun r => isReal_eta k hΘ _) (by simp [etaFamily_toFun]) (by simp [etaFamily_toFun])
      (isReal_eta k hΘ 0) (isReal_eta k hΘ s)).symm
  refine KR.mk_eq_mk.2 (h1.trans ?_)
  have h0 := eta_zero_eq_embCompacts k Θ
  refine (RCycle.EssEmb.refl ⟨F', Θ, hΘ⟩).equiv ⟨gaussIsometry k F'.toGHilb, isReal_gaussIsometry k,
    fun f => ?_⟩ |>.symm
  exact DFunLike.congr_fun h0 f

lemma starH_embL (v : Analysis.Exterior.Λ k) (ξ : L2 k) :
    starH (Analysis.OscFactor.embL v ξ) = Analysis.OscFactor.embL (conjΛ v) (star ξ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_starH (Analysis.OscFactor.embL v ξ),
    (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLpL (p := 2) (μ := volume) ξ,
    (ContinuousLinearMap.toSpanSingleton ℂ (conjΛ v)).coeFn_compLpL (p := 2) (μ := volume)
      (star ξ), Lp.coeFn_star ξ] with y h1 h2 h3 h4
  rw [h1]
  change conjΛ (((ContinuousLinearMap.toSpanSingleton ℂ v).compLpL 2 volume ξ : _ → _) y) =
    ((ContinuousLinearMap.toSpanSingleton ℂ (conjΛ v)).compLpL 2 volume (star ξ) : _ → _) y
  rw [h2, h3, h4]
  simp [ContinuousLinearMap.toSpanSingleton_apply, Exterior.conjΛ_smul]

lemma isReal_l2ExtUnitary : (l2ExtUnitary k).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom ℂ (ExtH k)) (l2ExtUnitary k).toLinearMap
    (l2ExtUnitary k).toIsometry.continuous fun ξ e => by
      change l2ExtUnitary k (HilbTensor.tmul ℂ _ _) =
        realOp (A := ℂ) (l2ExtUnitary k (HilbTensor.tmul ℂ ξ e))
      rw [l2ExtUnitary_tmul, l2ExtUnitary_tmul]
      exact (starH_embL k _ _).symm

variable (C) in
lemma isReal_bridgeUnitary (F' : RGHilb C) : (bridgeUnitary C F' k).IsReal :=
  (isReal_hilbAssoc C (L2H k) (ExtH k) F').symm.trans
    (InteriorTensor.isReal_unitaryTensor (scalarHom C F') (isReal_l2ExtUnitary k))

end Eta

/-! ### The Clifford systems and the Bott family -/

section Family

variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  [RealStructure C] (k : ℕ) {F' : RGHilb C}

lemma isAntiReal_cliffSystemOf : (cliffSystemOf k C F'.toGHilb).IsAntiReal := fun j => by
  rw [cliffSystemOf_δ, realConj_smul, realConj_cliffTensor, Complex.conj_I, neg_smul]

lemma isReal_posSystemOf : (posSystemOf k C F'.toGHilb).IsReal := fun j => by
  rw [posSystemOf_δ, ← isReal_tensorOne (B := C) (ExtH k) F']
  exact congrArg _ (isReal_cliffBottCliffSystem j)

lemma isReal_bottAlpha : (bottAlpha k C F'.toGHilb).IsReal := fun g =>
  ZeroAtInftyContinuousMap.ext fun x => by
    change (posSystemOf k C F'.toGHilb).symb (realConj g) x =
      realConj ((posSystemOf k C F'.toGHilb).symb g x)
    rw [CliffordSystem.symb_apply, CliffordSystem.symb_apply]
    exact isReal_cliffHom (isReal_posSystemOf k) x g

lemma isReal_bottBeta {Θ : 𝒮 →⋆ᵍ 𝒦[C](F')} (hΘ : Θ.IsReal) : (bottBeta k Θ).IsReal :=
  (isReal_oneTensor (B := C) (ExtH k) F').comp
    (GradedHom.IsReal.comp (show (𝒦[C](F')).incl.IsReal from fun _ => rfl) hΘ)

lemma isReal_bottFamily {Θ : 𝒮 →⋆ᵍ 𝒦[C](F')} (hΘ : Θ.IsReal) : (bottFamily k Θ).IsReal :=
  fun f => ZeroAtInftyContinuousMap.ext fun x =>
    isReal_gradedSum _ ((isReal_C0ev x).comp (isReal_bottAlpha k)) (isReal_bottBeta k hΘ) f

lemma isReal_bottLift {Θ : 𝒮 →⋆ᵍ 𝒦[C](F')} (hΘ : Θ.IsReal) : (bottLift k Θ).IsReal :=
  isReal_boundedPathOfHomFamily _ fun t =>
    (isReal_embCompacts (isReal_bridgeUnitary C k F').symm.toIsometry).comp (isReal_eta k hΘ t)

/-- **The Real Dirac–Bott identity**: `∂_δ(Ψ^Θ) = [F', Θ]` in `KR(C)`. -/
theorem rdiracClass_bottFamily {Θ : 𝒮 →⋆ᵍ 𝒦[C](F')} (hΘ : Θ.IsReal) :
    rdiracClass (isAntiReal_cliffSystemOf k) (isReal_bottFamily k hΘ) (bottFamily_mem_commutant Θ)
      (bottFamily_mem_compacts Θ) = KR.mk ⟨F', Θ, hΘ⟩ := by
  rw [rdiracClass_eq _ _ _ _ (isLift_bottLift Θ) (isReal_bottLift k hΘ) ⟨1, le_rfl⟩]
  refine (KR.mk_eq_mk.2 ((RCycle.EssEmb.refl
    ⟨RGHilb.of (Hk k ⊗ᴴ[C] F'), eta k Θ 1, isReal_eta k hΘ 1⟩).equiv
    ⟨(bridgeUnitary C F' k).symm.toIsometry, (isReal_bridgeUnitary C k F').symm.toIsometry,
      fun _ => rfl⟩)).symm.trans ?_
  exact KR_mk_oscCycle k hΘ zero_le_one

end Family

end IndexTheory.Real
