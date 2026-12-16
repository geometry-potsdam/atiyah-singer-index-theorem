/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.FourierConj
public import IndexTheory.Real.Amplification
public import IndexTheory.Real.FunctionAlgebras
public import IndexTheory.Bott.ModuleDirac

@[expose] public section

/-!
# The Real Dirac operators `f(D_t)`

Vault: `content/bott_periodicity_guide.md` ("Which conjugation does the Dirac operator need?").

* `L²(ℝᵏ)` with the pointwise conjugation `K u = ū` is a Real graded Hilbert space (trivial
  grading); hence `L²(ℝᵏ) ⊗ F` is Real for every Real module `F`.
* `realConj (X ⊗ 1) = (K X K) ⊗ 1`, and `K g(D) K = ğ(D)` (`FourierConj.star_fourierMult_star`).
* For a Clifford system with `τ δ_j τ = -δ_j` (as for `δ_j = i ĉ(e_j) ⊗ 1`),
  `τ f(D_t) τ = f̄(D_t)` (`isReal_diracCalc`), from the explicit formula
  `f(D_t) = g₀(t⁻¹D) ⊗ 1 + ∑_j (g_j(t⁻¹D) ⊗ 1)(1 ⊗ δ_j)`.
-/

noncomputable section

open MeasureTheory ComplexConjugate
open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor
open IndexTheory.Analysis.FourierMult IndexTheory.Real.FourierConj

universe u

variable {k : ℕ}

/-! ### `L²(ℝᵏ)` as a Real Hilbert space -/

/-- `u ↦ ū` as a semilinear map. -/
def starL2 : L2 k →ₗ⋆[ℂ] L2 k where
  toFun u := (star u : L2 k)
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (u + v), Lp.coeFn_add u v, Lp.coeFn_add (star u) (star v),
      Lp.coeFn_star u, Lp.coeFn_star v] with x h1 h2 h3 h4 h5
    simp only [Pi.star_apply, Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
    rw [h1, h3, h2, h4, h5, star_add]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (c • u), Lp.coeFn_smul c u, Lp.coeFn_smul (conj c) (star u),
      Lp.coeFn_star u] with x h1 h2 h3 h4
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    rw [h1, h3, h2, h4, star_mul']
    simp

lemma inner_star_L2 (u v : L2 k) : inner ℂ (star u) (star v) = conj (inner ℂ u v) := by
  rw [inner_L2_eq, inner_L2_eq, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x h1 h2
  rw [h1, h2]
  simp

/-- `L²(ℝᵏ)` with the pointwise complex conjugation. -/
instance instRealHilbertModuleL2H : RealHilbertModule ℂ (L2H k) :=
  RealHilbertModule.ofRealOp (starL2 (k := k))
    (fun u => star_star (show L2 k from u))
    (fun u a => starL2.map_smulₛₗ a (show L2 k from u))
    (fun u v => inner_star_L2 (show L2 k from u) (show L2 k from v))
    (fun _ => rfl)

lemma realOp_L2H (u : L2H k) : realOp (A := ℂ) u = star (show L2 k from u) := rfl

/-- `K X K` for a bounded operator `X` on `L²`. -/
def starConjCLM (X : L2 k →L[ℂ] L2 k) : L2 k →L[ℂ] L2 k where
  toFun u := starL2 (X (starL2 u))
  map_add' u v := by
    rw [map_add, map_add, map_add]
  map_smul' c u := by
    rw [starL2.map_smulₛₗ, map_smul, starL2.map_smulₛₗ, Complex.conj_conj]; rfl
  cont := continuous_star_L2.comp (X.continuous.comp continuous_star_L2)

lemma realConj_toAdjointable (X : L2 k →L[ℂ] L2 k) :
    realConj (ScalarHilb.toAdjointable (HilbGrading.trivial (L2 k)) X : 𝓛[ℂ](L2H k)) =
      ScalarHilb.toAdjointable _ (starConjCLM X) := Adjointable.ext fun _ => rfl

lemma starConjCLM_fourierMult (g : Rk k →ᵇ ℂ) :
    starConjCLM (fourierMult g) = fourierMult (checkConj g) :=
  ContinuousLinearMap.ext fun u => star_fourierMult_star g u

/-! ### `X ⊗ 1` and `1 ⊗ T` on `L²(ℝᵏ) ⊗ F` -/

section Tensor

variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  [RealStructure C]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule C F] [RealHilbertModule C F]

lemma realConj_ampl (X : L2 k →L[ℂ] L2 k) :
    realConj (ampl (C := C) (F := F) X) = ampl (starConjCLM X) := by
  rw [ampl, ← isReal_tensorOne (B := C) (L2H k) F, realConj_toAdjointable]; rfl

lemma ampl_neg (X : L2 k →L[ℂ] L2 k) :
    ampl (C := C) (F := F) (-X) = -ampl (C := C) (F := F) X := by
  rw [show -X = (-1 : ℂ) • X by simp, ampl_smul, neg_one_smul]

lemma realConj_idT (T : 𝓛[C](F)) : realConj (idT (k := k) T) = idT (realConj T) :=
  realConj_oneTensor (L2H k) T

end Tensor

/-! ### The symbols -/

section Symbols

variable (g : C₀(ℝ, ℂ))

lemma checkConj_rescale_evenC0 (c : ℝ) :
    checkConj (rescale c (Analysis.OscFactor.evenC0 (n := k) g).toBCF) =
      rescale c (Analysis.OscFactor.evenC0 (star g)).toBCF := by
  ext x
  simp only [checkConj_apply, rescale_apply, ZeroAtInftyContinuousMap.toBCF_apply,
    Analysis.OscFactor.evenC0_apply, smul_neg, norm_neg, Analysis.Oscillator.evenPart]
  simp only [map_add, map_div₀, map_ofNat, ZeroAtInftyContinuousMap.star_apply,
    Complex.star_def]

lemma checkConj_rescale_oddC0 (c : ℝ) (j : Fin k) :
    checkConj (rescale c (Analysis.OscFactor.oddC0 g j).toBCF) =
      -rescale c (Analysis.OscFactor.oddC0 (star g) j).toBCF := by
  ext x
  simp only [checkConj_apply, rescale_apply, ZeroAtInftyContinuousMap.toBCF_apply,
    Analysis.OscFactor.oddC0_apply, smul_neg, norm_neg, FunLike.coe_neg,
    Pi.neg_apply, Analysis.Oscillator.oddPart]
  simp only [map_mul, map_sub, map_div₀, map_ofNat, Complex.conj_ofReal, map_inv₀,
    PiLp.neg_apply, Complex.ofReal_neg, map_neg, ZeroAtInftyContinuousMap.star_apply,
    Complex.star_def]
  ring

end Symbols

/-! ### Real Clifford systems and `f(D_t)` -/

lemma fourierMult_neg (g : Rk k →ᵇ ℂ) : fourierMult (-g) = -fourierMult g := by
  rw [show -g = (-1 : ℂ) • g by simp, fourierMult_smul, neg_one_smul]

section Dirac

variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  [RealStructure C]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule C F] [RealHilbertModule C F]

/-- A Clifford system is **anti-Real** if `τ δ_j τ = -δ_j` (e.g. `δ_j = i ĉ(e_j) ⊗ 1`). -/
def _root_.IndexTheory.Bott.CliffordSystem.IsAntiReal (δ : CliffordSystem k C F) : Prop :=
  ∀ j, realConj (δ.δ j) = -δ.δ j

/-- Vault `module_dirac_operators`, item 4 (Real version): for an anti-Real Clifford system the
graded commutant `𝓛_C(F)^δ` is invariant under `T ↦ τ T τ`, so it is a Real C⋆-subalgebra. -/
theorem realConj_mem_commutant {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal) {T : 𝓛[C](F)}
    (hT : T ∈ δ.commutant) : realConj T ∈ δ.commutant := fun j => by
  have h := congrArg realConj (hT j)
  rw [realConj_mul, realConj_mul, hδ j, realConj_grading, mul_neg, neg_mul] at h
  exact neg_injective h

/-- `τ f(D_t) τ = f̄(D_t)` for an anti-Real Clifford system and `t > 0`. -/
theorem isReal_diracCalc {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal) {t : ℝ} (ht : 0 < t) :
    (δ.diracCalc t).IsReal := fun f => by
  rw [realConj_spectral, δ.diracCalc_eq ht, δ.diracCalc_eq ht, realConj_add, realConj_sum]
  congr 1
  · rw [realConj_ampl, starConjCLM_fourierMult, checkConj_rescale_evenC0]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [realConj_mul, realConj_ampl, starConjCLM_fourierMult, checkConj_rescale_oddC0,
      realConj_idT, hδ j, fourierMult_neg, ampl_neg, idT_neg, neg_mul_neg]; rfl

end Dirac

end IndexTheory.Real
