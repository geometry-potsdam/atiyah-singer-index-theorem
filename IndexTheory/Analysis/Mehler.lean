/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Analysis.FourierMultipliers
public import IndexTheory.Analysis.Hermite

@[expose] public section

/-!
# Mehler's formula

Vault: `statements/mehler_formula.md`, `proofs/mehler_formula_proof.md` (using
`statements/hermite_generating_function.md` and `statements/taylor_gaussian_integrals.md`).

* `diagOp b c`: the diagonal operator `b i ↦ c i • b i` of a bounded family `c` on a Hilbert
  basis `b` (`diagOp_apply_self`, `norm_diagOp_le`).
* `expNegSH n s = e^{-sH}`: the diagonal operator with `e^{-sH} h_α = e^{-s(2|α|+n)} h_α` on the
  Hermite basis (`expNegSH_hermiteLp`), of norm `≤ 1` for `s ≥ 0` (`norm_expNegSH_le`).
* `heatOp n b = e^{bΔ} = fourierMult (gaussianBCF n b)`, i.e. the vault's `e^{-b|D|²}` (by
  campaign design decision 3, `fourierMult g` is the vault's `g(D)`, so `gaussianBCF n b`, the
  function `ξ ↦ e^{-b|ξ|²}`, is evaluated at the vault's frequency variable). The heat-kernel
  formula is `heatOp_ae_eq` (for every `f ∈ L²`, hence for Schwartz and `L¹ ∩ L²` functions;
  `heatOp_toLp_ae_eq` is the Schwartz form).
* **Mehler's formula** `mehler`: for `s > 0`, `a = tanh s`, `b = sinh(2s)/2`,
  `e^{-sH} = M_{e^{-a|x|²/2}} e^{bΔ} M_{e^{-a|x|²/2}}`.

Here `L²(ℝⁿ) = Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))` (only a local notation).

## Proof route

As in the vault: the heat kernel formula and the Gaussian integral
`GaussianFourier.integral_cexp_neg_mul_sq_norm_add` give
`K_s G_z = e^{-ns} G_{e^{-2s} z}` for the generating functions `G_z`
(`mehler_generatingFunction`); the same holds for `e^{-sH}` by the Hermite expansion of `G_z`
(`expNegSH_generatingFunction`). Pairing the expansion of `(K_s - e^{-sH}) G_z = 0` with an
arbitrary vector gives a power series in `z ∈ ℝⁿ` vanishing identically, whose coefficients vanish
by `eq_zero_of_hasSum_monomial` (induction on `n`, from the one-variable statement
`eq_zero_of_hasSum_pow`). Hence `K_s h_α = e^{-sH} h_α` for every `α`.

## Deviations

* `n = 0` is allowed (the vault assumes `n ≥ 1`).
* `expNegSH n s` is defined for every real `s`; for `s < 0` the eigenvalues are unbounded and
  `diagOp` returns the junk value `0`. All statements assume `0 ≤ s` (resp. `0 < s`).
* `heatOp n b` is defined for every real `b`; for `b < 0` it is the identity (junk value inherited
  from the `max b 0` in `gaussianBCF`). All statements about it assume `0 < b`.
* `e^{-a|x|²/2}` is `gaussianBCF n (a / 2)` (the bounded continuous function
  `x ↦ e^{-(a/2)|x|²}` of `FourierMultipliers`).
* The heat-kernel formula is stated almost everywhere for every `f ∈ L²`
  (`heatOp_ae_eq`, which is `fourierMult_gaussian_ae_eq` of `FourierMultipliers`); this is the
  vault's `L¹ ∩ L²` clause. For Schwartz `ψ` the vault's formula holds for every `x`; here it is
  only stated almost everywhere (`heatOp_toLp_ae_eq`), since `heatOp` acts on `L²` classes. The
  everywhere version is not stated.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction
  SchwartzMap lp Nat

namespace IndexTheory.Analysis.Mehler

open IndexTheory.Analysis.FourierMult IndexTheory.Analysis.Hermite

/-- `L²(ℝⁿ)` (local notation only). -/
local notation "L²(" n ")" =>
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))

/-! ### Diagonal operators on a Hilbert basis -/

section Diagonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem memℓp_mul (c : ι → ℂ) (C : ℝ) (hc : ∀ i, ‖c i‖ ≤ C) (f : ℓ²(ι, ℂ)) :
    Memℓp (fun i ↦ c i * f i) 2 := by
  refine memℓp_gen ?_
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf ⊢
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hf.mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  gcongr
  exact hc i

theorem norm_mul_le_of_bound (c : ι → ℂ) {D : ℝ} (hD : 0 ≤ D) (hcD : ∀ i, ‖c i‖ ≤ D)
    (f : ℓ²(ι, ℂ)) (hm : Memℓp (fun i ↦ c i * f i) 2) :
    ‖(⟨fun i ↦ c i * f i, hm⟩ : ℓ²(ι, ℂ))‖ ≤ D * ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp (by positivity) ?_
  have hf := lp.norm_rpow_eq_tsum hp f
  have hs := (lp.memℓp f).summable hp
  have hs' := hm.summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf hs hs' ⊢
  change ∑' i, ‖c i * f i‖ ^ 2 ≤ (D * ‖f‖) ^ 2
  rw [mul_pow, hf, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) hs' (hs.mul_left _)
  rw [norm_mul, mul_pow]
  gcongr
  exact hcD i

/-- Coefficientwise multiplication of `ℓ²(ι)` by a family `c` bounded by `C ≥ 0`. -/
def lpMul (c : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ c i * f i, memℓp_mul c C hc f⟩
      map_add' := fun f g ↦ by
        ext i
        change c i * (f + g) i = c i * f i + c i * g i
        simp [mul_add]
      map_smul' := fun a f ↦ by
        ext i
        change c i * (a • f) i = a * (c i * f i)
        simp [mul_left_comm] }
    C (fun f ↦ norm_mul_le_of_bound c hC hc f _)

theorem lpMul_apply (c : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) (f : ℓ²(ι, ℂ))
    (i : ι) : lpMul c C hC hc f i = c i * f i :=
  rfl

theorem norm_lpMul_apply_le (c : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C)
    {D : ℝ} (hD : 0 ≤ D) (hcD : ∀ i, ‖c i‖ ≤ D) (f : ℓ²(ι, ℂ)) :
    ‖lpMul c C hC hc f‖ ≤ D * ‖f‖ :=
  norm_mul_le_of_bound c hD hcD f _

theorem lpMul_single [DecidableEq ι] (c : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C)
    (i : ι) : lpMul c C hC hc (lp.single 2 i (1 : ℂ)) = c i • lp.single 2 i (1 : ℂ) := by
  ext j
  rw [lpMul_apply, FunLike.coe_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

open scoped Classical in
/-- The diagonal operator `b i ↦ c i • b i` of a bounded family `c` on a Hilbert basis `b`
(junk value `0` if `c` is unbounded). -/
def diagOp (b : HilbertBasis ι ℂ H) (c : ι → ℂ) : H →L[ℂ] H :=
  if hc : BddAbove (Set.range fun i ↦ ‖c i‖) then
    (b.repr.symm.toContinuousLinearEquiv : ℓ²(ι, ℂ) →L[ℂ] H) ∘L
      lpMul c (⨆ i, ‖c i‖) (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun i ↦ le_ciSup hc i) ∘L
      (b.repr.toContinuousLinearEquiv : H →L[ℂ] ℓ²(ι, ℂ))
  else 0

theorem diagOp_apply_self (b : HilbertBasis ι ℂ H) {c : ι → ℂ}
    (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) (i : ι) : diagOp b c (b i) = c i • b i := by
  classical
  rw [diagOp, dite_eq_left hc]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [b.repr_self, lpMul_single, map_smul, b.repr_symm_single]

theorem norm_diagOp_le (b : HilbertBasis ι ℂ H) {c : ι → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ C) : ‖diagOp b c‖ ≤ C := by
  have hb : BddAbove (Set.range fun i ↦ ‖c i‖) := ⟨C, by rintro _ ⟨i, rfl⟩; exact hc i⟩
  rw [diagOp, dite_eq_left hb]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  calc _ ≤ C * ‖b.repr x‖ := norm_lpMul_apply_le _ _ _ _ hC hc _
    _ = C * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]

end Diagonal

/-! ### The operator `e^{-sH}` and the heat operator `e^{bΔ}` -/

variable {n : ℕ}

/-- The eigenvalue `e^{-s(2|α|+n)}` of `e^{-sH}` on the Hermite function `h_α`. -/
def oscEigen (n : ℕ) (s : ℝ) (α : Fin n → ℕ) : ℝ :=
  Real.exp (-(s * ((2 * ∑ j, α j + n : ℕ) : ℝ)))

theorem norm_oscEigen_le {s : ℝ} (hs : 0 ≤ s) (α : Fin n → ℕ) :
    ‖((oscEigen n s α : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, oscEigen, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff,
    neg_nonpos]
  exact mul_nonneg hs (Nat.cast_nonneg _)

theorem bddAbove_oscEigen {s : ℝ} (hs : 0 ≤ s) :
    BddAbove (Set.range fun α : Fin n → ℕ ↦ ‖((oscEigen n s α : ℝ) : ℂ)‖) :=
  ⟨1, by rintro _ ⟨α, rfl⟩; exact norm_oscEigen_le hs α⟩

/-- Vault `mehler_formula`: the operator `e^{-sH}` on `L²(ℝⁿ)`, diagonal on the Hermite basis
with `e^{-sH} h_α = e^{-s(2|α|+n)} h_α` (junk value `0` for `s < 0`). -/
def expNegSH (n : ℕ) (s : ℝ) : L²(n) →L[ℂ] L²(n) :=
  diagOp (hermiteBasis n) fun α ↦ ((oscEigen n s α : ℝ) : ℂ)

/-- `e^{-sH} h_α = e^{-s(2|α|+n)} h_α`. -/
theorem expNegSH_hermiteLp {s : ℝ} (hs : 0 ≤ s) (α : Fin n → ℕ) :
    expNegSH n s (hermiteLp α) = ((oscEigen n s α : ℝ) : ℂ) • hermiteLp α := by
  rw [expNegSH, ← hermiteBasis_apply, diagOp_apply_self _ (bddAbove_oscEigen hs)]

/-- `‖e^{-sH}‖ ≤ 1` for `s ≥ 0`. -/
theorem norm_expNegSH_le {s : ℝ} (hs : 0 ≤ s) : ‖expNegSH n s‖ ≤ 1 :=
  norm_diagOp_le _ zero_le_one (norm_oscEigen_le hs)

/-- Vault `mehler_formula`: the heat operator `e^{bΔ} = 𝓕* M_{e^{-b|ξ|²}} 𝓕`, i.e. the
Fourier multiplier `e^{-b|D|²}` with the vault's normalization `D = -i∂`. -/
def heatOp (n : ℕ) (b : ℝ) : L²(n) →L[ℂ] L²(n) :=
  fourierMult (gaussianBCF n b)

theorem norm_gaussianBCF_le (b : ℝ) : ‖gaussianBCF n b‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun ξ ↦ ?_
  change ‖((Real.exp (-(max b 0) * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have := mul_nonneg (le_max_right b 0) (sq_nonneg ‖ξ‖)
  linarith

theorem norm_heatOp_le (b : ℝ) : ‖heatOp n b‖ ≤ 1 :=
  (norm_fourierMult_le _).trans (norm_gaussianBCF_le b)

/-- Vault `mehler_formula`, last sentence: `e^{bΔ}` is convolution with the heat kernel
`(4πb)^{-n/2} e^{-|x|²/4b}`, almost everywhere, for every `f ∈ L²(ℝⁿ)` (in particular for
`f ∈ L¹ ∩ L²`). -/
theorem heatOp_ae_eq {b : ℝ} (hb : 0 < b) (f : L²(n)) :
    (heatOp n b f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, heatKernel n b (x - y) * f y :=
  fourierMult_gaussian_ae_eq hb f

/-- Vault `mehler_formula`, last sentence, for Schwartz functions. -/
theorem heatOp_toLp_ae_eq {b : ℝ} (hb : 0 < b) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (heatOp n b (ψ.toLp 2) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, heatKernel n b (x - y) * ψ y := by
  filter_upwards [heatOp_ae_eq hb (ψ.toLp 2)] with x hx
  rw [hx]
  refine integral_congr_ae ?_
  have hψ := ψ.coeFn_toLp two_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin n)))
  filter_upwards [hψ] with y hy
  rw [hy]

/-! ### Uniqueness of power series coefficients -/

/-- A power series in one real variable that vanishes identically has zero coefficients. -/
theorem eq_zero_of_hasSum_pow {a : ℕ → ℂ} (h : ∀ t : ℝ, HasSum (fun k ↦ (t : ℂ) ^ k * a k) 0) :
    a = 0 := by
  classical
  by_contra hne
  have hex : ∃ k, a k ≠ 0 := Function.ne_iff.1 hne
  set m := Nat.find hex with hm_def
  have hm : a m ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < m, a k = 0 := fun k hk ↦ not_not.1 (Nat.find_min hex hk)
  have hS : Summable fun k ↦ ‖a k‖ := by
    have h1 := (h 1).summable
    simp only [Complex.ofReal_one, one_pow, one_mul] at h1
    exact summable_norm_iff.2 h1
  have hSs : Summable fun k ↦ ‖a (k + (m + 1))‖ := (summable_nat_add_iff (m + 1)).2 hS
  set S := ∑' k, ‖a (k + (m + 1))‖ with hS_def
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖a m‖ ≤ t * S := by
    intro t ht0 ht1
    have h1 : HasSum (fun k ↦ (t : ℂ) ^ (k + m) * a (k + m)) 0 := by
      refine (hasSum_nat_add_iff (f := fun k ↦ (t : ℂ) ^ k * a k) m (g := 0)).2 ?_
      rw [Finset.sum_eq_zero fun k hk ↦ by rw [hlt k (Finset.mem_range.1 hk), mul_zero], add_zero]
      exact h t
    have h2 : HasSum (fun k ↦ (t : ℂ) ^ k * a (k + m)) 0 := by
      have htm : (t : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht0.ne')
      rw [← hasSum_mul_left_iff htm, mul_zero]
      convert h1 using 2 with k
      ring
    have h3 : HasSum (fun k ↦ (t : ℂ) ^ (k + 1) * a (k + 1 + m)) (-a m) := by
      refine (hasSum_nat_add_iff (f := fun k ↦ (t : ℂ) ^ k * a (k + m)) 1 (g := -a m)).2 ?_
      simpa using h2
    have h4 := h3.norm_le_of_bounded (hSs.hasSum.mul_left t) fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        show k + 1 + m = k + (m + 1) by omega]
      gcongr
      exact pow_le_of_le_one ht0.le ht1 (Nat.succ_ne_zero k)
    simpa using h4
  have hpos : 0 < ‖a m‖ := norm_pos_iff.2 hm
  have hden : 0 < ‖a m‖ + S + 1 := by linarith
  have h1 := key (‖a m‖ / (‖a m‖ + S + 1)) (by positivity)
    (by rw [div_le_one hden]; linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at h1
  nlinarith

/-- A power series in `n` real variables that vanishes identically has zero coefficients. -/
theorem eq_zero_of_hasSum_monomial {a : (Fin n → ℕ) → ℂ}
    (h : ∀ z : Fin n → ℝ, HasSum (fun α ↦ (∏ j, (z j : ℂ) ^ α j) * a α) 0) : a = 0 := by
  induction n with
  | zero =>
    funext α
    have h0 := (h 0).unique (hasSum_fintype _)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique] at h0
    change a α = 0
    convert h0.symm using 2
  | succ n ih =>
    have key : ∀ k, (fun α' : Fin n → ℕ ↦ a (Fin.cons k α')) = 0 := by
      intro k
      refine ih fun z' ↦ ?_
      have hF : ∀ t : ℝ, HasSum (fun p : ℕ × (Fin n → ℕ) ↦
          (t : ℂ) ^ p.1 * ((∏ j, (z' j : ℂ) ^ p.2 j) * a (Fin.cons p.1 p.2))) 0 := by
        intro t
        have := (Fin.consEquiv fun _ : Fin (n + 1) ↦ ℕ).hasSum_iff.2
          (h (Fin.cons t z' : Fin (n + 1) → ℝ))
        convert this using 1
        funext p
        simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        ring
      have hfib : ∀ k, Summable fun α' : Fin n → ℕ ↦
          (∏ j, (z' j : ℂ) ^ α' j) * a (Fin.cons k α') := by
        intro k
        simpa using (hF 1).summable.prod_factor k
      have hD := eq_zero_of_hasSum_pow
        (a := fun k ↦ ∑' α' : Fin n → ℕ, (∏ j, (z' j : ℂ) ^ α' j) * a (Fin.cons k α'))
        fun t ↦ (hF t).prod_fiberwise fun k ↦ (hfib k).hasSum.mul_left ((t : ℂ) ^ k)
      have hk : (∑' α' : Fin n → ℕ, (∏ j, (z' j : ℂ) ^ α' j) * a (Fin.cons k α')) = 0 :=
        congr_fun hD k
      have := (hfib k).hasSum
      rwa [hk] at this
    funext α
    have := congr_fun (key (α 0)) (Fin.tail α)
    simpa [Fin.cons_self_tail] using this

/-! ### Action on the generating functions -/

/-- The Gaussian computation of the vault proof, with `t = e^s`, `a = tanh s`,
`b = sinh(2s)/2`. -/
theorem gauss_mul_integral_heatKernel {t : ℝ} (ht : 1 < t) (x z : EuclideanSpace ℝ (Fin n)) :
    gaussianBCF n ((t ^ 2 - 1) / (t ^ 2 + 1) / 2) x *
        ∫ y, heatKernel n ((t ^ 4 - 1) / (4 * t ^ 2)) (x - y) *
          (gaussianBCF n ((t ^ 2 - 1) / (t ^ 2 + 1) / 2) y * generatingFunction z y) =
      (((t ^ n)⁻¹ : ℝ) : ℂ) * generatingFunction ((t ^ 2)⁻¹ • z) x := by
  have ht0 : 0 < t := by linarith
  have ht2 : 1 < t ^ 2 := by nlinarith
  have ht4 : 1 < t ^ 4 := by nlinarith
  have ht4' : t ^ 4 - 1 ≠ 0 := by linarith
  have ht2' : t ^ 2 + 1 ≠ 0 := by positivity
  set a : ℝ := (t ^ 2 - 1) / (t ^ 2 + 1) with ha
  set b : ℝ := (t ^ 4 - 1) / (4 * t ^ 2) with hb
  have ha0' : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have ha0 : 0 ≤ a / 2 := by linarith
  have hb0 : 0 < b := div_pos (by linarith) (by positivity)
  set A : ℝ := 1 / (4 * b) + (1 + a) / 2 with hA
  have hA0 : 0 < A := by
    have : 0 < 1 / (4 * b) := by positivity
    linarith
  have hAt : A = t ^ 4 / (t ^ 4 - 1) := by
    rw [hA, ha, hb]
    field_simp
    ring
  set B : EuclideanSpace ℝ (Fin n) := (1 / (2 * b)) • x + √2 • z with hB
  -- the integrand is a Gaussian `C e^{k} e^{-A|y|² + ⟨B, y⟩}`
  have hpt : ∀ y, heatKernel n b (x - y) * (gaussianBCF n (a / 2) y * generatingFunction z y) =
      ((((4 * Real.pi * b) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * b) - ‖z‖ ^ 2 / 2)) : ℝ) :
        ℂ) * Complex.exp (-(A : ℂ) * ‖y‖ ^ 2 + 1 * ⟪B, y⟫) := by
    intro y
    have e : Complex.exp (-(A : ℂ) * ‖y‖ ^ 2 + 1 * ⟪B, y⟫) =
        ((Real.exp (-A * ‖y‖ ^ 2 + ⟪B, y⟫) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hexp : -‖x - y‖ ^ 2 / (4 * b) + (-(a / 2) * ‖y‖ ^ 2 +
        (-(1 / 2) * ‖y‖ ^ 2 + √2 * ⟪y, z⟫ - (1 / 2) * ‖z‖ ^ 2)) =
        (-‖x‖ ^ 2 / (4 * b) - ‖z‖ ^ 2 / 2) + (-A * ‖y‖ ^ 2 + ⟪B, y⟫) := by
      rw [hB, inner_add_left, real_inner_smul_left, real_inner_smul_left, norm_sub_sq_real,
        real_inner_comm z y, hA]
      field_simp
      ring
    rw [heatKernel, gaussianBCF_apply ha0, generatingFunction_apply, e, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, hexp, Real.exp_add]
    ring
  have hint : ∫ y, heatKernel n b (x - y) * (gaussianBCF n (a / 2) y * generatingFunction z y) =
      ((((4 * Real.pi * b) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * b) - ‖z‖ ^ 2 / 2)) : ℝ) :
        ℂ) * (((Real.pi / A) ^ ((n : ℝ) / 2) * Real.exp (‖B‖ ^ 2 / (4 * A)) : ℝ) : ℂ) := by
    simp_rw [hpt]
    rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (by simpa using hA0) 1 B, finrank_euclideanSpace_fin]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    push_cast
    ring_nf
  have hπA : Real.pi / A = (4 * Real.pi * b) * (t ^ 2)⁻¹ := by
    rw [hAt, hb]
    field_simp
  have hCpow : (4 * Real.pi * b) ^ (-(n : ℝ) / 2) * (Real.pi / A) ^ ((n : ℝ) / 2) =
      (t ^ n)⁻¹ := by
    have h4 : 0 < 4 * Real.pi * b := by positivity
    rw [hπA, Real.mul_rpow h4.le (by positivity), ← mul_assoc, neg_div,
      Real.rpow_neg h4.le, inv_mul_cancel₀ (by positivity), one_mul,
      Real.inv_rpow (by positivity)]
    congr 1
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le,
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hB2 : ‖B‖ ^ 2 = (1 / (2 * b)) ^ 2 * ‖x‖ ^ 2 + 2 * ((1 / (2 * b)) * √2) * ⟪x, z⟫ +
      2 * ‖z‖ ^ 2 := by
    rw [hB, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hE : -(a / 2) * ‖x‖ ^ 2 + (-‖x‖ ^ 2 / (4 * b) - ‖z‖ ^ 2 / 2) + ‖B‖ ^ 2 / (4 * A) =
      -(1 / 2) * ‖x‖ ^ 2 + √2 * ⟪x, (t ^ 2)⁻¹ • z⟫ - (1 / 2) * ‖(t ^ 2)⁻¹ • z‖ ^ 2 := by
    rw [hB2, real_inner_smul_right, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), hAt,
      ha, hb]
    field_simp
    ring
  rw [hint, gaussianBCF_apply ha0, generatingFunction_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  calc Real.exp (-(a / 2) * ‖x‖ ^ 2) * ((4 * Real.pi * b) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (4 * b) - ‖z‖ ^ 2 / 2) *
        ((Real.pi / A) ^ ((n : ℝ) / 2) * Real.exp (‖B‖ ^ 2 / (4 * A))))
      = ((4 * Real.pi * b) ^ (-(n : ℝ) / 2) * (Real.pi / A) ^ ((n : ℝ) / 2)) *
          Real.exp (-(a / 2) * ‖x‖ ^ 2 + (-‖x‖ ^ 2 / (4 * b) - ‖z‖ ^ 2 / 2) +
            ‖B‖ ^ 2 / (4 * A)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ = _ := by rw [hCpow, hE]

/-- `K_s G_z = e^{-ns} G_{e^{-2s} z}` with `t = e^s`. -/
theorem mehlerAux_generatingFunction {t : ℝ} (ht : 1 < t) (z : EuclideanSpace ℝ (Fin n)) :
    (mulOp (gaussianBCF n ((t ^ 2 - 1) / (t ^ 2 + 1) / 2)) ∘L
        heatOp n ((t ^ 4 - 1) / (4 * t ^ 2)) ∘L
          mulOp (gaussianBCF n ((t ^ 2 - 1) / (t ^ 2 + 1) / 2)))
        ((generatingFunction z).toLp 2) =
      (((t ^ n)⁻¹ : ℝ) : ℂ) • (generatingFunction ((t ^ 2)⁻¹ • z)).toLp 2 := by
  have ht4 : 0 < (t ^ 4 - 1) / (4 * t ^ 2) := by
    have ht0 : 0 < t := by linarith
    have : 1 < t ^ 4 := one_lt_pow₀ ht (by norm_num)
    exact div_pos (by linarith) (by positivity)
  set w := gaussianBCF n ((t ^ 2 - 1) / (t ^ 2 + 1) / 2)
  set G : L²(n) := (generatingFunction z).toLp 2
  have hf : (mulOp w G : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun y ↦ w y * generatingFunction z y := by
    filter_upwards [coeFn_mulOp w G,
      (generatingFunction z).coeFn_toLp two_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin n)))]
      with y h1 h2
    rw [h1, h2]
  have hint : ∀ x, ∫ y, heatKernel n ((t ^ 4 - 1) / (4 * t ^ 2)) (x - y) * mulOp w G y =
      ∫ y, heatKernel n ((t ^ 4 - 1) / (4 * t ^ 2)) (x - y) *
        (w y * generatingFunction z y) := fun x ↦
    integral_congr_ae (by filter_upwards [hf] with y hy; rw [hy])
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp w (heatOp n ((t ^ 4 - 1) / (4 * t ^ 2)) (mulOp w G)),
    heatOp_ae_eq ht4 (mulOp w G),
    Lp.coeFn_smul (((t ^ n)⁻¹ : ℝ) : ℂ) ((generatingFunction ((t ^ 2)⁻¹ • z)).toLp 2 volume),
    (generatingFunction ((t ^ 2)⁻¹ • z)).coeFn_toLp two_ne_zero
      (volume : Measure (EuclideanSpace ℝ (Fin n)))] with x h1 h2 h3 h4
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, hint, h3,
    Pi.smul_apply, h4, smul_eq_mul]
  exact gauss_mul_integral_heatKernel ht x z

/-- Vault proof of `mehler_formula`: `M_{e^{-a|x|²/2}} e^{bΔ} M_{e^{-a|x|²/2}} G_z =
e^{-ns} G_{e^{-2s} z}`. -/
theorem mehler_generatingFunction {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin n)) :
    (mulOp (gaussianBCF n (Real.tanh s / 2)) ∘L heatOp n (Real.sinh (2 * s) / 2) ∘L
        mulOp (gaussianBCF n (Real.tanh s / 2))) ((generatingFunction z).toLp 2) =
      ((Real.exp (-(n * s)) : ℝ) : ℂ) • (generatingFunction (Real.exp (-(2 * s)) • z)).toLp 2 := by
  have ht : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs
  have hpos := Real.exp_pos s
  have h2 : Real.exp (2 * s) = Real.exp s ^ 2 := by
    rw [show 2 * s = ((2 : ℕ) : ℝ) * s by norm_num, Real.exp_natCast_mul]
  have hta : Real.tanh s = (Real.exp s ^ 2 - 1) / (Real.exp s ^ 2 + 1) := by
    have : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp
  have hsb : Real.sinh (2 * s) / 2 = (Real.exp s ^ 4 - 1) / (4 * Real.exp s ^ 2) := by
    rw [Real.sinh_eq, Real.exp_neg, h2]
    field_simp
    ring
  have hn : Real.exp (-(n * s)) = (Real.exp s ^ n)⁻¹ := by
    rw [Real.exp_neg, Real.exp_natCast_mul]
  have h2' : Real.exp (-(2 * s)) = (Real.exp s ^ 2)⁻¹ := by
    rw [Real.exp_neg, h2]
  rw [hta, hsb, hn, h2']
  exact mehlerAux_generatingFunction ht z

/-- `e^{-sH} G_z = e^{-ns} G_{e^{-2s} z}`. -/
theorem expNegSH_generatingFunction {s : ℝ} (hs : 0 ≤ s) (z : EuclideanSpace ℝ (Fin n)) :
    expNegSH n s ((generatingFunction z).toLp 2) =
      ((Real.exp (-(n * s)) : ℝ) : ℂ) • (generatingFunction (Real.exp (-(2 * s)) • z)).toLp 2 := by
  have h1 := (hasSum_generatingFunction z).mapL (expNegSH n s)
  have h2 := (hasSum_generatingFunction (Real.exp (-(2 * s)) • z)).const_smul
    ((Real.exp (-(n * s)) : ℝ) : ℂ)
  refine h1.unique ?_
  convert h2 using 1
  funext α
  rw [map_smul, expNegSH_hermiteLp hs, smul_smul, smul_smul]
  congr 1
  have hprod : ∏ j, ((Real.exp (-(2 * s)) • z) j) ^ α j =
      Real.exp (-(2 * s)) ^ (∑ j, α j) * ∏ j, z j ^ α j := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hexp : oscEigen n s α = Real.exp (-(n * s)) * Real.exp (-(2 * s)) ^ (∑ j, α j) := by
    rw [oscEigen, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod, hexp]
  push_cast
  ring

/-! ### Mehler's formula -/

/-- **Mehler's formula** (vault `mehler_formula`): for `s > 0`, with `a = tanh s` and
`b = sinh(2s)/2`, `e^{-sH} = M_{e^{-a|x|²/2}} e^{bΔ} M_{e^{-a|x|²/2}}`. -/
theorem mehler {s : ℝ} (hs : 0 < s) :
    expNegSH n s = mulOp (gaussianBCF n (Real.tanh s / 2)) ∘L
      heatOp n (Real.sinh (2 * s) / 2) ∘L mulOp (gaussianBCF n (Real.tanh s / 2)) := by
  set K := mulOp (gaussianBCF n (Real.tanh s / 2)) ∘L
      heatOp n (Real.sinh (2 * s) / 2) ∘L mulOp (gaussianBCF n (Real.tanh s / 2))
  set T := K - expNegSH n s with hT_def
  have hG : ∀ z, T ((generatingFunction z).toLp 2) = 0 := by
    intro z
    rw [hT_def, sub_apply, mehler_generatingFunction hs z,
      expNegSH_generatingFunction hs.le z, sub_self]
  -- the coefficients of the power series `z ↦ ⟪η, T G_z⟫` vanish
  have hcoeff : ∀ η : L²(n), ∀ α : Fin n → ℕ, ⟪η, T (hermiteLp α)⟫_ℂ = 0 := by
    intro η
    have h0 := eq_zero_of_hasSum_monomial (n := n)
      (a := fun α ↦ ((Real.pi ^ ((n : ℝ) / 4) / √(∏ j, ((α j)! : ℝ)) : ℝ) : ℂ) *
        ⟪η, T (hermiteLp α)⟫_ℂ) fun z ↦ ?_
    · intro α
      have := congr_fun h0 α
      simp only [Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at this
      refine this.resolve_left ?_
      have : 0 < ∏ j, ((α j)! : ℝ) := by positivity
      positivity
    · have h := ((hasSum_generatingFunction (WithLp.toLp 2 z)).mapL T).mapL (innerSL ℂ η)
      rw [hG, map_zero] at h
      convert h using 1
      funext α
      simp only [innerSL_apply_apply, map_smul]
      push_cast
      ring
  have hbasis : ∀ α, T (hermiteLp α) = 0 := fun α ↦ inner_self_eq_zero.1 (hcoeff _ α)
  have hT : T = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have := ((hermiteBasis n).hasSum_repr x).mapL T
    simp only [map_smul, hermiteBasis_apply, hbasis, smul_zero] at this
    exact this.unique hasSum_zero
  exact (sub_eq_zero.1 hT).symm

end IndexTheory.Analysis.Mehler
