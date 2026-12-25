/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.QuasiCayleyLifting
public import IndexTheory.KTheory.ShortExact
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Lifting paths of homomorphisms out of the spectral algebra

Vault: `statements/spectral_homomorphism_path_lifting.md`, adapted from Proposition 3.4 of Datta,
*The spectral model of (Real) K-theory*, [arXiv:2410.21606v1](https://arxiv.org/abs/2410.21606v1).

`exists_lift_path_hom`: a pointwise continuous path `(ψ_s)` of graded ⋆-homomorphisms
`𝒮 → D'` lifts along a surjective graded ⋆-homomorphism `Q : D → D'`, with prescribed lift
`φ` of `ψ_0`.

The proof passes to quasi-Cayley elements (`QuasiCayley.lean`): `(ψ_s)` is the path
`r' = (ψ_s(κ - 1))_s` of quasi-Cayley elements of `D'`, an element of `D'[0,1]`. The rescaled
paths `r'_c(t) = r'(c t)` connect the constant path `r'_0 = Q(φ(κ - 1))` to `r'_1 = r'`, and for
`c = i/N` consecutive ones are uniformly close. Starting from the constant path `φ(κ - 1)`,
the lifting step `exists_isQuasiCayley_lift`, applied to `Q[0,1] : D[0,1] → D'[0,1]` with the
evaluations at `0` as base point, lifts `r'_{i/N}` inductively to quasi-Cayley elements of
`D[0,1]` with value `φ(κ - 1)` at `0`. (The vault instead lifts on the subintervals and
restores unitarity by a polar decomposition.) The induction is `exists_quasiCayley_path_lift`,
stated for any pointwise property of the lift that the lifting step maintains.

## Relation to the source

Datta's Proposition 3.4 asserts that `Hom(𝒮, A) → Hom(𝒮, B)` is a Serre fibration for a surjection
`A → B`. Its proof passes to Cayley elements (Lemma 3.1 there), subdivides `[0,1]` and lifts
inductively; this strategy is used here. Only the lifting of a single path with prescribed
starting point is proved here, and the lifting step is different: it uses neither the
Bartle–Graves selection theorem nor the retraction of the invertible elements onto the unitaries.

Plain version only.
-/

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {D D' : Type u} [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D']
  [Grading D']

/-- A path of quasi-Cayley elements is a quasi-Cayley element of the path algebra. -/
lemma isQuasiCayley_path {F : C(unitInterval, D)} (h : ∀ t, IsQuasiCayley (F t)) :
    IsQuasiCayley F :=
  ⟨ContinuousMap.ext fun t => (h t).star_mul, ContinuousMap.ext fun t => (h t).mul_star,
    ContinuousMap.ext fun t => (h t).grading_eq⟩

/-! ### Rescaling paths -/

/-- `t ↦ c t`, cut off to `[0,1]`. -/
def scalePath (c : ℝ) : C(unitInterval, unitInterval) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (c * t),
    continuous_projIcc.comp (continuous_const.mul continuous_subtypeVal)⟩

lemma scalePath_apply_zero (c : ℝ) : scalePath c 0 = 0 :=
  Subtype.ext (by simp [scalePath])

lemma scalePath_zero (t : unitInterval) : scalePath 0 t = 0 :=
  Subtype.ext (by simp [scalePath])

lemma scalePath_one (t : unitInterval) : scalePath 1 t = t := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one (1 * (t : ℝ)) = t
  rw [one_mul, Set.projIcc_val]

lemma dist_scalePath_le (c c' : ℝ) (t : unitInterval) :
    dist (scalePath c t) (scalePath c' t) ≤ |c - c'| := by
  rw [Subtype.dist_eq, Real.dist_eq]
  refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans ?_
  rw [← sub_mul, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_of_nonneg t.2.1]
  exact t.2.2

/-! ### Self-adjoint lifts of paths -/

/-- A self-adjoint path in `D'` starting at `0` lifts to a self-adjoint path in `D` starting at
`0`. -/
lemma exists_selfAdjoint_path_lift (Q : D →⋆ᵍ D') (hQ : Function.Surjective Q)
    (k : C(unitInterval, D')) (hk : IsSelfAdjoint k) (hk0 : ev 0 k = 0) :
    ∃ k₀ : C(unitInterval, D), IsSelfAdjoint k₀ ∧ IntervalAlgebra.map Q k₀ = k ∧
      ev 0 k₀ = 0 := by
  obtain ⟨g, hg⟩ := exists_lift_path hQ k
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : C(unitInterval, D), ∀ t, g₁ t = g t - g 0 :=
    ⟨g - ContinuousMap.const _ (g 0), fun _ => rfl⟩
  have hg₁t : ∀ t, Q (g₁ t) = k t := fun t => by
    rw [hg₁, map_sub, hg, hg, show k 0 = 0 from hk0, sub_zero]
  refine ⟨(2⁻¹ : ℂ) • (g₁ + star g₁), ?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm]
    congr 1
    rw [Complex.star_def, map_inv₀, map_ofNat]
  · ext t
    change Q ((2⁻¹ : ℂ) • (g₁ t + star (g₁ t))) = k t
    have hkt : star (k t) = k t := congrArg (fun f : C(unitInterval, D') => f t) hk.star_eq
    rw [map_smul, map_add, map_star, hg₁t, hkt, ← two_smul ℂ (k t), inv_smul_smul₀ two_ne_zero]
  · change (2⁻¹ : ℂ) • (g₁ 0 + star (g₁ 0)) = 0
    rw [hg₁, sub_self, star_zero, add_zero, smul_zero]

/-! ### Path lifting -/

/-- The inductive lifting of quasi-Cayley paths behind `exists_lift_path_hom`, for an arbitrary
pointwise property `p` of the lift that the lifting step can maintain. Let `(ψ_s)` be a
pointwise continuous family `𝒮 → D'` and `φ : 𝒮 → D` with `Q ∘ φ = ψ_0`, with `p (φ(κ - 1))`
and `p' (ψ_s(κ - 1))`. If every quasi-Cayley path `R` in `D[0,1]` with `p` pointwise lifts every
nearby quasi-Cayley path `R'` in `D'[0,1]` with `p'` pointwise and the same value at `0` to a
quasi-Cayley path with `p` pointwise and the value of `R` at `0` (the lifting step), then the
path `s ↦ ψ_s(κ - 1)` lifts to a path of quasi-Cayley elements with `p`, starting at
`φ(κ - 1)`. With `p = p' = True`, the step is `exists_isQuasiCayley_lift`. -/
theorem exists_quasiCayley_path_lift (Q : D →⋆ᵍ D') (ψ : unitInterval → 𝒮 →⋆ᵍ D')
    (hψ : ∀ f, Continuous fun s => ψ s f) (φ : 𝒮 →⋆ᵍ D) (h0 : Q.comp φ = ψ 0)
    (p : D → Prop) (p' : D' → Prop) (hp0 : p (φ cayley)) (hp' : ∀ s, p' (ψ s cayley))
    (step : ∀ R : C(unitInterval, D), IsQuasiCayley R → (∀ t, p (R t)) →
      ∀ R' : C(unitInterval, D'), IsQuasiCayley R' → (∀ t, p' (R' t)) →
      ‖R' - IntervalAlgebra.map Q R‖ < 2 / 3 → ev 0 R' = ev 0 (IntervalAlgebra.map Q R) →
      ∃ R₁ : C(unitInterval, D), IsQuasiCayley R₁ ∧ (∀ t, p (R₁ t)) ∧
        IntervalAlgebra.map Q R₁ = R' ∧ ev 0 R₁ = ev 0 R) :
    ∃ R : C(unitInterval, D), (∀ s, IsQuasiCayley (R s)) ∧ (∀ s, p (R s)) ∧
      (∀ s, Q (R s) = ψ s cayley) ∧ R 0 = φ cayley := by
  -- the path `r'` of quasi-Cayley elements of `(ψ_s)`
  obtain ⟨r', hr'_def⟩ : ∃ r' : C(unitInterval, D'), ∀ s, r' s = ψ s cayley :=
    ⟨⟨fun s => ψ s cayley, hψ cayley⟩, fun _ => rfl⟩
  have hr' : ∀ s, IsQuasiCayley (r' s) := fun s => by
    rw [hr'_def]; exact isQuasiCayley_cayley.map (ψ s)
  have hr'0 : r' 0 = Q (φ cayley) := by rw [hr'_def, ← h0]; rfl
  -- uniform continuity of `r'`
  obtain ⟨δ, hδ, hδr⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous r'.continuous) (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  -- lift the rescaled paths `r'(c t)` for `c = i/(n+1)` inductively
  have key : ∀ i : ℕ, ∃ R : C(unitInterval, D), IsQuasiCayley R ∧ (∀ t, p (R t)) ∧
      IntervalAlgebra.map Q R = r'.comp (scalePath ((i : ℝ) / ((n : ℝ) + 1))) ∧
      R 0 = φ cayley := by
    intro i
    induction i with
    | zero =>
      refine ⟨ContinuousMap.const _ (φ cayley),
        isQuasiCayley_path fun t => isQuasiCayley_cayley.map φ, fun _ => hp0, ?_, rfl⟩
      ext t
      change Q (φ cayley) = r' (scalePath (((0 : ℕ) : ℝ) / ((n : ℝ) + 1)) t)
      rw [Nat.cast_zero, zero_div, scalePath_zero, hr'0]
    | succ i ih =>
      obtain ⟨R, hR, hpR, hQR, hR0⟩ := ih
      have hR' : IsQuasiCayley (r'.comp (scalePath (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)))) :=
        isQuasiCayley_path fun t => hr' _
      have hpR' : ∀ t, p' (r'.comp (scalePath (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))) t) :=
        fun t => by change p' (r' _); rw [hr'_def]; exact hp' _
      have hnorm : ‖r'.comp (scalePath (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)))
          - IntervalAlgebra.map Q R‖ < 2 / 3 := by
        rw [hQR]
        refine lt_of_le_of_lt
          ((ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 fun t => ?_)
          (by norm_num)
        change ‖r' (scalePath (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) t)
          - r' (scalePath ((i : ℝ) / ((n : ℝ) + 1)) t)‖ ≤ 1 / 2
        rw [← dist_eq_norm]
        refine (hδr (lt_of_le_of_lt (dist_scalePath_le _ _ t) ?_)).le
        have h1 : ((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) - (i : ℝ) / ((n : ℝ) + 1)
            = 1 / ((n : ℝ) + 1) := by push_cast; ring
        rw [h1, abs_of_pos (by positivity)]
        exact hn
      have he : ev 0 (r'.comp (scalePath (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))))
          = ev 0 (IntervalAlgebra.map Q R) := by
        rw [hQR]
        change r' (scalePath _ 0) = r' (scalePath _ 0)
        rw [scalePath_apply_zero, scalePath_apply_zero]
      obtain ⟨R₁, hR₁, hpR₁, hQR₁, heR₁⟩ := step R hR hpR _ hR' hpR' hnorm he
      exact ⟨R₁, hR₁, hpR₁, hQR₁, (heR₁ : R₁ 0 = R 0).trans hR0⟩
  obtain ⟨R, hR, hpR, hQR, hR0⟩ := key (n + 1)
  refine ⟨R, fun s => hR.map (ev s), hpR, fun s => ?_, hR0⟩
  have h1 : ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)
  have h2 : IntervalAlgebra.map Q R s
      = r' (scalePath (((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) s) :=
    congrArg (fun F : C(unitInterval, D') => F s) hQR
  rw [h1, scalePath_one, hr'_def] at h2
  exact h2

/-- The family of homomorphisms `s ↦ φ_{R(s)}` of a path of quasi-Cayley elements lifting
`s ↦ ψ_s(κ - 1)` lifts `(ψ_s)`. -/
lemma homOfQuasiCayley_path_spec (Q : D →⋆ᵍ D') (ψ : unitInterval → 𝒮 →⋆ᵍ D') (φ : 𝒮 →⋆ᵍ D)
    (R : C(unitInterval, D)) (hR : ∀ s, IsQuasiCayley (R s))
    (hQR : ∀ s, Q (R s) = ψ s cayley) (hR0 : R 0 = φ cayley) :
    (∀ f, Continuous fun s => homOfQuasiCayley (R s) (hR s) f) ∧
      homOfQuasiCayley (R 0) (hR 0) = φ ∧
      ∀ s, Q.comp (homOfQuasiCayley (R s) (hR s)) = ψ s := by
  refine ⟨fun f => continuous_homOfQuasiCayley (fun s => R s) hR R.continuous f, ?_, fun s => ?_⟩
  · exact (homOfQuasiCayley_congr hR0 _ _).trans (homOfQuasiCayley_map_cayley φ)
  · rw [comp_homOfQuasiCayley]
    exact (homOfQuasiCayley_congr (hQR s) _ _).trans (homOfQuasiCayley_map_cayley (ψ s))

/-- Vault `spectral_homomorphism_path_lifting`: let `Q : D → D'` be a surjective graded
⋆-homomorphism, `(ψ_s)_{s ∈ [0,1]}` a pointwise norm-continuous family of graded
⋆-homomorphisms `𝒮 → D'`, and `φ : 𝒮 → D` a graded ⋆-homomorphism with `Q ∘ φ = ψ_0`. Then there
is a pointwise norm-continuous family `(φ_s)` of graded ⋆-homomorphisms `𝒮 → D` with `φ_0 = φ`
and `Q ∘ φ_s = ψ_s` for all `s`. -/
theorem exists_lift_path_hom (Q : D →⋆ᵍ D') (hQ : Function.Surjective Q)
    (ψ : unitInterval → 𝒮 →⋆ᵍ D') (hψ : ∀ f, Continuous fun s => ψ s f) (φ : 𝒮 →⋆ᵍ D)
    (h0 : Q.comp φ = ψ 0) :
    ∃ Φ : unitInterval → 𝒮 →⋆ᵍ D, (∀ f, Continuous fun s => Φ s f) ∧ Φ 0 = φ ∧
      ∀ s, Q.comp (Φ s) = ψ s := by
  obtain ⟨R, hR, -, hQR, hR0⟩ := exists_quasiCayley_path_lift Q ψ hψ φ h0 (fun _ => True)
    (fun _ => True) trivial (fun _ => trivial) fun R hR _ R' hR' _ hnorm he => by
      obtain ⟨R₁, hR₁, hQR₁, heR₁⟩ := exists_isQuasiCayley_lift (IntervalAlgebra.map Q)
        (ev 0) (ev 0) (fun k hk hk0 => exists_selfAdjoint_path_lift Q hQ k hk hk0) hR hR' hnorm he
      exact ⟨R₁, hR₁, fun _ => trivial, hQR₁, heR₁⟩
  exact ⟨fun s => homOfQuasiCayley (R s) (hR s), homOfQuasiCayley_path_spec Q ψ φ R hR hQR hR0⟩

end IndexTheory.KTheory

end
