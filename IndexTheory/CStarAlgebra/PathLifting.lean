/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Lifting continuous maps along surjective bounded linear maps

Vault: `statements/star_homomorphism_images_and_lifts.md`, item 3.

If `π : A → B` is a surjective bounded linear map of Banach spaces and `X` is a compact metric
space, then `C(X, A) → C(X, B)`, `g ↦ π ∘ g`, is surjective
(`ContinuousLinearMap.exists_lift_continuousMap`). For `X = [0,1]` and a surjective
⋆-homomorphism `π` this is the lifting of continuous paths.

The proof does not use the vault's argument through closed images of ⋆-homomorphisms; instead:

* by the open mapping theorem `π` has lifts with norm control, `‖a‖ ≤ C ‖π a‖`;
* a partition of unity subordinate to a cover by small balls gives, for `f ∈ C(X, B)`, some
  `g ∈ C(X, A)` with `‖f - π ∘ g‖ ≤ ‖f‖ / 2` and `‖g‖ ≤ C ‖f‖` (`exists_approx_lift`);
* the iteration of the open mapping theorem turns approximate lifts with norm control into
  lifts (`AddMonoidHom.surjective_of_approx`).

## Attribution

The proof of `AddMonoidHom.surjective_of_approx` is taken, with small changes, from the second step
of the proof of Mathlib's `ContinuousLinearMap.exists_preimage_norm_le`
(`Mathlib/Analysis/Normed/Operator/Banach.lean`, copyright (c) 2019 Sébastien Gouëzel, released
under the Apache 2.0 license).
-/

open Function Filter Topology

/-- If every `y` has an approximate preimage `x`, `‖y - f x‖ ≤ ‖y‖ / 2`, of controlled norm
`‖x‖ ≤ C ‖y‖`, then the continuous additive map `f` out of a Banach space is surjective.

This is the second step of the proof of the open mapping theorem. The proof is that of Mathlib's
`ContinuousLinearMap.exists_preimage_norm_le` (by Sébastien Gouëzel), with two changes: the
approximate preimages are a hypothesis, so that `f` need only be additive and continuous, and the
norm bound for the preimage is omitted. -/
theorem AddMonoidHom.surjective_of_approx {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] (f : E →+ F) (hf : Continuous f)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ y, ∃ x, ‖y - f x‖ ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Surjective f := by
  choose g hg using hC
  let h y := y - f (g y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := fun y => (hg y).1
  intro y
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp only [one_div, one_mul, iterate_zero_apply, pow_zero, le_rfl]
    | succ n IH =>
      rw [iterate_succ']
      apply le_trans (hle _) _
      rw [pow_succ', mul_assoc]
      gcongr
  let u n := g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := fun n ↦ by
    apply le_trans (hg _).2
    calc
      C * ‖h^[n] y‖ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
    exact Summable.mul_right _ (summable_geometric_of_lt_one (by simp) (by norm_num))
  have su : Summable u := sNu.of_norm
  have fsumeq : ∀ n : ℕ, f (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n IH => rw [Finset.sum_range_succ, f.map_add, IH, iterate_succ_apply', sub_add]
  have L₁ : Tendsto (fun n => f (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (f (tsum u))) :=
    (hf.tendsto _).comp su.hasSum.tendsto_sum_nat
  simp only [fsumeq] at L₁
  have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  exact ⟨tsum u, by simpa using tendsto_nhds_unique L₁ L₂⟩

namespace ContinuousLinearMap

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B]
  [NormedSpace ℂ B] {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Approximate lifts with norm control: if `π` has lifts with `‖a‖ ≤ C ‖π a‖`, then every
`f ∈ C(X, B)` has some `g ∈ C(X, A)` with `‖f - π ∘ g‖ ≤ ‖f‖ / 2` and `‖g‖ ≤ C ‖f‖`. -/
theorem exists_approx_lift (π : A →L[ℂ] B) (C : ℝ) (hC0 : 0 ≤ C)
    (hπ : ∀ b, ∃ a, π a = b ∧ ‖a‖ ≤ C * ‖b‖) (f : C(X, B)) :
    ∃ g : C(X, A), ‖f - π.toContinuousMap.comp g‖ ≤ 1 / 2 * ‖f‖ ∧ ‖g‖ ≤ C * ‖f‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · refine ⟨0, ?_, by simp⟩
    have : π.toContinuousMap.comp (0 : C(X, A)) = 0 := by ext t; simp
    simp [this]
  have hε : 0 < 1 / 2 * ‖f‖ := by have := norm_pos_iff.2 hf; positivity
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ hε
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun x : X => Metric.ball x δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self hδ⟩)
  choose a ha han using hπ
  let g : C(X, A) := ⟨fun t => ∑ᶠ x, ρ x t • a (f x),
    ρ.continuous_finsum_smul (fun _ _ _ => continuousAt_const)⟩
  refine ⟨g, ?_, ?_⟩
  · rw [ContinuousMap.norm_le _ hε.le]
    intro t
    have hfin : (support fun x => ρ x t • a (f x)).Finite :=
      (ρ.locallyFinite.point_finite t).subset fun x hx hx0 =>
        hx (by simp only; rw [show ρ x t = 0 from hx0, zero_smul])
    have hπg : π (g t) = ∑ᶠ x, ρ x t • f x := by
      change (π.restrictScalars ℝ) (∑ᶠ x, ρ x t • a (f x)) = _
      rw [map_finsum _ hfin]
      exact finsum_congr fun x => by rw [map_smul]; congr 1; exact ha (f x)
    have hmem : ∑ᶠ x, ρ x t • f x ∈ Metric.closedBall (f t) (1 / 2 * ‖f‖) :=
      ρ.finsum_smul_mem_convex (g := fun x _ => f x) (Set.mem_univ t) (fun x hx => by
        have ht : t ∈ Metric.ball x δ := hρ x (subset_tsupport _ hx)
        exact Metric.mem_closedBall.2 (hfδ (Metric.mem_ball'.1 ht)).le)
        (convex_closedBall _ _)
    change ‖f t - π (g t)‖ ≤ _
    rw [hπg, ← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.1 hmem
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hmem : g t ∈ Metric.closedBall (0 : A) (C * ‖f‖) :=
      ρ.finsum_smul_mem_convex (g := fun x _ => a (f x)) (Set.mem_univ t) (fun x _ => by
        rw [mem_closedBall_zero_iff]
        exact (han _).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) hC0))
        (convex_closedBall _ _)
    exact mem_closedBall_zero_iff.1 hmem

/-- Vault `star_homomorphism_images_and_lifts`, item 3: a surjective bounded linear map
`π : A → B` of Banach spaces lifts continuous maps from a compact metric space. -/
theorem exists_lift_continuousMap [CompleteSpace A] [CompleteSpace B] (π : A →L[ℂ] B)
    (hπ : Surjective π) (f : C(X, B)) : ∃ g : C(X, A), ∀ t, π (g t) = f t := by
  obtain ⟨C, hC0, hC⟩ := π.exists_preimage_norm_le hπ
  let P : C(X, A) →+ C(X, B) :=
    { toFun := fun g => π.toContinuousMap.comp g
      map_zero' := by ext t; simp
      map_add' := fun g g' => by ext t; simp }
  obtain ⟨g, hg⟩ := P.surjective_of_approx (ContinuousMap.continuous_postcomp _) C hC0.le
    (fun f => π.exists_approx_lift C hC0.le hC f) f
  exact ⟨g, fun t => congrArg (fun k => k t) hg⟩

end ContinuousLinearMap
