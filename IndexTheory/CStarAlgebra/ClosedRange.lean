/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.PathLifting
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

/-!
# ⋆-homomorphisms of C⋆-algebras have closed range

Vault: `statements/star_homomorphism_images_and_lifts.md` (items 1 and 2).

* `NonUnitalStarAlgHom.exists_lift_norm_le`: every value `φ(x)` of a ⋆-homomorphism has a
  preimage `x'` with `‖x'‖ ≤ 2 ‖φ(x)‖`. For self-adjoint `x` cut `x` off by functional calculus
  at height `‖φ(x)‖`; this does not change `φ(x)`. (The sharp constant `1` needs quotient
  C⋆-algebras, which are not used here.)
* `NonUnitalStarAlgHom.surjective_of_denseRange`: a ⋆-homomorphism with dense range is
  surjective.
-/

open Complex

namespace NonUnitalStarAlgHom

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']

lemma continuous_of_cstar' (φ : D →⋆ₙₐ[ℂ] D') : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ x

/-- A self-adjoint element can be replaced, without changing its image under `φ`, by a
self-adjoint element of norm at most `‖φ(a)‖`. -/
lemma exists_selfAdjoint_lift (φ : D →⋆ₙₐ[ℂ] D') {a : D} (ha : IsSelfAdjoint a) :
    ∃ a' : D, φ a' = φ a ∧ ‖a'‖ ≤ ‖φ a‖ := by
  have hc : 0 ≤ ‖φ a‖ := norm_nonneg _
  let g : ℝ → ℝ := fun t => max (-‖φ a‖) (min ‖φ a‖ t)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by
    change max (-‖φ a‖) (min ‖φ a‖ 0) = 0
    rw [min_eq_right hc, max_eq_right (by linarith)]
  have hφa : IsSelfAdjoint (φ a) := ha.map φ
  refine ⟨cfcₙ g a, ?_, ?_⟩
  · rw [φ.map_cfcₙ g a hg.continuousOn hg0 φ.continuous_of_cstar' ha hφa]
    refine (cfcₙ_congr fun t ht => ?_).trans (cfcₙ_id ℝ (φ a))
    have h := quasispectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, abs_le] at h
    change max (-‖φ a‖) (min ‖φ a‖ t) = t
    rw [min_eq_right h.2, max_eq_right h.1]
  · refine norm_cfcₙ_le fun t _ => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Vault `star_homomorphism_images_and_lifts`: norm-controlled lifts. Every `φ(x)` has a
preimage of norm at most `2 ‖φ(x)‖`. -/
lemma exists_lift_norm_le (φ : D →⋆ₙₐ[ℂ] D') (x : D) :
    ∃ x' : D, φ x' = φ x ∧ ‖x'‖ ≤ 2 * ‖φ x‖ := by
  -- real and imaginary parts
  set h : D := (2⁻¹ : ℂ) • (x + star x) with hh
  set k : D := (-I * 2⁻¹ : ℂ) • (x - star x) with hk
  have hsa : IsSelfAdjoint h := by
    change star h = h
    rw [hh, star_smul, star_add, star_star, add_comm]
    simp
  have ksa : IsSelfAdjoint k := by
    change star k = k
    rw [hk, star_smul, star_sub, star_star]
    simp only [star_mul', star_neg, Complex.star_def, conj_I, map_inv₀, map_ofNat, neg_neg]
    module
  have hx : x = h + I • k := by
    have hI : I * (-I * 2⁻¹) = (2⁻¹ : ℂ) := by rw [← mul_assoc, mul_neg, I_mul_I]; ring
    rw [hh, hk, smul_smul, hI]
    module
  have hφh : ‖φ h‖ ≤ ‖φ x‖ := by
    rw [hh, map_smul, map_add, map_star, norm_smul]
    calc ‖(2⁻¹ : ℂ)‖ * ‖φ x + star (φ x)‖ ≤ ‖(2⁻¹ : ℂ)‖ * (‖φ x‖ + ‖star (φ x)‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖φ x‖ := by rw [norm_star]; simp; ring
  have hφk : ‖φ k‖ ≤ ‖φ x‖ := by
    rw [hk, map_smul, map_sub, map_star, norm_smul]
    calc ‖(-I * 2⁻¹ : ℂ)‖ * ‖φ x - star (φ x)‖ ≤ ‖(-I * 2⁻¹ : ℂ)‖ * (‖φ x‖ + ‖star (φ x)‖) := by
          gcongr; exact norm_sub_le _ _
      _ = ‖φ x‖ := by rw [norm_star]; simp; ring
  obtain ⟨h', hh', hh'n⟩ := φ.exists_selfAdjoint_lift hsa
  obtain ⟨k', hk', hk'n⟩ := φ.exists_selfAdjoint_lift ksa
  refine ⟨h' + I • k', ?_, ?_⟩
  · rw [map_add, map_smul, hh', hk', ← map_smul, ← map_add, ← hx]
  · calc ‖h' + I • k'‖ ≤ ‖h'‖ + ‖I • k'‖ := norm_add_le _ _
      _ = ‖h'‖ + ‖k'‖ := by rw [norm_smul, norm_I, one_mul]
      _ ≤ 2 * ‖φ x‖ := by linarith

/-- A ⋆-homomorphism of C⋆-algebras with dense range is surjective (its range is closed). -/
theorem surjective_of_denseRange (φ : D →⋆ₙₐ[ℂ] D') (h : DenseRange φ) :
    Function.Surjective φ := by
  refine AddMonoidHom.surjective_of_approx (φ : D →+ D') φ.continuous_of_cstar' (5 / 2)
    (by norm_num) fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp, by simp⟩
  have hpos : 0 < ‖y‖ / 4 := by have := norm_pos_iff.2 hy; positivity
  obtain ⟨x, hx⟩ := Metric.mem_closure_range_iff.1 (h y) (‖y‖ / 4) hpos
  rw [dist_eq_norm] at hx
  obtain ⟨x', hx', hx'n⟩ := φ.exists_lift_norm_le x
  refine ⟨x', ?_, ?_⟩
  · change ‖y - φ x'‖ ≤ 1 / 2 * ‖y‖
    rw [hx']
    linarith
  · have h1 : ‖φ x‖ ≤ ‖y‖ + ‖y‖ / 4 := by
      calc ‖φ x‖ = ‖y - (y - φ x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - φ x‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ‖y‖ / 4 := by linarith
    linarith

end NonUnitalStarAlgHom
