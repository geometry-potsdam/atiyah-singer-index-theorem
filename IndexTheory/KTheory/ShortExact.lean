/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Suspension
public import IndexTheory.CStarAlgebra.PathLifting
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

/-!
# Short exact sequences of graded C⋆-algebras

Vault: `definitions/graded_short_exact_sequence.md`, `statements/path_algebra_functoriality.md`
(items 3, 4).

Following Mathlib's `CategoryTheory.ShortComplex.ShortExact`, a short exact sequence
`0 → J → A → B → 0` is not bundled: it is the property `ShortExact ι π` of a composable pair of
graded ⋆-homomorphisms `ι : J → A`, `π : A → B`, and exactness is Mathlib's `Function.Exact`.
A morphism of short exact sequences is a triple `(α_J, α_A, α_B)` with
`α_A ∘ ι = ι' ∘ α_J` and `α_B ∘ π = π' ∘ α_A`; these two equations are passed as hypotheses.

* `ShortExact ι π`: `ι` is injective, `π` is surjective and `ι(J) = ker π`.
* `exists_lift_path`: a surjective graded ⋆-homomorphism lifts continuous paths (vault
  `star_homomorphism_images_and_lifts`, item 3), and `exists_lift_path_endpoints`
  (vault `path_algebra_functoriality`, item 3), with prescribed endpoints.
* `ShortExact.suspension`, `ShortExact.iterSuspension`: `0 → SⁿJ → SⁿA → SⁿB → 0` is short
  exact (vault `path_algebra_functoriality`, item 4).

Plain version only.
-/

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {J A B : Type u}
  [NonUnitalCStarAlgebra J] [Grading J] [NonUnitalCStarAlgebra A] [Grading A]
  [NonUnitalCStarAlgebra B] [Grading B]

/-- `0 → J --ι--> A --π--> B → 0` is a **short exact sequence of graded C⋆-algebras** (vault
`graded_short_exact_sequence`): `ι` is injective, `π` is surjective and `ι(J) = ker π`. -/
structure ShortExact (ι : J →⋆ᵍ A) (π : A →⋆ᵍ B) : Prop where
  injective : Function.Injective ι
  surjective : Function.Surjective π
  exact : Function.Exact ι π

namespace ShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B}

lemma apply_apply (h : ShortExact ι π) (x : J) : π (ι x) = 0 := h.exact.apply_apply_eq_zero x

lemma comp_eq_zero (h : ShortExact ι π) : π.comp ι = 0 := GradedHom.ext h.apply_apply

/-- An element of `ker π` comes from `J`. -/
lemma exists_of_apply_eq_zero (h : ShortExact ι π) {a : A} (ha : π a = 0) : ∃ x, ι x = a :=
  (h.exact a).1 ha

end ShortExact

/-! ### The kernel of a graded ⋆-homomorphism -/

/-- The kernel `ker π`, a closed graded ideal of `A`, as a graded C⋆-algebra (vault
`half_exactness_of_spectral_k_theory_proof`, Step 1). -/
abbrev Kernel (π : A →⋆ᵍ B) : Type u := (GradedSubalgebra.equalizer π 0).Carrier

/-- The inclusion `ι' : ker π → A`. -/
abbrev Kernel.incl (π : A →⋆ᵍ B) : Kernel π →⋆ᵍ A := (GradedSubalgebra.equalizer π 0).incl

/-! ### Lifting paths -/

/-- Vault `star_homomorphism_images_and_lifts`, item 3: a surjective ⋆-homomorphism
`π : A → B` lifts continuous paths, i.e. `π[0,1] : A[0,1] → B[0,1]` is surjective. This is
`ContinuousLinearMap.exists_lift_continuousMap` (open mapping theorem and a partition of
unity). -/
theorem exists_lift_path {π : A →⋆ᵍ B} (hπ : Function.Surjective π) (f : C(unitInterval, B)) :
    ∃ g : C(unitInterval, A), ∀ t, π (g t) = f t :=
  ContinuousLinearMap.exists_lift_continuousMap
    ({ toFun := π, map_add' := map_add π, map_smul' := map_smul π, cont := π.continuous } :
      A →L[ℂ] B) hπ f

/-- Vault `path_algebra_functoriality`, item 3: lifting paths along a surjective graded
⋆-homomorphism with prescribed endpoints. -/
theorem exists_lift_path_endpoints {π : A →⋆ᵍ B} (hπ : Function.Surjective π)
    (f : C(unitInterval, B)) (a₀ a₁ : A) (h₀ : π a₀ = f 0) (h₁ : π a₁ = f 1) :
    ∃ g : C(unitInterval, A), (∀ t, π (g t) = f t) ∧ g 0 = a₀ ∧ g 1 = a₁ := by
  obtain ⟨g', hg'⟩ := exists_lift_path hπ f
  refine ⟨⟨fun t => g' t + ((1 - (t : ℝ) : ℝ) : ℂ) • (a₀ - g' 0) + ((t : ℝ) : ℂ) • (a₁ - g' 1),
    by fun_prop⟩, fun t => ?_, ?_, ?_⟩
  · change π (g' t + ((1 - (t : ℝ) : ℝ) : ℂ) • (a₀ - g' 0) + ((t : ℝ) : ℂ) • (a₁ - g' 1)) = f t
    rw [map_add, map_add, map_smul, map_smul, map_sub, map_sub, hg', hg', hg', h₀, h₁]
    simp
  · change g' 0 + ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) • (a₀ - g' 0)
      + (((0 : unitInterval) : ℝ) : ℂ) • (a₁ - g' 1) = a₀
    simp
  · change g' 1 + ((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) • (a₀ - g' 0)
      + (((1 : unitInterval) : ℝ) : ℂ) • (a₁ - g' 1) = a₁
    simp

/-! ### Suspensions of short exact sequences -/

namespace ShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B}

/-- Vault `path_algebra_functoriality`, item 4: if `0 → J → A → B → 0` is short exact, then so is
`0 → SJ → SA → SB → 0`. -/
theorem suspension (h : ShortExact ι π) : ShortExact (Suspension.map ι) (Suspension.map π) where
  injective f g hfg := Suspension.ext fun t => h.injective (congrArg (fun k => k t) hfg)
  surjective f := by
    obtain ⟨g, hg, hg₀, hg₁⟩ := exists_lift_path_endpoints h.surjective
      ((suspensionSubalgebra B).incl f) 0 0 (by rw [map_zero]; exact (Suspension.apply_zero f).symm)
      (by rw [map_zero]; exact (Suspension.apply_one f).symm)
    exact ⟨Suspension.of g hg₀ hg₁, Suspension.ext hg⟩
  exact g := by
    constructor
    · intro hg
      have hker : ∀ t, π (g t) = 0 := fun t => congrArg (fun k => k t) hg
      choose k hk using fun t => h.exists_of_apply_eq_zero (hker t)
      have hcont : Continuous k := by
        rw [(ι.isometry h.injective).isEmbedding.isInducing.continuous_iff]
        exact ((suspensionSubalgebra A).continuous_coe g).congr fun t => (hk t).symm
      have hzero : ∀ t, g t = 0 → k t = 0 := fun t ht =>
        h.injective (by rw [hk, ht, map_zero])
      exact ⟨Suspension.of ⟨k, hcont⟩ (hzero 0 (Suspension.apply_zero g))
        (hzero 1 (Suspension.apply_one g)), Suspension.ext hk⟩
    · rintro ⟨f, rfl⟩
      exact Suspension.ext fun t => h.apply_apply (f t)

end ShortExact

section Iter

variable {J A B : Type u}
  [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J] [Grading J]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B}

/-- Vault `path_algebra_functoriality`, item 4: if `0 → J → A → B → 0` is short exact, then so is
`0 → SⁿJ → SⁿA → SⁿB → 0` for every `n`. -/
theorem ShortExact.iterSuspension (h : ShortExact ι π) :
    ∀ n : ℕ, ShortExact (Suspension.iterMap ι n) (Suspension.iterMap π n)
  | 0 => h
  | n + 1 => (h.iterSuspension n).suspension

end Iter

end IndexTheory.KTheory

end
