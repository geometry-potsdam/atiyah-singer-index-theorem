/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.KGroup
public import IndexTheory.KTheory.Comultiplication
public import IndexTheory.KTheory.QuasiCayley
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas

@[expose] public section

/-!
# The asymptotic algebra and asymptotic morphisms

Vault: `definitions/asymptotic_algebra.md`, `statements/asymptotic_quotient_norm.md`,
`statements/cayley_lift_theorem.md`, `definitions/cayley_class.md`.

**Status.** All definitions and proofs in this file are complete (no `sorry`).

## Design

* `T = [1, ∞)` is `Ray`, and `C_b(T, D)` is Mathlib's `Ray →ᵇ D`.
* The asymptotic algebra `𝔄 D = C_b(T, D) / C_0(T, D)` is *not* built as a quotient by an ideal.
  It is the `SeparationQuotient` of `C_b(T, D)` with the seminorm `‖f‖ = limsup_t ‖f t‖`
  (`AsympFun D`). Two functions are identified iff `‖f t - g t‖ → 0`, which is the same
  equivalence relation, and vault `asymptotic_quotient_norm` holds by definition. The C⋆-identity
  is `limsup ‖f⋆ f‖ = (limsup ‖f‖)²`; no approximate units are needed. Mathlib provides the ring,
  module, norm and completeness of a separation quotient.
* An **asymptotic morphism** `A ⇝ D` is a graded ⋆-homomorphism `A →⋆ᵍ 𝔄 D` (this is the route
  of the vault: lifts inside `𝔄 D` replace asymptotic families). A Connes–Higson family
  `(φ_t)_{t ≥ 1}` is a constructor (`AsymptoticFamily.toHom`), and so is an honest continuous
  family of graded ⋆-homomorphisms (`AsymptoticAlgebra.ofHomFamily`).
* A **lift** of `χ : 𝒮 → 𝔄 D` is a graded ⋆-homomorphism `χ̃ : 𝒮 → C_b(T, D)` with `q ∘ χ̃ = χ`.
  This is the notion of the vault with `t₀ = 1`: a lift `(χ_t)_{t ≥ t₀}` there is extended by
  `χ_t = χ_{t₀}` for `t ≤ t₀`, and `χ_t = ev_t ∘ χ̃`.
* The **Cayley class** `[F, χ]_𝔄 ∈ K(B)` of `χ : 𝒮 → 𝔄 𝒦_B(F)` is the class of `(F, ev_t ∘ χ̃)`.
* An asymptotic morphism `α : A → 𝔄 𝒦_B(F)` induces `ψ ↦ [F, α ∘ ψ]_𝔄` on graded
  ⋆-homomorphisms `ψ : 𝒮 → A` (`AsymptoticAlgebra.index`). The induced homomorphism
  `K(A) → K(B)` of vault `asymptotic_morphism_induces_k_homomorphism` is stated in
  `KTheory/AsymptoticMorphism.lean`; on a standard cycle it is `index` of the amplified morphism.
* The Dirac class (vault `dirac_class`) is not of this form: it is the Cayley class of a graded
  sum `φ^D ⋆ φ^Ψ : 𝒮 → 𝔄 𝓛_B(F)` whose values lie in `𝔄 𝒦_B(F)`. For this
  `AsymptoticAlgebra.map_injective` and `AsymptoticAlgebra.exists_map_comp_eq` (vault
  `asymptotic_algebra_of_subalgebras`) factor such a homomorphism through `𝔄 𝒦_B(F)`.
-/

open scoped BoundedContinuousFunction CStarAlgebra

open Filter Topology

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

universe u

/-- The parameter space `T = [1, ∞)`. -/
abbrev Ray : Type := Set.Ici (1 : ℝ)

/-! ### `C_b(T, D)` as a graded C⋆-algebra -/

section BoundedPaths

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']

instance BoundedPath.instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra (Ray →ᵇ D) where

/-- A ⋆-homomorphism is norm-decreasing (vault `murphy_homomorphisms_are_contractive`). -/
lemma lipschitzWith_one_starHom (ρ : D →⋆ₙₐ[ℂ] D') : LipschitzWith 1 ρ :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le ρ _

/-- Pointwise application of a ⋆-homomorphism, `C_b(T, D) → C_b(T, D')`. -/
def BoundedPath.mapHom (ρ : D →⋆ₙₐ[ℂ] D') : (Ray →ᵇ D) →⋆ₙₐ[ℂ] (Ray →ᵇ D') where
  toFun f := f.comp ρ (lipschitzWith_one_starHom ρ)
  map_smul' c f := BoundedContinuousFunction.ext fun t => map_smul ρ c (f t)
  map_zero' := BoundedContinuousFunction.ext fun _ => map_zero ρ
  map_add' f g := BoundedContinuousFunction.ext fun t => map_add ρ (f t) (g t)
  map_mul' f g := BoundedContinuousFunction.ext fun t => map_mul ρ (f t) (g t)
  map_star' f := BoundedContinuousFunction.ext fun t => map_star ρ (f t)

lemma BoundedPath.mapHom_apply (ρ : D →⋆ₙₐ[ℂ] D') (f : Ray →ᵇ D) (t : Ray) :
    BoundedPath.mapHom ρ f t = ρ (f t) := rfl

variable [Grading D] [Grading D']

/-- The pointwise grading on `C_b(T, D)`. -/
instance BoundedPath.instGrading : Grading (Ray →ᵇ D) where
  grading := BoundedPath.mapHom grading
  grading_grading f := BoundedContinuousFunction.ext fun t => Grading.grading_grading (f t)

/-- Evaluation `ev_t : C_b(T, D) → D`. -/
def BoundedPath.eval (t : Ray) : (Ray →ᵇ D) →⋆ᵍ D where
  toFun f := f t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

/-- Pointwise application of a graded ⋆-homomorphism, `C_b(T, D) → C_b(T, D')`. -/
def BoundedPath.map (ρ : D →⋆ᵍ D') : (Ray →ᵇ D) →⋆ᵍ (Ray →ᵇ D') where
  toNonUnitalStarAlgHom := BoundedPath.mapHom ρ.toNonUnitalStarAlgHom
  map_grading' f := BoundedContinuousFunction.ext fun t => ρ.map_grading (f t)

end BoundedPaths

/-! ### The `limsup` of the norm of a bounded path -/

namespace BoundedPath

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']

lemma isBoundedUnder_norm (f : Ray →ᵇ D) :
    IsBoundedUnder (· ≤ ·) atTop fun t : Ray => ‖f t‖ :=
  isBoundedUnder_of ⟨‖f‖, fun t => f.norm_coe_le_norm t⟩

lemma isCoboundedUnder_norm (f : Ray →ᵇ D) :
    IsCoboundedUnder (· ≤ ·) atTop fun t : Ray => ‖f t‖ :=
  IsCoboundedUnder.of_frequently_ge (a := 0) (Frequently.of_forall fun _ => norm_nonneg _)

lemma eventually_norm_lt (f : Ray →ᵇ D) {c : ℝ} (h : limsup (fun t : Ray => ‖f t‖) atTop < c) :
    ∀ᶠ t : Ray in atTop, ‖f t‖ < c :=
  eventually_lt_of_limsup_lt h (isBoundedUnder_norm f)

lemma limsup_norm_le_of_eventually (f : Ray →ᵇ D) {c : ℝ}
    (h : ∀ᶠ t : Ray in atTop, ‖f t‖ ≤ c) : limsup (fun t : Ray => ‖f t‖) atTop ≤ c :=
  limsup_le_of_le (isCoboundedUnder_norm f) h

lemma limsup_norm_le_iff (f : Ray →ᵇ D) {c : ℝ} :
    limsup (fun t : Ray => ‖f t‖) atTop ≤ c ↔ ∀ ε > 0, ∀ᶠ t : Ray in atTop, ‖f t‖ ≤ c + ε := by
  constructor
  · intro h ε hε
    exact (eventually_norm_lt f (c := c + ε) (by linarith)).mono fun _ ht => ht.le
  · intro h
    exact le_of_forall_pos_le_add fun ε hε => limsup_norm_le_of_eventually f (h ε hε)

lemma limsup_norm_nonneg (f : Ray →ᵇ D) : 0 ≤ limsup (fun t : Ray => ‖f t‖) atTop :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => norm_nonneg _) (isBoundedUnder_norm f)

lemma limsup_norm_le_norm (f : Ray →ᵇ D) : limsup (fun t : Ray => ‖f t‖) atTop ≤ ‖f‖ :=
  limsup_norm_le_of_eventually f (Eventually.of_forall f.norm_coe_le_norm)

lemma limsup_norm_eq_zero_iff (f : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖f t‖) atTop = 0 ↔ Tendsto (fun t : Ray => ‖f t‖) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_norm_lt f (c := ε) (by rw [h]; exact hε)] with t ht
    simpa using ht
  · exact fun h => h.limsup_eq

lemma limsup_norm_mono (f : Ray →ᵇ D) (g : Ray →ᵇ D')
    (h : ∀ᶠ t : Ray in atTop, ‖f t‖ ≤ ‖g t‖) :
    limsup (fun t : Ray => ‖f t‖) atTop ≤ limsup (fun t : Ray => ‖g t‖) atTop :=
  limsup_le_limsup h (isCoboundedUnder_norm f) (isBoundedUnder_norm g)

lemma limsup_norm_add_le (f g : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖(f + g) t‖) atTop ≤
      limsup (fun t : Ray => ‖f t‖) atTop + limsup (fun t : Ray => ‖g t‖) atTop := by
  refine (limsup_norm_le_iff _).2 fun ε hε => ?_
  filter_upwards [eventually_norm_lt f (c := limsup (fun t : Ray => ‖f t‖) atTop + ε / 2)
    (by linarith), eventually_norm_lt g (c := limsup (fun t : Ray => ‖g t‖) atTop + ε / 2)
    (by linarith)] with t hf hg
  have := norm_add_le (f t) (g t)
  rw [add_apply]
  linarith

lemma limsup_norm_mul_le (f g : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖(f * g) t‖) atTop ≤
      limsup (fun t : Ray => ‖f t‖) atTop * limsup (fun t : Ray => ‖g t‖) atTop := by
  refine (limsup_norm_le_iff _).2 fun ε hε => ?_
  set Lf := limsup (fun t : Ray => ‖f t‖) atTop with hLf
  set Lg := limsup (fun t : Ray => ‖g t‖) atTop with hLg
  have hf0 : 0 ≤ Lf := limsup_norm_nonneg f
  have hg0 : 0 ≤ Lg := limsup_norm_nonneg g
  have hpos : 0 < Lf + Lg + 1 := by linarith
  set δ := min 1 (ε / (Lf + Lg + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (Lf + Lg + 1) ≤ ε := by
    have : δ ≤ ε / (Lf + Lg + 1) := min_le_right _ _
    rwa [le_div_iff₀ hpos] at this
  filter_upwards [eventually_norm_lt f (c := Lf + δ) (by linarith),
    eventually_norm_lt g (c := Lg + δ) (by linarith)] with t hft hgt
  rw [mul_apply]
  calc ‖f t * g t‖ ≤ ‖f t‖ * ‖g t‖ := norm_mul_le _ _
    _ ≤ (Lf + δ) * (Lg + δ) :=
        mul_le_mul hft.le hgt.le (norm_nonneg _) (by linarith)
    _ ≤ Lf * Lg + ε := by nlinarith

lemma limsup_norm_smul_le (c : ℂ) (f : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖(c • f) t‖) atTop ≤ ‖c‖ * limsup (fun t : Ray => ‖f t‖) atTop := by
  refine (limsup_norm_le_iff _).2 fun ε hε => ?_
  have hc : 0 < ‖c‖ + 1 := by positivity
  filter_upwards [eventually_norm_lt f
    (c := limsup (fun t : Ray => ‖f t‖) atTop + ε / (‖c‖ + 1))
    (lt_add_of_pos_right _ (div_pos hε hc))] with t ht
  rw [FunLike.coe_smul, Pi.smul_apply, norm_smul]
  have h1 : ‖c‖ * ‖f t‖ ≤ ‖c‖ * (limsup (fun t : Ray => ‖f t‖) atTop + ε / (‖c‖ + 1)) :=
    mul_le_mul_of_nonneg_left ht.le (norm_nonneg c)
  have h2 : ‖c‖ * (ε / (‖c‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hc]
    nlinarith [norm_nonneg c]
  linarith

lemma limsup_norm_smul (c : ℂ) (f : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖(c • f) t‖) atTop = ‖c‖ * limsup (fun t : Ray => ‖f t‖) atTop := by
  refine le_antisymm (limsup_norm_smul_le c f) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h := limsup_norm_smul_le c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, norm_inv] at h
    have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
    calc ‖c‖ * limsup (fun t : Ray => ‖f t‖) atTop
        ≤ ‖c‖ * (‖c‖⁻¹ * limsup (fun t : Ray => ‖(c • f) t‖) atTop) :=
          mul_le_mul_of_nonneg_left h hc'.le
      _ = limsup (fun t : Ray => ‖(c • f) t‖) atTop := by
          rw [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul]

lemma limsup_norm_star (f : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖(star f) t‖) atTop = limsup (fun t : Ray => ‖f t‖) atTop := by
  simp only [BoundedContinuousFunction.star_apply, norm_star]

lemma limsup_norm_mul_self_le (f : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖f t‖) atTop * limsup (fun t : Ray => ‖f t‖) atTop ≤
      limsup (fun t : Ray => ‖(star f * f) t‖) atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hM := limsup_norm_nonneg (star f * f)
  have hL := limsup_norm_nonneg f
  have h : limsup (fun t : Ray => ‖f t‖) atTop ≤
      Real.sqrt (limsup (fun t : Ray => ‖(star f * f) t‖) atTop + ε) := by
    refine limsup_norm_le_of_eventually f ?_
    filter_upwards [eventually_norm_lt (star f * f)
      (c := limsup (fun t : Ray => ‖(star f * f) t‖) atTop + ε) (by linarith)] with t ht
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← CStarRing.norm_star_mul_self]
    exact ht.le
  calc limsup (fun t : Ray => ‖f t‖) atTop * limsup (fun t : Ray => ‖f t‖) atTop
      ≤ Real.sqrt (limsup (fun t : Ray => ‖(star f * f) t‖) atTop + ε) *
        Real.sqrt (limsup (fun t : Ray => ‖(star f * f) t‖) atTop + ε) :=
        mul_le_mul h h hL (Real.sqrt_nonneg _)
    _ = limsup (fun t : Ray => ‖(star f * f) t‖) atTop + ε :=
        Real.mul_self_sqrt (by linarith)

lemma limsup_norm_mapHom_le (ρ : D →⋆ₙₐ[ℂ] D') (f : Ray →ᵇ D) :
    limsup (fun t : Ray => ‖BoundedPath.mapHom ρ f t‖) atTop ≤
      limsup (fun t : Ray => ‖f t‖) atTop :=
  limsup_norm_mono _ _ (Eventually.of_forall fun t => NonUnitalStarAlgHom.norm_apply_le ρ (f t))

lemma limsup_norm_mapHom_sub_eq_zero (ρ : D →⋆ₙₐ[ℂ] D') (f g : Ray →ᵇ D)
    (h : limsup (fun t : Ray => ‖(f - g) t‖) atTop = 0) :
    limsup (fun t : Ray => ‖(BoundedPath.mapHom ρ f - BoundedPath.mapHom ρ g) t‖) atTop = 0 := by
  refine le_antisymm ?_ (limsup_norm_nonneg _)
  rw [← map_sub, ← h]
  exact limsup_norm_mapHom_le ρ (f - g)

/-- The cutoff argument: a bounded path is asymptotically equal to one whose supremum norm is at
most any given bound `r > limsup ‖f‖`. -/
lemma exists_norm_le_of_limsup_lt (f : Ray →ᵇ D) {r : ℝ}
    (h : limsup (fun t : Ray => ‖f t‖) atTop < r) :
    ∃ g : Ray →ᵇ D, ‖g‖ ≤ r ∧ limsup (fun t : Ray => ‖(f - g) t‖) atTop = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_norm_lt f h)
  have hr : 0 ≤ r := (limsup_norm_nonneg f).trans h.le
  refine ⟨f.compContinuous ⟨fun t => max t T, continuous_id.max continuous_const⟩, ?_, ?_⟩
  · exact (BoundedContinuousFunction.norm_le hr).2 fun t => (hT _ (le_max_right t T)).le
  · refine (limsup_norm_eq_zero_iff _).2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop T] with t ht
    simp [max_eq_left ht]

end BoundedPath

/-- A seminormed additive group is complete if every absolutely convergent series converges
(the seminormed version of `NormedAddCommGroup.completeSpace_of_summable_imp_tendsto`). -/
lemma completeSpace_of_summable_imp_tendsto_of_seminormed {E : Type*} [SeminormedAddCommGroup E]
    (h : ∀ u : ℕ → E,
      Summable (‖u ·‖) → ∃ a, Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a)) :
    CompleteSpace E := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨f, hf₁, hf₃⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (1 / (2 : ℝ)) ^ n) (fun n => by positivity)
  have hf₂ : Summable fun i => ‖u (f (i + 1)) - u (f i)‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) summable_geometric_two
    rw [← dist_eq_norm]
    exact le_of_lt <| hf₃ n (f (n + 1)) <| hf₁.monotone (Nat.le_add_right n 1)
  obtain ⟨a, ha⟩ := h (fun n => u (f (n + 1)) - u (f n)) hf₂
  refine ⟨a + u (f 0), ?_⟩
  refine tendsto_nhds_of_cauchySeq_of_subseq hu hf₁.tendsto_atTop ?_
  have hv_sum : (fun n => ∑ i ∈ Finset.range n, (u (f (i + 1)) - u (f i))) =
      fun n => u (f n) - u (f 0) := funext fun n => Finset.sum_range_sub (u ∘ f) n
  rw [hv_sum] at ha
  have h₁ : Tendsto (fun n => u (f n) - u (f 0) + u (f 0)) atTop (𝓝 (a + u (f 0))) :=
    ha.add_const _
  simpa only [sub_add_cancel] using! h₁

/-! ### The asymptotic algebra -/

/-- `C_b(T, D)` with the seminorm `‖f‖ = limsup_{t → ∞} ‖f t‖`. A type synonym: only the norm
(and hence the topology) differs from `Ray →ᵇ D`. -/
def AsympFun (D : Type*) [NonUnitalCStarAlgebra D] : Type _ := Ray →ᵇ D

namespace AsympFun

variable (D : Type*) [NonUnitalCStarAlgebra D]

instance instNonUnitalRing : NonUnitalRing (AsympFun D) :=
  inferInstanceAs (NonUnitalRing (Ray →ᵇ D))

instance instModule : Module ℂ (AsympFun D) := inferInstanceAs (Module ℂ (Ray →ᵇ D))

instance instStarRing : StarRing (AsympFun D) := inferInstanceAs (StarRing (Ray →ᵇ D))

/-- The seminorm `‖f‖ = limsup_{t → ∞} ‖f t‖`. -/
instance instNorm : Norm (AsympFun D) :=
  ⟨fun f => limsup (fun t : Ray => ‖(show Ray →ᵇ D from f) t‖) atTop⟩

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (AsympFun D) :=
  SeminormedAddCommGroup.ofCore (𝕜 := ℂ)
    ⟨fun f => BoundedPath.limsup_norm_nonneg (show Ray →ᵇ D from f),
      fun c f => BoundedPath.limsup_norm_smul c (show Ray →ᵇ D from f),
      fun f g => BoundedPath.limsup_norm_add_le (show Ray →ᵇ D from f) (show Ray →ᵇ D from g)⟩

instance instNonUnitalSeminormedRing : NonUnitalSeminormedRing (AsympFun D) :=
  { instNonUnitalRing D, instSeminormedAddCommGroup D with
    norm_mul_le := fun f g =>
      BoundedPath.limsup_norm_mul_le (show Ray →ᵇ D from f) (show Ray →ᵇ D from g) }

instance instNormedSpace : NormedSpace ℂ (AsympFun D) :=
  ⟨fun c f => BoundedPath.limsup_norm_smul_le c (show Ray →ᵇ D from f)⟩

variable {D} in
lemma norm_def (f : AsympFun D) :
    ‖f‖ = limsup (fun t : Ray => ‖(show Ray →ᵇ D from f) t‖) atTop := rfl

variable {D} in
lemma norm_star (f : AsympFun D) : ‖star f‖ = ‖f‖ :=
  BoundedPath.limsup_norm_star (show Ray →ᵇ D from f)

instance instContinuousStar : ContinuousStar (AsympFun D) :=
  ⟨(AddMonoidHomClass.isometry_of_norm (starAddEquiv : AsympFun D ≃+ AsympFun D)
    norm_star).continuous⟩

variable {D} in
/-- Two functions have the same class in the separation quotient iff the `limsup` seminorm of
their difference vanishes. -/
lemma mk_eq_mk_iff {f g : AsympFun D} :
    SeparationQuotient.mk f = SeparationQuotient.mk g ↔ ‖f - g‖ = 0 := by
  rw [← sub_eq_zero, ← SeparationQuotient.mk_sub, SeparationQuotient.mk_eq_zero_iff]

variable {D} in
/-- The `limsup` seminorm is dominated by the supremum norm. -/
lemma norm_le_supNorm (f : AsympFun D) : ‖f‖ ≤ ‖(show Ray →ᵇ D from f)‖ :=
  BoundedPath.limsup_norm_le_norm (show Ray →ᵇ D from f)

/-- Completeness for the `limsup` seminorm. This is the one analytic lemma of the construction
(a cutoff argument: `f` is equivalent to a function of supremum norm `≤ limsup ‖f‖ + ε`). -/
instance instCompleteSpace : CompleteSpace (AsympFun D) := by
  refine completeSpace_of_summable_imp_tendsto_of_seminormed fun u hu => ?_
  let u' : ℕ → Ray →ᵇ D := u
  have hex : ∀ n, ∃ g : Ray →ᵇ D, ‖g‖ ≤ ‖u n‖ + (1 / 2 : ℝ) ^ n ∧
      limsup (fun t : Ray => ‖(u' n - g) t‖) atTop = 0 := fun n =>
    BoundedPath.exists_norm_le_of_limsup_lt (u' n) (lt_add_of_pos_right _ (by positivity))
  choose g hg hg0 using hex
  have hsum : Summable fun n => ‖g n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg (hu.add summable_geometric_two)
  obtain ⟨G, hG⟩ := hsum.of_norm
  have hG' := tendsto_iff_norm_sub_tendsto_zero.1 hG.tendsto_sum_nat
  let g' : ℕ → AsympFun D := g
  let G' : AsympFun D := G
  have h0 : ∀ n, ‖u n - g' n‖ = 0 := hg0
  have h1 : ∀ n, ‖∑ i ∈ Finset.range n, g' i - G'‖ ≤ ‖∑ i ∈ Finset.range n, g i - G‖ :=
    fun n => norm_le_supNorm (∑ i ∈ Finset.range n, g' i - G')
  refine ⟨G', tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hG'
  calc ‖∑ i ∈ Finset.range n, u i - G'‖
      = ‖∑ i ∈ Finset.range n, (u i - g' i) + (∑ i ∈ Finset.range n, g' i - G')‖ := by
        rw [Finset.sum_sub_distrib]; abel_nf
    _ ≤ ‖∑ i ∈ Finset.range n, (u i - g' i)‖ + ‖∑ i ∈ Finset.range n, g' i - G'‖ :=
        norm_add_le _ _
    _ ≤ ∑ i ∈ Finset.range n, ‖u i - g' i‖ + ‖∑ i ∈ Finset.range n, g' i - G'‖ :=
        add_le_add (norm_sum_le _ _) le_rfl
    _ = ‖∑ i ∈ Finset.range n, g' i - G'‖ := by simp only [h0, Finset.sum_const_zero, zero_add]
    _ ≤ ‖∑ i ∈ Finset.range n, g i - G‖ := h1 n

end AsympFun

/-- The **asymptotic algebra** `𝔄 D = C_b(T, D) / C_0(T, D)`, `T = [1, ∞)`
(vault `asymptotic_algebra`), realized as the separation quotient of `C_b(T, D)` for the seminorm
`limsup_t ‖f t‖`. -/
abbrev AsymptoticAlgebra (D : Type*) [NonUnitalCStarAlgebra D] : Type _ :=
  SeparationQuotient (AsympFun D)

@[inherit_doc] scoped notation "𝔄" => AsymptoticAlgebra

namespace AsymptoticAlgebra

section CStar

variable (D : Type*) [NonUnitalCStarAlgebra D]

instance instStar : Star (𝔄 D) :=
  ⟨SeparationQuotient.lift (fun f => SeparationQuotient.mk (star f))
    fun _ _ h => SeparationQuotient.mk_eq_mk.2 (h.map continuous_star)⟩

instance instStarRing : StarRing (𝔄 D) where
  star_involutive := SeparationQuotient.surjective_mk.forall.2 fun f =>
    congrArg SeparationQuotient.mk (star_star f)
  star_mul := SeparationQuotient.surjective_mk.forall₂.2 fun f g =>
    congrArg SeparationQuotient.mk (star_mul f g)
  star_add := SeparationQuotient.surjective_mk.forall₂.2 fun f g =>
    congrArg SeparationQuotient.mk (star_add f g)

instance instCStarRing : CStarRing (𝔄 D) :=
  ⟨SeparationQuotient.surjective_mk.forall.2 fun f =>
    BoundedPath.limsup_norm_mul_self_le (show Ray →ᵇ D from f)⟩

instance instStarModule : StarModule ℂ (𝔄 D) :=
  ⟨fun c => SeparationQuotient.surjective_mk.forall.2 fun f =>
    congrArg SeparationQuotient.mk (star_smul c (show Ray →ᵇ D from f))⟩

instance instIsScalarTower : IsScalarTower ℂ (𝔄 D) (𝔄 D) :=
  ⟨fun c => SeparationQuotient.surjective_mk.forall₂.2 fun f g =>
    congrArg SeparationQuotient.mk (smul_mul_assoc c (show Ray →ᵇ D from f) g)⟩

instance instSMulCommClass : SMulCommClass ℂ (𝔄 D) (𝔄 D) :=
  ⟨fun c => SeparationQuotient.surjective_mk.forall₂.2 fun f g =>
    congrArg SeparationQuotient.mk (mul_smul_comm c (show Ray →ᵇ D from f) g).symm⟩

/-- `𝔄 D` is a C⋆-algebra. -/
instance instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra (𝔄 D) where

end CStar

section Maps

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']

/-- `𝔄 ρ : 𝔄 D → 𝔄 D'`, `[d_t] ↦ [ρ(d_t)]`, as a ⋆-homomorphism. -/
def mapHom (ρ : D →⋆ₙₐ[ℂ] D') : 𝔄 D →⋆ₙₐ[ℂ] 𝔄 D' where
  toFun := SeparationQuotient.lift
    (fun f : AsympFun D => SeparationQuotient.mk (show AsympFun D' from BoundedPath.mapHom ρ f))
    fun f g h => AsympFun.mk_eq_mk_iff.2 <| BoundedPath.limsup_norm_mapHom_sub_eq_zero ρ f g <|
      AsympFun.mk_eq_mk_iff.1 (SeparationQuotient.mk_eq_mk.2 h)
  map_smul' c := SeparationQuotient.surjective_mk.forall.2 fun f =>
    congrArg SeparationQuotient.mk (map_smul (BoundedPath.mapHom ρ) c f)
  map_zero' := congrArg SeparationQuotient.mk (map_zero (BoundedPath.mapHom ρ))
  map_add' := SeparationQuotient.surjective_mk.forall₂.2 fun f g =>
    congrArg SeparationQuotient.mk (map_add (BoundedPath.mapHom ρ) f g)
  map_mul' := SeparationQuotient.surjective_mk.forall₂.2 fun f g =>
    congrArg SeparationQuotient.mk (map_mul (BoundedPath.mapHom ρ) f g)
  map_star' := SeparationQuotient.surjective_mk.forall.2 fun f =>
    congrArg SeparationQuotient.mk (map_star (BoundedPath.mapHom ρ) f)

variable [Grading D] [Grading D']

/-- The grading of `𝔄 D` induced by the pointwise grading. -/
instance instGrading : Grading (𝔄 D) where
  grading := mapHom grading
  grading_grading := SeparationQuotient.surjective_mk.forall.2 fun f =>
    congrArg SeparationQuotient.mk (Grading.grading_grading (show Ray →ᵇ D from f))

variable (D) in
/-- The quotient map `q : C_b(T, D) → 𝔄 D`, a graded ⋆-homomorphism. We write `[t ↦ d_t]` for
`mk D` of a function. -/
def mk : (Ray →ᵇ D) →⋆ᵍ 𝔄 D where
  toFun f := SeparationQuotient.mk (show AsympFun D from f)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

theorem mk_surjective : Function.Surjective (mk D) := fun x =>
  (SeparationQuotient.surjective_mk x).imp fun _ h => h

/-- Vault `asymptotic_quotient_norm`: `‖[R]‖ = limsup_{t → ∞} ‖R(t)‖`. -/
theorem norm_mk (f : Ray →ᵇ D) : ‖mk D f‖ = limsup (fun t => ‖f t‖) atTop := rfl

/-- Vault `asymptotic_quotient_norm`: `[R] = [R']` iff `‖R(t) - R'(t)‖ → 0`. -/
theorem mk_eq_mk_iff {f g : Ray →ᵇ D} :
    mk D f = mk D g ↔ Tendsto (fun t => ‖f t - g t‖) atTop (𝓝 0) :=
  (AsympFun.mk_eq_mk_iff (f := f) (g := g)).trans (BoundedPath.limsup_norm_eq_zero_iff (f - g))

theorem mk_eq_zero_iff {f : Ray →ᵇ D} : mk D f = 0 ↔ Tendsto (fun t => ‖f t‖) atTop (𝓝 0) :=
  (SeparationQuotient.mk_eq_zero_iff (p := (show AsympFun D from f))).trans
    (BoundedPath.limsup_norm_eq_zero_iff f)

/-- `𝔄 ρ : 𝔄 D → 𝔄 D'` for a graded ⋆-homomorphism `ρ` (vault `asymptotic_algebra`). -/
def map (ρ : D →⋆ᵍ D') : 𝔄 D →⋆ᵍ 𝔄 D' where
  toNonUnitalStarAlgHom := mapHom ρ.toNonUnitalStarAlgHom
  map_grading' := SeparationQuotient.surjective_mk.forall.2 fun f =>
    congrArg SeparationQuotient.mk ((BoundedPath.map ρ).map_grading (show Ray →ᵇ D from f))

@[simp]
theorem map_mk (ρ : D →⋆ᵍ D') (f : Ray →ᵇ D) : map ρ (mk D f) = mk D' (BoundedPath.map ρ f) :=
  rfl

theorem map_comp_mk (ρ : D →⋆ᵍ D') : (map ρ).comp (mk D) = (mk D').comp (BoundedPath.map ρ) :=
  GradedHom.ext fun _ => rfl

/-- `𝔄 ι` is isometric for injective `ι`. -/
theorem norm_map_of_injective (ι : D →⋆ᵍ D') (hι : Function.Injective ι) (x : 𝔄 D) :
    ‖map ι x‖ = ‖x‖ := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  rw [map_mk, norm_mk, norm_mk]
  exact congrArg (fun u : Ray → ℝ => limsup u atTop) <| funext fun t =>
    NonUnitalStarAlgHom.norm_map ι.toNonUnitalStarAlgHom hι (f t)

/-- Vault `asymptotic_algebra_of_subalgebras`, item 1: `𝔄 ι` is injective for injective `ι`
(for instance the inclusion of a graded subalgebra or ideal). -/
theorem map_injective (ι : D →⋆ᵍ D') (hι : Function.Injective ι) : Function.Injective (map ι) :=
  (injective_iff_map_eq_zero (map ι)).2 fun x hx => by
    rw [← norm_eq_zero, ← norm_map_of_injective ι hι x, hx, norm_zero]

/-- Vault `asymptotic_algebra_of_subalgebras`, item 3: a graded ⋆-homomorphism into `𝔄 D'` with
values in the image of `𝔄 D` factors through `𝔄 D`. -/
theorem exists_map_comp_eq {A : Type*} [NonUnitalCStarAlgebra A] [Grading A] (ι : D →⋆ᵍ D')
    (hι : Function.Injective ι) (χ : A →⋆ᵍ 𝔄 D') (h : ∀ a, χ a ∈ Set.range (map ι)) :
    ∃ χ' : A →⋆ᵍ 𝔄 D, (map ι).comp χ' = χ := by
  choose s hs using h
  have hinj := map_injective ι hι
  refine ⟨{ toFun := s
            map_smul' := fun c a => hinj ?_
            map_zero' := hinj ?_
            map_add' := fun a b => hinj ?_
            map_mul' := fun a b => hinj ?_
            map_star' := fun a => hinj ?_
            map_grading' := fun a => hinj ?_ }, GradedHom.ext hs⟩
  · rw [MonoidHom.id_apply, map_smul, hs, hs, map_smul]
  · rw [hs, map_zero, map_zero]
  · rw [map_add, hs, hs, hs, map_add]
  · rw [map_mul, hs, hs, hs, map_mul]
  · rw [map_star, hs, hs, map_star]
  · rw [GradedHom.map_grading, hs, hs, GradedHom.map_grading]

end Maps

end AsymptoticAlgebra

/-! ### Asymptotic morphisms -/

section AsymptoticMorphisms

variable {A D : Type*} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra D] [Grading D]

/-- An **asymptotic morphism** `A ⇝ D` is a graded ⋆-homomorphism into the asymptotic algebra. -/
abbrev AsymptoticHom (A D : Type*) [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra D] [Grading D] : Type _ := A →⋆ᵍ 𝔄 D

/-- An **asymptotic family** in the sense of Connes–Higson: maps `φ_t : A → D`, `t ≥ 1`, with
`t ↦ φ_t(a)` bounded and norm-continuous, which are asymptotically linear, multiplicative,
⋆-preserving and graded. No algebraic property of the single maps `φ_t` is required. -/
structure AsymptoticFamily (A D : Type*) [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra D] [Grading D] where
  /-- The maps `φ_t`. -/
  toFun : Ray → A → D
  continuous_apply : ∀ a, Continuous fun t => toFun t a
  bounded_apply : ∀ a, ∃ C, ∀ t, ‖toFun t a‖ ≤ C
  map_add : ∀ a b, Tendsto (fun t => toFun t (a + b) - (toFun t a + toFun t b)) atTop (𝓝 0)
  map_smul : ∀ (c : ℂ) a, Tendsto (fun t => toFun t (c • a) - c • toFun t a) atTop (𝓝 0)
  map_mul : ∀ a b, Tendsto (fun t => toFun t (a * b) - toFun t a * toFun t b) atTop (𝓝 0)
  map_star : ∀ a, Tendsto (fun t => toFun t (star a) - star (toFun t a)) atTop (𝓝 0)
  map_grading : ∀ a, Tendsto (fun t => toFun t (grading a) - grading (toFun t a)) atTop (𝓝 0)

namespace AsymptoticFamily

/-- The bounded continuous function `t ↦ φ_t(a)`. -/
def path (φ : AsymptoticFamily A D) (a : A) : Ray →ᵇ D :=
  ⟨⟨fun t => φ.toFun t a, φ.continuous_apply a⟩,
    (φ.bounded_apply a).imp' (fun C => C + C) fun _ hC x y =>
      (dist_le_norm_add_norm _ _).trans (add_le_add (hC x) (hC y))⟩

lemma path_apply (φ : AsymptoticFamily A D) (a : A) (t : Ray) : φ.path a t = φ.toFun t a := rfl

/-- The asymptotic morphism `a ↦ [t ↦ φ_t(a)]` of an asymptotic family. -/
def toHom (φ : AsymptoticFamily A D) : AsymptoticHom A D where
  toFun a := AsymptoticAlgebra.mk D (φ.path a)
  map_smul' c a := (AsymptoticAlgebra.mk_eq_mk_iff (f := φ.path (c • a)) (g := c • φ.path a)).2
    (tendsto_zero_iff_norm_tendsto_zero.1 (φ.map_smul c a))
  map_zero' := AsymptoticAlgebra.mk_eq_zero_iff.2 <| tendsto_zero_iff_norm_tendsto_zero.1 <|
    show Tendsto (fun t => φ.toFun t 0) atTop (𝓝 0) by simpa using φ.map_smul 0 0
  map_add' a b := (AsymptoticAlgebra.mk_eq_mk_iff (f := φ.path (a + b))
    (g := φ.path a + φ.path b)).2 (tendsto_zero_iff_norm_tendsto_zero.1 (φ.map_add a b))
  map_mul' a b := (AsymptoticAlgebra.mk_eq_mk_iff (f := φ.path (a * b))
    (g := φ.path a * φ.path b)).2 (tendsto_zero_iff_norm_tendsto_zero.1 (φ.map_mul a b))
  map_star' a := (AsymptoticAlgebra.mk_eq_mk_iff (f := φ.path (star a))
    (g := star (φ.path a))).2 (tendsto_zero_iff_norm_tendsto_zero.1 (φ.map_star a))
  map_grading' a := (AsymptoticAlgebra.mk_eq_mk_iff (f := φ.path (grading a))
    (g := grading (φ.path a))).2 (tendsto_zero_iff_norm_tendsto_zero.1 (φ.map_grading a))

lemma toHom_apply (φ : AsymptoticFamily A D) (a : A) :
    φ.toHom a = AsymptoticAlgebra.mk D (φ.path a) := rfl

/-- Every asymptotic morphism comes from an asymptotic family (choose a section of `q`). -/
theorem exists_toHom_eq (α : AsymptoticHom A D) : ∃ φ : AsymptoticFamily A D, φ.toHom = α := by
  choose s hs using fun a => AsymptoticAlgebra.mk_surjective (α a)
  have key : ∀ (a : A) (g : Ray →ᵇ D), α a = AsymptoticAlgebra.mk D g →
      Tendsto (fun t => s a t - g t) atTop (𝓝 0) := fun a g h =>
    tendsto_zero_iff_norm_tendsto_zero.2
      (AsymptoticAlgebra.mk_eq_mk_iff.1 ((hs a).trans h))
  refine ⟨{ toFun := fun t a => s a t
            continuous_apply := fun a => (s a).continuous
            bounded_apply := fun a => ⟨‖s a‖, (s a).norm_coe_le_norm⟩
            map_add := fun a b => key (a + b) (s a + s b) ?_
            map_smul := fun c a => key (c • a) (c • s a) ?_
            map_mul := fun a b => key (a * b) (s a * s b) ?_
            map_star := fun a => key (star a) (star (s a)) ?_
            map_grading := fun a => key (grading a) (grading (s a)) ?_ }, GradedHom.ext hs⟩
  · rw [_root_.map_add, _root_.map_add, hs, hs]
  · rw [_root_.map_smul, _root_.map_smul, hs]
  · rw [_root_.map_mul, _root_.map_mul, hs, hs]
  · rw [StarHomClass.map_star, StarHomClass.map_star, hs]
  · rw [GradedHom.map_grading, GradedHom.map_grading, hs]

/-- Two asymptotic families define the same asymptotic morphism iff they are asymptotically
equal. -/
theorem toHom_eq_toHom_iff {φ ψ : AsymptoticFamily A D} :
    φ.toHom = ψ.toHom ↔ ∀ a, Tendsto (fun t => φ.toFun t a - ψ.toFun t a) atTop (𝓝 0) := by
  rw [DFunLike.ext_iff]
  refine forall_congr' fun a => ?_
  exact (AsymptoticAlgebra.mk_eq_mk_iff (f := φ.path a) (g := ψ.path a)).trans
    tendsto_zero_iff_norm_tendsto_zero.symm

end AsymptoticFamily

/-- The graded ⋆-homomorphism `A → C_b(T, D)`, `a ↦ (t ↦ χ_t(a))`, of a pointwise continuous
family of graded ⋆-homomorphisms `χ_t : A → D` (bounded because each `χ_t` is contractive). -/
def BoundedPath.ofHomFamily (χ : Ray → A →⋆ᵍ D) (hχ : ∀ a, Continuous fun t => χ t a) :
    A →⋆ᵍ (Ray →ᵇ D) where
  toFun a := ⟨⟨fun t => χ t a, hχ a⟩, ⟨‖a‖ + ‖a‖, fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (NonUnitalStarAlgHom.norm_apply_le (χ x) a)
      (NonUnitalStarAlgHom.norm_apply_le (χ y) a))⟩⟩
  map_smul' c a := BoundedContinuousFunction.ext fun t => map_smul (χ t) c a
  map_zero' := BoundedContinuousFunction.ext fun t => map_zero (χ t)
  map_add' a b := BoundedContinuousFunction.ext fun t => map_add (χ t) a b
  map_mul' a b := BoundedContinuousFunction.ext fun t => map_mul (χ t) a b
  map_star' a := BoundedContinuousFunction.ext fun t => map_star (χ t) a
  map_grading' a := BoundedContinuousFunction.ext fun t => (χ t).map_grading a

/-- The asymptotic morphism `a ↦ [t ↦ χ_t(a)]` of a pointwise continuous family of graded
⋆-homomorphisms (vault `cayley_lift_theorem`, item 4). -/
def AsymptoticAlgebra.ofHomFamily (χ : Ray → A →⋆ᵍ D) (hχ : ∀ a, Continuous fun t => χ t a) :
    AsymptoticHom A D :=
  (AsymptoticAlgebra.mk D).comp (BoundedPath.ofHomFamily χ hχ)

/-- The **constant embedding** `c : D → 𝔄 D`, `d ↦ [t ↦ d]`, a graded ⋆-homomorphism. -/
def AsymptoticAlgebra.const (D : Type*) [NonUnitalCStarAlgebra D] [Grading D] : D →⋆ᵍ 𝔄 D :=
  AsymptoticAlgebra.ofHomFamily (fun _ => GradedHom.id D) fun _ => continuous_const

theorem AsymptoticAlgebra.const_injective : Function.Injective (AsymptoticAlgebra.const D) := by
  intro d d' h
  have h' : Tendsto (fun _ : Ray => ‖d - d'‖) atTop (𝓝 0) := AsymptoticAlgebra.mk_eq_mk_iff.1 h
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_const_nhds_iff.1 h'))

/-- Asymptotic graded sums need no new construction: `𝔄 D` is a graded C⋆-algebra, so the graded
sum of vault `graded_sum_of_homomorphisms` applies to homomorphisms `𝒮 → 𝔄 D` with
graded-commuting images (as in vault `dirac_class_well_defined`). -/
example (φ ψ : 𝒮 →⋆ᵍ 𝔄 D) (h : GradedHom.GradedCommute φ ψ) : 𝒮 →⋆ᵍ 𝔄 D := gradedSum φ ψ h

end AsymptoticMorphisms

end IndexTheory.KTheory

end
