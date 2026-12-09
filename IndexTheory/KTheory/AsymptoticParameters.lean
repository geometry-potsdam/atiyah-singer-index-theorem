/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.AsymptoticAlgebra
public import IndexTheory.KTheory.FunctionAlgebras
public import IndexTheory.KTheory.StandardPath

@[expose] public section

/-!
# Compact parameters in the asymptotic algebra

Vault: `statements/compact_operator_amplification.md`, part 3.

For `Z = [0,1]` (the case used for homotopies): the map
`nu : C([0,1], 𝔄 D) → 𝔄 C([0,1], D)` (vault `ν_Z`), and its consequence `exists_assemble`: a
pointwise norm-continuous path of graded ⋆-homomorphisms `χ_s : C → 𝔄 D` assembles to a graded
⋆-homomorphism `C → 𝔄 C([0,1], D)` whose evaluations are the `χ_s`.
-/

open scoped BoundedContinuousFunction

open Filter Topology

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

section Parameters

variable (D : Type*) [NonUnitalCStarAlgebra D] [Grading D]

/-- `d ↦ g · d`, the function `s ↦ g(s) d`, is Lipschitz from `D` to `C([0,1], D)`. -/
lemma lipschitzWith_smul_const (g : C(unitInterval, ℂ)) :
    LipschitzWith ‖g‖₊ fun d : D => g • ContinuousMap.const unitInterval d := by
  refine LipschitzWith.of_dist_le_mul fun d d' => ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, coe_nnNorm]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  change ‖g s • (d - d')‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm s) (norm_nonneg _)

/-! ### The construction of `ν`

`ν` is the extension by continuity of `[s ↦ F_s] ↦ [t ↦ (s ↦ F_s(t))]`, defined on the dense range
of `C([0,1], C_b(T, D)) → C([0,1], 𝔄 D)`. -/

/-- Postcomposition with the quotient map: `C([0,1], C_b(T, D)) → C([0,1], 𝔄 D)`. -/
def paramQuot : C(unitInterval, Ray →ᵇ D) →⋆ᵍ C(unitInterval, 𝔄 D) where
  toFun F := ⟨fun s => AsymptoticAlgebra.mk D (F s),
    (AsymptoticAlgebra.mk D).continuous.comp F.continuous⟩
  map_smul' c F := by ext s; exact map_smul (AsymptoticAlgebra.mk D) c (F s)
  map_zero' := by ext s; exact map_zero (AsymptoticAlgebra.mk D)
  map_add' F G := by ext s; exact map_add (AsymptoticAlgebra.mk D) (F s) (G s)
  map_mul' F G := by ext s; exact map_mul (AsymptoticAlgebra.mk D) (F s) (G s)
  map_star' F := by ext s; exact map_star (AsymptoticAlgebra.mk D) (F s)
  map_grading' F := by ext s; exact (AsymptoticAlgebra.mk D).map_grading (F s)

@[simp]
lemma paramQuot_apply (F : C(unitInterval, Ray →ᵇ D)) (s : unitInterval) :
    paramQuot D F s = AsymptoticAlgebra.mk D (F s) := rfl

/-- Exchange of the variables: `C([0,1], C_b(T, D)) → C_b(T, C([0,1], D))`,
`F ↦ (t ↦ (s ↦ F_s(t)))`. -/
def paramSwap : C(unitInterval, Ray →ᵇ D) →⋆ᵍ (Ray →ᵇ C(unitInterval, D)) where
  toFun F := BoundedContinuousFunction.ofNormedAddCommGroup
    (ContinuousMap.curry ⟨fun p : Ray × unitInterval => F p.2 p.1,
      continuous_eval.comp ((F.continuous.comp continuous_snd).prodMk continuous_fst)⟩)
    (ContinuousMap.continuous _) ‖F‖ fun t =>
      (ContinuousMap.norm_le _ (norm_nonneg F)).2 fun s =>
        ((F s).norm_coe_le_norm t).trans (F.norm_coe_le_norm s)
  map_smul' _ _ := by ext t s; rfl
  map_zero' := by ext t s; rfl
  map_add' _ _ := by ext t s; rfl
  map_mul' _ _ := by ext t s; rfl
  map_star' _ := by ext t s; rfl
  map_grading' _ := by ext t s; rfl

@[simp]
lemma paramSwap_apply (F : C(unitInterval, Ray →ᵇ D)) (t : Ray) (s : unitInterval) :
    paramSwap D F t s = F s t := rfl

/-- The key estimate (vault `compact_operator_amplification_proof`, "compact parameters"):
`limsup_t sup_s ‖F_s(t)‖ ≤ sup_s limsup_t ‖F_s(t)‖` for a norm-continuous family
`s ↦ F_s ∈ C_b(T, D)`, by a finite `ε`-net of the compact set `{F_s}`. -/
lemma norm_mk_paramSwap_le (F : C(unitInterval, Ray →ᵇ D)) :
    ‖AsymptoticAlgebra.mk C(unitInterval, D) (paramSwap D F)‖ ≤ ‖paramQuot D F‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [AsymptoticAlgebra.norm_mk]
  obtain ⟨T, hTsub, hTfin, hT⟩ :=
    finite_cover_balls_of_compact (isCompact_range F.continuous) (half_pos hε)
  have hev : ∀ᶠ t : Ray in atTop, ∀ y ∈ T, ‖y t‖ < ‖paramQuot D F‖ + ε / 2 := by
    rw [Filter.eventually_all_finite hTfin]
    intro y hy
    obtain ⟨s, rfl⟩ := hTsub hy
    refine eventually_lt_of_limsup_lt ?_ (isBoundedUnder_of ⟨‖F s‖, (F s).norm_coe_le_norm⟩)
    rw [← AsymptoticAlgebra.norm_mk]
    have h : ‖paramQuot D F s‖ ≤ ‖paramQuot D F‖ := (paramQuot D F).norm_coe_le_norm s
    exact lt_of_le_of_lt h (by linarith)
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun t => norm_nonneg _)
    (hev.mono fun t ht => ?_)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  obtain ⟨y, hy, hys⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_range_self s))
  have h1 : ‖F s t - y t‖ ≤ dist (F s) y := by
    rw [dist_eq_norm]; exact (F s - y).norm_coe_le_norm t
  calc ‖F s t‖ = ‖(F s t - y t) + y t‖ := by rw [sub_add_cancel]
    _ ≤ ‖F s t - y t‖ + ‖y t‖ := norm_add_le _ _
    _ ≤ ‖paramQuot D F‖ + ε := by linarith [ht y hy, Metric.mem_ball.1 hys]

/-- The functions `g · [R]` span a dense subspace of `C([0,1], 𝔄 D)` (partition of unity). -/
lemma dense_span_smul_const_aux :
    Dense (Submodule.span ℂ (Set.range fun p : C(unitInterval, ℂ) × (Ray →ᵇ D) =>
      p.1 • ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D p.2)) :
        Set C(unitInterval, 𝔄 D)) := by
  have hS : Dense (Submodule.span ℂ (Set.univ : Set (𝔄 D)) : Set (𝔄 D)) := by
    rw [Submodule.span_univ]; exact dense_univ
  refine (dense_span_scaledConst (X := unitInterval) hS).mono (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨ρ, ⟨v, -⟩⟩, rfl⟩
  obtain ⟨R, rfl⟩ := AsymptoticAlgebra.mk_surjective v
  exact Submodule.subset_span
    ⟨(⟨fun x => ((ρ x : ℝ) : ℂ), Complex.continuous_ofReal.comp ρ.continuous⟩, R), rfl⟩

/-- `paramQuot` as a linear map. -/
def paramQuotL : C(unitInterval, Ray →ᵇ D) →ₗ[ℂ] C(unitInterval, 𝔄 D) where
  toFun := paramQuot D
  map_add' := map_add _
  map_smul' := map_smul _

/-- `F ↦ [t ↦ (s ↦ F_s(t))]` as a linear map `C([0,1], C_b(T, D)) → 𝔄 C([0,1], D)`. -/
def paramLiftL : C(unitInterval, Ray →ᵇ D) →ₗ[ℂ] 𝔄 C(unitInterval, D) where
  toFun F := AsymptoticAlgebra.mk C(unitInterval, D) (paramSwap D F)
  map_add' F G := by rw [map_add, map_add]
  map_smul' c F := by rw [map_smul, map_smul]; rfl

lemma denseRange_paramQuot : DenseRange (paramQuot D) := by
  refine (dense_span_smul_const_aux D).mono ?_
  have h : Submodule.span ℂ (Set.range fun p : C(unitInterval, ℂ) × (Ray →ᵇ D) =>
      p.1 • ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D p.2)) ≤
      LinearMap.range (paramQuotL D) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, R⟩, rfl⟩
    refine ⟨g • ContinuousMap.const unitInterval R, ?_⟩
    ext s
    exact map_smul (AsymptoticAlgebra.mk D) (g s) R
  exact h

/-- The underlying continuous linear map of `ν`. -/
def nuL : C(unitInterval, 𝔄 D) →L[ℂ] 𝔄 C(unitInterval, D) :=
  (paramLiftL D).extendOfNorm (paramQuotL D)

lemma nuL_paramQuot (F : C(unitInterval, Ray →ᵇ D)) :
    nuL D (paramQuot D F) = AsymptoticAlgebra.mk C(unitInterval, D) (paramSwap D F) :=
  LinearMap.extendOfNorm_eq (f := paramLiftL D) (e := paramQuotL D) (denseRange_paramQuot D)
    ⟨1, fun F => by rw [one_mul]; exact norm_mk_paramSwap_le D F⟩ F

/-- `ν` as a graded ⋆-homomorphism. -/
def nuHom : C(unitInterval, 𝔄 D) →⋆ᵍ 𝔄 C(unitInterval, D) where
  toFun := nuL D
  map_smul' := (nuL D).map_smul
  map_zero' := (nuL D).map_zero
  map_add' := (nuL D).map_add
  map_mul' := by
    refine (denseRange_paramQuot D).induction_on₂ (isClosed_eq ?_ ?_) fun F G => ?_
    · exact (nuL D).continuous.comp (continuous_fst.mul continuous_snd)
    · exact ((nuL D).continuous.comp continuous_fst).mul ((nuL D).continuous.comp continuous_snd)
    · rw [← map_mul, nuL_paramQuot, nuL_paramQuot, nuL_paramQuot, map_mul, map_mul]
  map_star' c := by
    refine (denseRange_paramQuot D).induction_on c (isClosed_eq ?_ ?_) fun F => ?_
    · exact (nuL D).continuous.comp continuous_star
    · exact continuous_star.comp (nuL D).continuous
    · rw [← map_star, nuL_paramQuot, nuL_paramQuot, map_star, map_star]
  map_grading' c := by
    refine (denseRange_paramQuot D).induction_on c (isClosed_eq ?_ ?_) fun F => ?_
    · exact (nuL D).continuous.comp continuous_grading
    · exact continuous_grading.comp (nuL D).continuous
    · rw [← GradedHom.map_grading, nuL_paramQuot, nuL_paramQuot, GradedHom.map_grading,
        GradedHom.map_grading]

lemma nuHom_paramQuot (F : C(unitInterval, Ray →ᵇ D)) :
    nuHom D (paramQuot D F) = AsymptoticAlgebra.mk C(unitInterval, D) (paramSwap D F) :=
  nuL_paramQuot D F

/-- Vault `compact_operator_amplification`, part 3, for `Z = [0,1]` (existence of `ν_Z`). -/
theorem exists_nu :
    ∃ ν : C(unitInterval, 𝔄 D) →⋆ᵍ 𝔄 C(unitInterval, D),
      (∀ (g : C(unitInterval, ℂ)) (R : Ray →ᵇ D),
        ν (g • ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D R)) =
          AsymptoticAlgebra.mk C(unitInterval, D)
            (R.comp _ (lipschitzWith_smul_const D g))) ∧
      ∀ s, (AsymptoticAlgebra.map (ev s)).comp ν = ev s := by
  refine ⟨nuHom D, fun g R => ?_, fun s => GradedHom.ext fun c => ?_⟩
  · have h1 : g • ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D R) =
        paramQuot D (g • ContinuousMap.const unitInterval R) := by
      ext s
      exact (map_smul (AsymptoticAlgebra.mk D) (g s) R).symm
    have h2 : paramSwap D (g • ContinuousMap.const unitInterval R) =
        R.comp _ (lipschitzWith_smul_const D g) := by
      ext t s
      rfl
    rw [h1, nuHom_paramQuot, h2]
  · refine (denseRange_paramQuot D).induction_on c (isClosed_eq ?_ ?_) fun F => ?_
    · exact (AsymptoticAlgebra.map (ev s)).continuous.comp (nuHom D).continuous
    · exact (ev s).continuous
    · rw [GradedHom.comp_apply, nuHom_paramQuot, AsymptoticAlgebra.map_mk]
      rfl

/-- The **compact-parameter map** `ν : C([0,1], 𝔄 D) → 𝔄 C([0,1], D)`, with
`ν(g · [R]) = [t ↦ g · R(t)]` for scalar functions `g` and `R ∈ C_b(T, D)`. -/
def nu : C(unitInterval, 𝔄 D) →⋆ᵍ 𝔄 C(unitInterval, D) := (exists_nu D).choose

variable {D}

theorem nu_smul_const (g : C(unitInterval, ℂ)) (R : Ray →ᵇ D) :
    nu D (g • ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D R)) =
      AsymptoticAlgebra.mk C(unitInterval, D) (R.comp _ (lipschitzWith_smul_const D g)) :=
  (exists_nu D).choose_spec.1 g R

/-- `𝔄(ev_s) ∘ ν = ev_s`. -/
theorem map_ev_comp_nu (s : unitInterval) : (AsymptoticAlgebra.map (ev s)).comp (nu D) = ev s :=
  (exists_nu D).choose_spec.2 s

/-- The functions `g · [R]` span a dense subspace of `C([0,1], 𝔄 D)`, so `nu_smul_const`
determines `ν`. -/
theorem dense_span_smul_const :
    Dense (Submodule.span ℂ (Set.range fun p : C(unitInterval, ℂ) × (Ray →ᵇ D) =>
      p.1 • ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D p.2)) :
        Set C(unitInterval, 𝔄 D)) :=
  dense_span_smul_const_aux D

/-- Vault `compact_operator_amplification`, part 3 ("in particular"): a pointwise norm-continuous
path of graded ⋆-homomorphisms `χ_s : C → 𝔄 D` assembles to a graded ⋆-homomorphism
`C → 𝔄 C([0,1], D)` whose evaluations are the `χ_s`. -/
theorem exists_assemble {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]
    (χ : unitInterval → C →⋆ᵍ 𝔄 D) (hχ : ∀ c, Continuous fun s => χ s c) :
    ∃ χ' : C →⋆ᵍ 𝔄 C(unitInterval, D), ∀ s, (AsymptoticAlgebra.map (ev s)).comp χ' = χ s := by
  -- the path as a graded ⋆-homomorphism `C → C([0,1], 𝔄 D)`
  let ψ : C →⋆ᵍ C(unitInterval, 𝔄 D) :=
    { toFun := fun c => ⟨fun s => χ s c, hχ c⟩
      map_smul' := fun a c => by ext s; exact map_smul (χ s) a c
      map_zero' := by ext s; exact map_zero (χ s)
      map_add' := fun c c' => by ext s; exact map_add (χ s) c c'
      map_mul' := fun c c' => by ext s; exact map_mul (χ s) c c'
      map_star' := fun c => by ext s; exact map_star (χ s) c
      map_grading' := fun c => by ext s; exact (χ s).map_grading c }
  refine ⟨(nu D).comp ψ, fun s => GradedHom.ext fun c => ?_⟩
  exact DFunLike.congr_fun (map_ev_comp_nu s) (ψ c)

end Parameters

end IndexTheory.KTheory

end
