/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.StandardModule
public import IndexTheory.KTheory.IntervalCompacts
public import IndexTheory.KTheory.PushforwardEmbedding
public import IndexTheory.KTheory.SupportGeneration

@[expose] public section

/-!
# Concordances as paths on the standard module

Vault: `statements/standard_module_over_function_algebra.md`,
`proofs/standard_form_theorem_proof.md` (invariance under concordance).

* `dense_span_scaledConst`: if `S` spans a dense subspace of `V`, the functions `x ↦ ρ(x) v`,
  `v ∈ S`, span a dense subspace of `C(X, V)` (partition of unity).
* `StandardCoordinates.interval`: standard coordinates on `H` give standard coordinates on the
  Hilbert `C(I, A)`-module `C(I, H)`. Hence `C(I, Ĥ_A)` is a standard module over `A[0,1]`
  (vault `standard_module_over_function_algebra`, part 1), and Kasparov stabilization applies
  with it.
* `Concordance.exists_standard_path`: for a concordance `c` there are a path `(χ_s)` of
  homomorphisms on `Ĥ_B` and nondegenerate cycles `r_t` (`t = 0, 1`) essentially embedded both
  in the endpoint `c_t` and in `(Ĥ_B, χ_t)`.
-/

open scoped RightActions CStarAlgebra unitInterval

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite

/-! ### Density of the functions `ρ(x) v` -/

/-- If the span of `S ⊆ V` is dense, the functions `x ↦ ρ(x) v` with `ρ ∈ C(X, ℝ)`, `v ∈ S`,
span a dense subspace of `C(X, V)`. -/
lemma dense_span_scaledConst {X V : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {S : Set V}
    (hS : Dense (Submodule.span ℂ S : Set V)) :
    Dense (Submodule.span ℂ (Set.range fun p : C(X, ℝ) × S =>
      (⟨fun x => ((p.1 x : ℝ) : ℂ) • (p.2 : V),
        (Complex.continuous_ofReal.comp p.1.continuous).smul continuous_const⟩ : C(X, V))) :
      Set C(X, V)) := by
  set W := Submodule.span ℂ (Set.range fun p : C(X, ℝ) × S =>
    (⟨fun x => ((p.1 x : ℝ) : ℂ) • (p.2 : V),
      (Complex.continuous_ofReal.comp p.1.continuous).smul continuous_const⟩ : C(X, V)))
  -- `v ↦ (x ↦ ρ(x) v)` maps the span of `S` into `W`
  let L : C(X, ℝ) → V →ₗ[ℂ] C(X, V) := fun ρ =>
    { toFun := fun v => ⟨fun x => ((ρ x : ℝ) : ℂ) • v,
        (Complex.continuous_ofReal.comp ρ.continuous).smul continuous_const⟩
      map_add' := fun v v' => by ext x; exact smul_add _ _ _
      map_smul' := fun c v => by ext x; exact smul_comm _ _ _ }
  have hL : ∀ (ρ : C(X, ℝ)), ∀ v ∈ Submodule.span ℂ S, L ρ v ∈ W := fun ρ v hv =>
    (Submodule.map_span_le (L ρ) S W).2
      (fun s hs => Submodule.subset_span ⟨(ρ, ⟨s, hs⟩), rfl⟩) ⟨v, hv, rfl⟩
  refine Metric.dense_iff.2 fun f r hr => ?_
  have hε : 0 < r / 3 := by positivity
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (r / 3) hε
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := t) isClosed_univ
    (fun i => Metric.ball (i : X) δ) (fun _ => Metric.isOpen_ball)
    (fun s _ => by
      obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hs⟩)
  choose v hv hvdist using fun i : t => Metric.mem_closure_iff.1 (hS (f i)) (r / 3) hε
  refine ⟨∑ i : t, L (ρ i) (v i), ?_, Submodule.sum_mem _ fun i _ => hL _ _ (hv i)⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : (0 : ℝ) ≤ 2 * (r / 3))).mpr
    fun x => ?_) (by linarith)
  have hsum : ∑ i : t, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (Set.mem_univ x)
  have hdecomp : (f - ∑ i : t, L (ρ i) (v i)) x = ∑ i : t, ((ρ i x : ℝ) : ℂ) • (f x - v i) := by
    have hg : (∑ i : t, L (ρ i) (v i)) x = ∑ i : t, ((ρ i x : ℝ) : ℂ) • v i := by
      rw [ContinuousMap.coe_sum, Finset.sum_apply]; rfl
    rw [ContinuousMap.sub_apply, hg]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  rw [hdecomp]
  calc ‖∑ i : t, ((ρ i x : ℝ) : ℂ) • (f x - v i)‖
      ≤ ∑ i : t, ‖((ρ i x : ℝ) : ℂ) • (f x - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : t, ρ i x * (2 * (r / 3)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg i x)]
        by_cases h0 : ρ i x = 0
        · simp [h0]
        · refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i x)
          have hx : x ∈ Metric.ball (i : X) δ := hρ i (subset_tsupport _ h0)
          have h1 : ‖f x - f i‖ < r / 3 := by
            rw [← dist_eq_norm]; exact hf (Metric.mem_ball.mp hx)
          have h2 : ‖f i - v i‖ < r / 3 := by rw [← dist_eq_norm]; exact hvdist i
          calc ‖f x - v i‖ = ‖(f x - f i) + (f i - v i)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖f x - f i‖ + ‖f i - v i‖ := norm_add_le _ _
            _ ≤ 2 * (r / 3) := by linarith
    _ = 2 * (r / 3) := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### Standard coordinates on `C(I, H)` -/

section Interval

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [SMul Aᵐᵒᵖ H₁] [CStarModule Aᵐᵒᵖ H₁]
  [CompleteSpace H₁] [GradedHilbertModule A H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [SMul Aᵐᵒᵖ H₂] [CStarModule Aᵐᵒᵖ H₂]
  [CompleteSpace H₂] [GradedHilbertModule A H₂]

/-- The operator `ξ ↦ T ∘ ξ : C(I, H₁) → C(I, H₂)` of an adjointable `T : H₁ → H₂`, with adjoint
`η ↦ T⋆ ∘ η`. -/
def _root_.IndexTheory.HilbertModules.Adjointable.interval (T : 𝓛[A](H₁, H₂)) :
    𝓛[C(I, A)](C(I, H₁), C(I, H₂)) :=
  ⟨fun ξ => ⟨fun s => T (ξ s), T.continuous.comp ξ.continuous⟩,
    fun η => ⟨fun s => T.adjoint (η s), T.adj.continuous.comp η.continuous⟩,
    fun ξ η => ContinuousMap.ext fun s => T.hinner_adjoint (ξ s) (η s)⟩

@[simp] lemma _root_.IndexTheory.HilbertModules.Adjointable.interval_apply (T : 𝓛[A](H₁, H₂))
    (ξ : C(I, H₁)) (s : I) : T.interval ξ s = T (ξ s) := rfl

/-- Standard coordinates on `H` give standard coordinates on the Hilbert `C(I, A)`-module
`C(I, H)`: `i_p(f)(s) = i_p(f(s))` (vault `standard_module_over_function_algebra`, part 1). -/
def _root_.IndexTheory.HilbertModules.StandardCoordinates.interval
    (c : StandardCoordinates A H₂) : StandardCoordinates (C(I, A)) C(I, H₂) where
  coord p := (c.coord p).interval
  adj_comp_coord p q := Adjointable.ext fun ξ => ContinuousMap.ext fun s => by
    change (c.coord p).adjoint (c.coord q (ξ s)) = _
    by_cases h : p = q
    · subst h
      rw [c.adjoint_coord_self, ite_eq_left_of_eq_true _ _ (eq_self _)]
      rfl
    · rw [c.adjoint_coord_of_ne h, ite_eq_right_of_eq_false _ _ (eq_false h)]
      rfl
  hasDegree p ξ := ContinuousMap.ext fun s => c.hasDegree p (ξ s)
  dense := by
    refine (dense_span_scaledConst (X := I) c.dense).mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨ρ, ⟨_, ⟨p, a⟩, rfl⟩⟩, rfl⟩
    exact ⟨(p, ⟨fun s => ((ρ s : ℝ) : ℂ) • a,
      (Complex.continuous_ofReal.comp ρ.continuous).smul continuous_const⟩),
      ContinuousMap.ext fun s => Adjointable.map_smul _ _ _⟩

end Interval

/-! ### The standard path of a concordance -/

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- Every concordance is, up to essential embeddings of nondegenerate cycles at its two
endpoints, a path of homomorphisms on the standard module (vault
`standard_form_theorem_proof`, invariance under concordance): reduce the concordance to its
support, which is countably generated, embed the support into `C(I, Ĥ_B)` by Kasparov
stabilization, and read off the family of homomorphisms. -/
theorem Concordance.exists_standard_path (c : Concordance B) :
    ∃ (χ : HomFamily 𝒮 B (StandardModule B)) (r₀ r₁ : Cycle B),
      r₀.Nondegenerate ∧ r₁.Nondegenerate ∧
      r₀.EssEmb (c.endpoint 0) ∧ r₀.EssEmb ⟨GHilb.of (StandardModule B), χ.toFun 0⟩ ∧
      r₁.EssEmb (c.endpoint 1) ∧ r₁.EssEmb ⟨GHilb.of (StandardModule B), χ.toFun 1⟩ := by
  have hr := Cycle.red_nondegenerate c
  obtain ⟨U⟩ := kasparov_stabilization (E := (Cycle.red c).E)
    (StandardModule.coordinates B).interval (Cycle.countablyGenerated_red c).inMultiplier
  let j : EvenIsometry (C(I, B)) (Cycle.red c).E C(I, StandardModule B) :=
    U.toIsometry.comp (EvenIsometry.inl (C(I, B)) (Cycle.red c).E C(I, StandardModule B))
  let χ : HomFamily 𝒮 B (StandardModule B) :=
    HomFamily.ofHom (j.embCompacts.comp (Cycle.red c).φ)
  have hd : (Cycle.red c).EssEmb (HomFamily.concordance (H := GHilb.of (StandardModule B)) χ) :=
    ⟨j, fun f => congrArg (fun Θ : 𝒮 →⋆ᵍ 𝒦[C(I, B)](C(I, StandardModule B)) => Θ f)
      (HomFamily.toHom_ofHom (j.embCompacts.comp (Cycle.red c).φ))⟩
  exact ⟨χ, (Cycle.red c).pushforward (ev 0), (Cycle.red c).pushforward (ev 1),
    hr.pushforward _, hr.pushforward _, (Cycle.red_essEmb c).pushforward _,
    (hd.pushforward (ev 0)).trans
      (HomFamily.endpointIso (H := GHilb.of (StandardModule B)) χ 0).essEmb,
    (Cycle.red_essEmb c).pushforward _,
    (hd.pushforward (ev 1)).trans
      (HomFamily.endpointIso (H := GHilb.of (StandardModule B)) χ 1).essEmb⟩

end IndexTheory.KTheory

end
