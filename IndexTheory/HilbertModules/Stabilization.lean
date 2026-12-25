/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.ClosedStarIdeal
public import IndexTheory.HilbertModules.PolarDecomposition
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Kasparov stabilization with multiplier generators

Vault: `definitions/countable_generation_in_multiplier_module.md`,
`statements/graded_kasparov_stabilization.md` (a graded adaptation of Raeburn–Thompson,
Theorem 2.3), `proofs/graded_kasparov_stabilization_proof.md`.

* `CountablyGeneratedInMultiplier A E`: there is a sequence of adjointable maps
  `m_n ∈ 𝓛_A(A, E)` such that the elements `m_n(a)` span a dense subspace of `E`. (No multiplier
  module `M(E)` or multiplier algebra is introduced; this is the description of the vault note.)
* `CountablyGenerated A E`: ordinary countable generation, by elements `z_n` with the `z_n a`
  spanning a dense subspace; it implies countable generation in the multiplier sense
  (`CountablyGenerated.inMultiplier`, through `j_z(a) = z a`).
* `StandardCoordinates A H`: a **standard coordinate system** on a graded Hilbert `A`-module `H`,
  i.e. adjointable maps `i_p : A → H`, `p ∈ {even, odd} × ℕ`, with `i_p⋆ i_q = δ_{pq}`, `i_p`
  homogeneous of the degree of `p`, and the `i_p(a)` spanning a dense subspace. The standard module
  `Ĥ_A = ℓ̂² ⊗ A` carries such a system (`i_n(a) = ξ_n ⊗ a` for a homogeneous orthonormal basis,
  Step 2 of the vault proof), and the proof of stabilization uses nothing else about `Ĥ_A`.
* `kasparov_stabilization`: if `E` is countably generated in the multiplier sense and `H` has
  standard coordinates, there is an even unitary `E ⊕ H → H`.
* Consequences: `StandardCoordinates.unique` (any two modules with standard coordinates are
  isomorphic by an even unitary), and the examples `A_A` and `H` itself.

Plain version only.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite Filter Topology

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule A H]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G] [CompleteSpace G]
  [GradedHilbertModule A G]

/-! ### Dense spans -/

/-- A continuous linear map sends everything into a closed subspace `p` as soon as it does so on
a set with dense span. -/
lemma mem_of_dense_span {M N : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousConstSMul ℂ M] [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    {S : Set M} (hd : Dense (Submodule.span ℂ S : Set M)) {p : Submodule ℂ N}
    (hp : IsClosed (p : Set N)) (f : M →ₗ[ℂ] N) (hf : Continuous f) (hs : ∀ x ∈ S, f x ∈ p)
    (x : M) : f x ∈ p :=
  map_mem_of_mem_closure_span hp f hf hs
    (by rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]; exact hd x)

/-- Two elements of a Hilbert module agree if they have the same inner products with a set whose
span is dense. -/
lemma hinner_ext_of_dense_span {S : Set H} (hd : Dense (Submodule.span ℂ S : Set H)) {x y : H}
    (h : ∀ z ∈ S, ⟪z, x⟫_[A] = ⟪z, y⟫_[A]) : x = y := by
  refine hinner_ext (A := A) fun z => ?_
  have hspan : ∀ w ∈ Submodule.span ℂ S, ⟪w, x⟫_[A] = ⟪w, y⟫_[A] := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => exact h w hw
    | zero => simp
    | add v w _ _ hv hw => rw [hinner_add_left, hinner_add_left, hv, hw]
    | smul c w _ hw => rw [hinner_smul_left, hinner_smul_left, hw]
  exact Dense.induction hd hspan
    (isClosed_eq (continuous_id.hinner (A := A) continuous_const)
      (continuous_id.hinner (A := A) continuous_const)) z

/-! ### Countable generation -/

variable (A E) in
/-- `E` is **countably generated in the multiplier module** (vault
`countable_generation_in_multiplier_module`; Raeburn–Thompson, Definition 2.1): there is a
sequence of adjointable maps `m_n ∈ 𝓛_A(A, E)` such that
`E = closure (span {m_n(a) | n ∈ ℕ, a ∈ A})`. -/
def CountablyGeneratedInMultiplier : Prop :=
  ∃ m : ℕ → 𝓛[A](A, E), Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => m q.1 q.2) : Set E)

variable (A E) in
/-- `E` is (ordinarily) **countably generated**: there is a sequence `z_n ∈ E` such that
`E = closure (span {z_n a | n ∈ ℕ, a ∈ A})`. -/
def CountablyGenerated : Prop :=
  ∃ z : ℕ → E, Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => z q.1 <• q.2) : Set E)

open scoped ComplexOrder in
/-- A separable Hilbert space is a countably generated Hilbert `ℂ`-module. -/
lemma CountablyGenerated.of_separableSpace (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [TopologicalSpace.SeparableSpace H] :
    CountablyGenerated ℂ H := by
  refine ⟨TopologicalSpace.denseSeq H, (TopologicalSpace.denseRange_denseSeq H).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  exact Submodule.subset_span
    ⟨(n, 1), hinner_ext (A := ℂ) fun z => by rw [hinner_smul_op_right, mul_one]⟩

namespace Adjointable

variable (A) in
/-- `j_z : A → E`, `a ↦ z a`, with adjoint `x ↦ ⟨z, x⟩`. -/
def ofElement (z : E) : 𝓛[A](A, E) :=
  ⟨fun a => z <• a, fun x => ⟪z, x⟫_[A], fun a x => by
    rw [hinner_smul_op_left, hinner_self_def]⟩

@[simp] lemma ofElement_apply (z : E) (a : A) : ofElement A z a = z <• a := rfl

end Adjointable

/-- Ordinary countable generation implies countable generation in the multiplier module: the
generators `z_k` give the multipliers `j_{z_k}`. -/
lemma CountablyGenerated.inMultiplier (h : CountablyGenerated A E) :
    CountablyGeneratedInMultiplier A E := by
  obtain ⟨z, hz⟩ := h
  exact ⟨fun k => Adjointable.ofElement A (z k), hz⟩

/-- Countable generation in the multiplier module by a family indexed by any countable type. -/
lemma CountablyGeneratedInMultiplier.of_countable {ι : Type*} [Countable ι] [Nonempty ι]
    (m : ι → 𝓛[A](A, E))
    (hm : Dense (Submodule.span ℂ (Set.range fun q : ι × A => m q.1 q.2) : Set E)) :
    CountablyGeneratedInMultiplier A E := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  refine ⟨fun n => m (f n), hm.mono (Submodule.span_mono ?_)⟩
  rintro _ ⟨⟨i, a⟩, rfl⟩
  obtain ⟨n, rfl⟩ := hf i
  exact ⟨(n, a), rfl⟩

/-- `A_A` is countably generated in the multiplier module, by `id_A`. -/
lemma countablyGeneratedInMultiplier_self : CountablyGeneratedInMultiplier A A :=
  ⟨fun _ => Adjointable.id A A, by
    refine Dense.mono (Submodule.subset_span (R := ℂ)) (dense_univ.mono ?_)
    exact fun a _ => ⟨(0, a), rfl⟩⟩

/-! ### Homogeneous adjointable maps -/

/-- The sign `(-1)^d` of a degree `d` (`false` is even, `true` is odd). -/
def degreeSign (d : Bool) : ℂ := if d then -1 else 1

@[simp] lemma degreeSign_false : degreeSign false = 1 := rfl
@[simp] lemma degreeSign_true : degreeSign true = -1 := rfl

@[simp] lemma degreeSign_mul_self (d : Bool) : degreeSign d * degreeSign d = 1 := by
  cases d <;> simp

namespace Adjointable

/-- An adjointable map `s : H → G` is **homogeneous of degree `d`** if `s γ_H = (-1)^d γ_G s`. For
`s ∈ 𝓛_A(A, E)` this is `γ_E s ε_A = (-1)^d s` (vault
`countable_generation_in_multiplier_module`). -/
def HasDegree (s : 𝓛[A](H, G)) (d : Bool) : Prop :=
  ∀ x, s (gradingOp A x) = degreeSign d • gradingOp A (s x)

lemma hasDegree_false_iff {s : 𝓛[A](H, G)} : s.HasDegree false ↔ s.IsEvenMap := by
  simp [HasDegree, IsEvenMap]

/-- The adjoint of a homogeneous map is homogeneous of the same degree. -/
lemma HasDegree.adjoint {s : 𝓛[A](H, G)} {d : Bool} (hs : s.HasDegree d) (y : G) :
    s.adjoint (gradingOp A y) = degreeSign d • gradingOp A (s.adjoint y) := by
  refine hinner_ext (A := A) fun z => ?_
  have h1 : ⟪gradingOp A (s z), y⟫_[A] = degreeSign d • ⟪gradingOp A z, s.adjoint y⟫_[A] := by
    have := hs (gradingOp A z)
    rw [GradedHilbertModule.gradingOp_gradingOp] at this
    rw [← hinner_adjoint, hs z, this]
    cases d <;> simp
  rw [← hinner_adjoint, hinner_gradingOp_right, h1, hinner_smul_right, hinner_gradingOp_right]
  exact _root_.map_smul grading _ _

/-- If `g` and `i` are homogeneous of the same degree, then `g i⋆` is even. -/
lemma HasDegree.comp_adj {g : 𝓛[A](G, E)} {i : 𝓛[A](G, H)} {d : Bool} (hg : g.HasDegree d)
    (hi : i.HasDegree d) : (g.comp i.adj).IsEvenMap := fun y => by
  change g (i.adjoint (gradingOp A y)) = gradingOp A (g (i.adjoint y))
  rw [hi.adjoint, map_smul, hg, smul_smul, degreeSign_mul_self, one_smul]

lemma IsEvenMap.comp {s : 𝓛[A](H, G)} {t : 𝓛[A](E, H)} (hs : s.IsEvenMap) (ht : t.IsEvenMap) :
    (s.comp t).IsEvenMap := fun x => by
  change s (t (gradingOp A x)) = gradingOp A (s (t x))
  rw [ht, hs]

lemma IsEvenMap.add {s t : 𝓛[A](H, G)} (hs : s.IsEvenMap) (ht : t.IsEvenMap) :
    (s + t).IsEvenMap := fun x => by
  rw [add_apply, add_apply, hs, ht, _root_.map_add]

lemma IsEvenMap.smul {s : 𝓛[A](H, G)} (hs : s.IsEvenMap) (c : ℂ) : (c • s).IsEvenMap := fun x => by
  rw [smul_apply, smul_apply, hs, _root_.map_smul]

lemma isEvenMap_inl : (inl A E H).IsEvenMap := fun _ =>
  (WithCStarModule.equiv Aᵐᵒᵖ (E × H)).injective
    (Prod.ext rfl (show (0 : H) = gradingOp A (0 : H) from (_root_.map_zero _).symm))

lemma isEvenMap_inr : (inr A E H).IsEvenMap := fun _ =>
  (WithCStarModule.equiv Aᵐᵒᵖ (E × H)).injective
    (Prod.ext (show (0 : E) = gradingOp A (0 : E) from (_root_.map_zero _).symm) rfl)

/-- `Γ(m) = γ_G m γ_H` for `m ∈ 𝓛(H, G)`; it is adjointable with adjoint `γ_H m⋆ γ_G`. -/
def gradingConjMap (m : 𝓛[A](H, G)) : 𝓛[A](H, G) :=
  ⟨fun x => gradingOp A (m (gradingOp A x)), fun y => gradingOp A (m.adjoint (gradingOp A y)),
    fun x y => by
      rw [hinner_gradingOp_left, hinner_adjoint, hinner_gradingOp_left,
        Grading.grading_grading]⟩

@[simp] lemma gradingConjMap_apply (m : 𝓛[A](H, G)) (x : H) :
    gradingConjMap m x = gradingOp A (m (gradingOp A x)) := rfl

/-- The homogeneous part `(m + (-1)^d Γ(m)) / 2` of degree `d` of an adjointable map (vault
`graded_kasparov_stabilization_proof`, Step 1). -/
def homogeneousPart (d : Bool) (m : 𝓛[A](H, G)) : 𝓛[A](H, G) :=
  (2⁻¹ : ℂ) • (m + degreeSign d • gradingConjMap m)

lemma homogeneousPart_apply (d : Bool) (m : 𝓛[A](H, G)) (x : H) :
    homogeneousPart d m x = (2⁻¹ : ℂ) • (m x + degreeSign d • gradingOp A (m (gradingOp A x))) :=
  rfl

lemma hasDegree_homogeneousPart (d : Bool) (m : 𝓛[A](H, G)) : (homogeneousPart d m).HasDegree d :=
  fun x => by
    rw [homogeneousPart_apply, homogeneousPart_apply, GradedHilbertModule.gradingOp_gradingOp,
      _root_.map_smul, _root_.map_add, _root_.map_smul, GradedHilbertModule.gradingOp_gradingOp]
    cases d <;> simp only [degreeSign_false, degreeSign_true] <;> module

/-- `m` is the sum of its even and its odd part. -/
lemma homogeneousPart_add (m : 𝓛[A](H, G)) (x : H) :
    homogeneousPart false m x + homogeneousPart true m x = m x := by
  rw [homogeneousPart_apply, homogeneousPart_apply]
  simp only [degreeSign_false, degreeSign_true]
  module

/-- An adjointable map `t` with `t⋆ t = 1` preserves inner products. -/
lemma hinner_apply_of_adj_comp {t : 𝓛[A](H, G)} (h : t.adj.comp t = Adjointable.id A H)
    (x y : H) : ⟪t x, t y⟫_[A] = ⟪x, y⟫_[A] := by
  rw [hinner_adjoint]
  exact congrArg (fun r : 𝓛[A](H) => ⟪x, r y⟫_[A]) h

lemma norm_apply_of_adj_comp {t : 𝓛[A](H, G)} (h : t.adj.comp t = Adjointable.id A H) (x : H) :
    ‖t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_norm_hinner (A := A), hinner_apply_of_adj_comp h,
    ← norm_eq_sqrt_norm_hinner]

lemma norm_le_one_of_adj_comp {t : 𝓛[A](H, G)} (h : t.adj.comp t = Adjointable.id A H) :
    ‖t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact (norm_apply_of_adj_comp h x).le

lemma norm_inl_le : ‖inl A E H‖ ≤ 1 := norm_le_one_of_adj_comp (Adjointable.ext fun _ => rfl)

lemma norm_inr_le : ‖inr A E H‖ ≤ 1 := norm_le_one_of_adj_comp (Adjointable.ext fun _ => rfl)

/-- Evaluation at `x` as a continuous linear map `𝓛(H, G) → G`. -/
def evalCLM (x : H) : 𝓛[A](H, G) →L[ℂ] G :=
  LinearMap.mkContinuous
    { toFun := fun t => t x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } ‖x‖
    fun t => by rw [mul_comm]; exact norm_apply_le t x

@[simp] lemma evalCLM_apply (x : H) (t : 𝓛[A](H, G)) : evalCLM x t = t x := rfl

end Adjointable

/-! ### Standard coordinates -/

variable (A H) in
/-- A **standard coordinate system** on a graded Hilbert `A`-module `H`: adjointable maps
`i_p : A → H`, indexed by a degree and a natural number, with `i_p⋆ i_q = δ_{pq}`, `i_p`
homogeneous of the degree of `p`, and the `i_p(a)` spanning a dense subspace of `H` (vault
`graded_kasparov_stabilization_proof`, Step 2: on `Ĥ_A = ℓ̂² ⊗ A`, `i_n(a) = ξ_n ⊗ a` for a
homogeneous orthonormal basis `(ξ_n)` of `ℓ̂²`). -/
structure StandardCoordinates where
  /-- The coordinate maps `i_p : A → H`. -/
  coord : Bool × ℕ → 𝓛[A](A, H)
  adj_comp_coord : ∀ p q, (coord p).adj.comp (coord q) = if p = q then Adjointable.id A A else 0
  hasDegree : ∀ p, (coord p).HasDegree p.1
  dense : Dense (Submodule.span ℂ (Set.range fun q : (Bool × ℕ) × A => coord q.1 q.2) : Set H)

namespace StandardCoordinates

variable (c : StandardCoordinates A H)

lemma adj_comp_coord_self (p : Bool × ℕ) :
    (c.coord p).adj.comp (c.coord p) = Adjointable.id A A :=
  (c.adj_comp_coord p p).trans (by simp)

lemma adjoint_coord_self (p : Bool × ℕ) (a : A) : (c.coord p).adjoint (c.coord p a) = a :=
  congrArg (fun r : 𝓛[A](A) => r a) (c.adj_comp_coord_self p)

lemma adjoint_coord_of_ne {p q : Bool × ℕ} (h : p ≠ q) (a : A) :
    (c.coord p).adjoint (c.coord q a) = 0 := by
  have h0 : (c.coord p).adj.comp (c.coord q) = 0 := by rw [c.adj_comp_coord]; simp [h]
  exact congrArg (fun r : 𝓛[A](A) => r a) h0

lemma norm_coord_apply (p : Bool × ℕ) (a : A) : ‖c.coord p a‖ = ‖a‖ :=
  Adjointable.norm_apply_of_adj_comp (c.adj_comp_coord_self p) a

lemma norm_coord_le (p : Bool × ℕ) : ‖c.coord p‖ ≤ 1 :=
  Adjointable.norm_le_one_of_adj_comp (c.adj_comp_coord_self p)

lemma hinner_coord_self (p : Bool × ℕ) (a b : A) :
    ⟪c.coord p a, c.coord p b⟫_[A] = star a * b := by
  rw [Adjointable.hinner_adjoint, adjoint_coord_self, hinner_self_def]

lemma hinner_coord_of_ne {p q : Bool × ℕ} (h : p ≠ q) (a b : A) :
    ⟪c.coord p a, c.coord q b⟫_[A] = 0 := by
  rw [Adjointable.hinner_adjoint, c.adjoint_coord_of_ne h, hinner_zero_right]

/-- A module with standard coordinates is countably generated in the multiplier module. -/
lemma countablyGeneratedInMultiplier (c : StandardCoordinates A H) :
    CountablyGeneratedInMultiplier A H :=
  .of_countable c.coord c.dense

end StandardCoordinates

/-! ### The stabilization theorem -/

namespace Stabilization

open Adjointable

variable (c : StandardCoordinates A H) (m : ℕ → 𝓛[A](A, E))

/-- The homogeneous generator placed at the index `p = (d, n)`: the part of degree `d` of `m_k`,
where `n` is the code of a pair `(k, j)`. Thus every homogeneous part of every `m_k` occurs at
infinitely many indices of its degree. -/
def gen (p : Bool × ℕ) : 𝓛[A](A, E) := homogeneousPart p.1 (m (Nat.unpair p.2).1)

lemma hasDegree_gen (p : Bool × ℕ) : (gen m p).HasDegree p.1 := hasDegree_homogeneousPart _ _

lemma gen_pair (d : Bool) (k j : ℕ) : gen m (d, Nat.pair k j) = homogeneousPart d (m k) := by
  rw [gen, Nat.unpair_pair]

/-- The weight `λ_p = 2⁻ⁿ / (1 + ‖g_p‖)` of the `p`-th summand, `p = (d, n)`. -/
def weight (p : Bool × ℕ) : ℂ := (2⁻¹ : ℂ) ^ p.2 * ((1 + ‖gen m p‖ : ℝ)⁻¹ : ℝ)

lemma weight_ne_zero (p : Bool × ℕ) : weight m p ≠ 0 := by
  have : (0 : ℝ) < 1 + ‖gen m p‖ := by positivity
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Complex.ofReal_ne_zero.2 (inv_ne_zero this.ne'))

lemma norm_weight (p : Bool × ℕ) : ‖weight m p‖ = (1 / 2) ^ p.2 * (1 + ‖gen m p‖)⁻¹ := by
  have : (0 : ℝ) ≤ (1 + ‖gen m p‖)⁻¹ := by positivity
  rw [weight, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg this]
  simp

/-- The `p`-th summand `λ_p (g_p i_p⋆, 2⁻ⁿ i_p i_p⋆)` of the operator `s : H → E ⊕ H`. -/
def summand (p : Bool × ℕ) : 𝓛[A](H, E ⊕[A] H) :=
  weight m p • ((inl A E H).comp ((gen m p).comp (c.coord p).adj) +
    (2⁻¹ : ℂ) ^ p.2 • (inr A E H).comp ((c.coord p).comp (c.coord p).adj))

lemma summand_apply (p : Bool × ℕ) (x : H) :
    summand c m p x = weight m p • (inl A E H (gen m p ((c.coord p).adjoint x)) +
      (2⁻¹ : ℂ) ^ p.2 • inr A E H (c.coord p ((c.coord p).adjoint x))) := rfl

lemma norm_summand_le (p : Bool × ℕ) : ‖summand c m p‖ ≤ (1 / 2) ^ p.2 := by
  have h1 : ‖(inl A E H).comp ((gen m p).comp (c.coord p).adj)‖ ≤ ‖gen m p‖ :=
    calc ‖(inl A E H).comp ((gen m p).comp (c.coord p).adj)‖
        ≤ ‖inl A E H‖ * (‖gen m p‖ * ‖(c.coord p).adj‖) :=
          (norm_comp_le _ _).trans (by gcongr; exact norm_comp_le _ _)
      _ ≤ 1 * (‖gen m p‖ * 1) := by
          gcongr
          · exact norm_inl_le
          · rw [norm_adj]; exact c.norm_coord_le p
      _ = ‖gen m p‖ := by ring
  have h2 : ‖(2⁻¹ : ℂ) ^ p.2 • (inr A E H).comp ((c.coord p).comp (c.coord p).adj)‖ ≤ 1 := by
    have h3 : ‖(inr A E H).comp ((c.coord p).comp (c.coord p).adj)‖ ≤ 1 :=
      calc ‖(inr A E H).comp ((c.coord p).comp (c.coord p).adj)‖
          ≤ ‖inr A E H‖ * (‖c.coord p‖ * ‖(c.coord p).adj‖) :=
            (norm_comp_le _ _).trans (by gcongr; exact norm_comp_le _ _)
        _ ≤ 1 * (1 * 1) := by
            gcongr
            · exact norm_inr_le
            · exact c.norm_coord_le p
            · rw [norm_adj]; exact c.norm_coord_le p
        _ = 1 := by ring
    rw [norm_smul, norm_pow]
    have h4 : ‖(2⁻¹ : ℂ)‖ ^ p.2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simp; norm_num)
    calc ‖(2⁻¹ : ℂ)‖ ^ p.2 * ‖(inr A E H).comp ((c.coord p).comp (c.coord p).adj)‖
        ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  have hpos : (0 : ℝ) < 1 + ‖gen m p‖ := by positivity
  rw [summand, norm_smul, norm_weight]
  calc (1 / 2) ^ p.2 * (1 + ‖gen m p‖)⁻¹ * ‖(inl A E H).comp ((gen m p).comp (c.coord p).adj) +
        (2⁻¹ : ℂ) ^ p.2 • (inr A E H).comp ((c.coord p).comp (c.coord p).adj)‖
      ≤ (1 / 2) ^ p.2 * (1 + ‖gen m p‖)⁻¹ * (‖gen m p‖ + 1) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (1 / 2) ^ p.2 := by field_simp; ring

lemma summable_summand : Summable (summand c m) := by
  refine Summable.of_norm_bounded (g := fun p : Bool × ℕ => (1 / 2 : ℝ) ^ p.2) ?_
    (norm_summand_le c m)
  refine (summable_prod_of_nonneg fun p => by positivity).2 ⟨fun _ => summable_geometric_two, ?_⟩
  exact (hasSum_fintype _).summable

lemma isEvenMap_summand (p : Bool × ℕ) : (summand c m p).IsEvenMap :=
  ((isEvenMap_inl.comp ((hasDegree_gen m p).comp_adj (c.hasDegree p))).add
    ((isEvenMap_inr.comp ((c.hasDegree p).comp_adj (c.hasDegree p))).smul _)).smul _

/-- The operator `s = ∑_p λ_p (g_p i_p⋆, 2⁻ⁿ i_p i_p⋆) ∈ 𝓛(H, E ⊕ H)` (vault
`graded_kasparov_stabilization_proof`, Step 3). -/
def op : 𝓛[A](H, E ⊕[A] H) := ∑' p, summand c m p

lemma hasSum_op_apply (x : H) : HasSum (fun p => summand c m p x) (op c m x) :=
  (evalCLM x).hasSum (summable_summand c m).hasSum

lemma isEvenMap_op : (op c m).IsEvenMap := fun x => by
  have h1 := hasSum_op_apply c m (gradingOp A x)
  have h2 := (⟨gradingOp A, continuous_gradingOp⟩ : (E ⊕[A] H) →L[ℂ] (E ⊕[A] H)).hasSum
    (hasSum_op_apply c m x)
  have hfun : (fun p => summand c m p (gradingOp A x)) =
      fun p => gradingOp A (summand c m p x) := funext fun p => isEvenMap_summand c m p x
  rw [hfun] at h1
  exact h1.unique h2

/-- `s(i_q(a)) = λ_q (g_q(a), 2⁻ⁿ i_q(a))`. -/
lemma op_coord (q : Bool × ℕ) (a : A) :
    op c m (c.coord q a) =
      weight m q • (inl A E H (gen m q a) + (2⁻¹ : ℂ) ^ q.2 • inr A E H (c.coord q a)) := by
  have h : ∀ p, p ≠ q → summand c m p (c.coord q a) = 0 := fun p hp => by
    rw [summand_apply, c.adjoint_coord_of_ne hp, map_zero, map_zero, map_zero, map_zero,
      smul_zero, add_zero, smul_zero]
  have h1 := (hasSum_op_apply c m (c.coord q a)).unique (hasSum_single q h)
  rw [h1, summand_apply, c.adjoint_coord_self]

/-- The closure of the range of `s`. -/
def rangeClosure : Submodule ℂ (E ⊕[A] H) :=
  (LinearMap.range (op c m).toLinearMap).topologicalClosure

lemma isClosed_rangeClosure : IsClosed (rangeClosure c m : Set (E ⊕[A] H)) :=
  Submodule.isClosed_topologicalClosure _

lemma mem_rangeClosure_iff {y : E ⊕[A] H} :
    y ∈ rangeClosure c m ↔ y ∈ closure (Set.range (op c m)) := by
  rw [rangeClosure, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  rfl

/-- `(g_q(a), 2⁻ⁿ i_q(a))` lies in the range of `s`. -/
lemma mem_range_op (q : Bool × ℕ) (a : A) :
    inl A E H (gen m q a) + (2⁻¹ : ℂ) ^ q.2 • inr A E H (c.coord q a) ∈
      LinearMap.range (op c m).toLinearMap := by
  have h : (weight m q)⁻¹ • op c m (c.coord q a) =
      inl A E H (gen m q a) + (2⁻¹ : ℂ) ^ q.2 • inr A E H (c.coord q a) := by
    rw [op_coord, inv_smul_smul₀ (weight_ne_zero m q)]
  rw [← h]
  exact Submodule.smul_mem _ _ ⟨c.coord q a, rfl⟩

/-- `(g(a), 0)` lies in the closure of the range of `s` for every homogeneous part `g` of a
generator: `g` occurs at the indices `(d, ⟨k, j⟩)`, `j → ∞`, and
`(g(a), 2⁻ⁿ i(a)) → (g(a), 0)` along them. -/
lemma inl_homogeneousPart_mem (d : Bool) (k : ℕ) (a : A) :
    inl A E H (homogeneousPart d (m k) a) ∈ rangeClosure c m := by
  rw [mem_rangeClosure_iff]
  refine mem_closure_of_tendsto (f := fun j : ℕ => inl A E H (homogeneousPart d (m k) a) +
      (2⁻¹ : ℂ) ^ Nat.pair k j • inr A E H (c.coord (d, Nat.pair k j) a)) (b := atTop) ?_
    (Eventually.of_forall fun j => ?_)
  · have hzero : Tendsto (fun j : ℕ =>
        (2⁻¹ : ℂ) ^ Nat.pair k j • inr A E H (c.coord (d, Nat.pair k j) a)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun j : ℕ => (1 / 2 : ℝ) ^ j * ‖a‖) (fun j => ?_) ?_
      · rw [norm_smul, norm_pow]
        have h1 : ‖inr A E H (c.coord (d, Nat.pair k j) a)‖ ≤ ‖a‖ :=
          calc ‖inr A E H (c.coord (d, Nat.pair k j) a)‖
              ≤ ‖inr A E H‖ * ‖c.coord (d, Nat.pair k j) a‖ := norm_apply_le _ _
            _ ≤ 1 * ‖a‖ := by
                rw [c.norm_coord_apply]
                exact mul_le_mul_of_nonneg_right norm_inr_le (norm_nonneg a)
            _ = ‖a‖ := one_mul _
        have h2 : ‖(2⁻¹ : ℂ)‖ ^ Nat.pair k j ≤ (1 / 2 : ℝ) ^ j := by
          have : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by simp
          rw [this]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.right_le_pair k j)
        exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_const ‖a‖
        rwa [zero_mul] at this
    have := (tendsto_const_nhds (x := inl A E H (homogeneousPart d (m k) a))).add hzero
    rwa [add_zero] at this
  · have := mem_range_op c m (d, Nat.pair k j) a
    rw [gen_pair] at this
    exact this

/-- `E ⊕ 0` lies in the closure of the range of `s`. -/
lemma inl_mem (hm : Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => m q.1 q.2) : Set E))
    (e : E) : inl A E H e ∈ rangeClosure c m := by
  refine mem_of_dense_span hm (isClosed_rangeClosure c m) (inl A E H).toLinearMap
    (inl A E H).continuous ?_ e
  rintro _ ⟨⟨k, a⟩, rfl⟩
  change inl A E H (m k a) ∈ rangeClosure c m
  rw [← homogeneousPart_add (m k) a, Adjointable.map_add]
  exact add_mem (inl_homogeneousPart_mem c m false k a) (inl_homogeneousPart_mem c m true k a)

/-- `0 ⊕ H` lies in the closure of the range of `s`. -/
lemma inr_mem (hm : Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => m q.1 q.2) : Set E))
    (h : H) : inr A E H h ∈ rangeClosure c m := by
  refine mem_of_dense_span c.dense (isClosed_rangeClosure c m) (inr A E H).toLinearMap
    (inr A E H).continuous ?_ h
  rintro _ ⟨⟨q, a⟩, rfl⟩
  change inr A E H (c.coord q a) ∈ rangeClosure c m
  have h1 : inl A E H (gen m q a) + (2⁻¹ : ℂ) ^ q.2 • inr A E H (c.coord q a) ∈
      rangeClosure c m :=
    Submodule.le_topologicalClosure _ (mem_range_op c m q a)
  have h2 := Submodule.smul_mem _ (((2⁻¹ : ℂ) ^ q.2)⁻¹)
    (Submodule.sub_mem _ h1 (inl_mem c m hm (gen m q a)))
  rwa [add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ (by norm_num))] at h2

/-- `s` has dense range. -/
lemma denseRange_op
    (hm : Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => m q.1 q.2) : Set E)) :
    DenseRange (op c m) := fun y => by
  rw [← mem_rangeClosure_iff]
  have hy : y = inl A E H y.1 + inr A E H y.2 :=
    (WithCStarModule.equiv Aᵐᵒᵖ (E × H)).injective
      (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [hy]
  exact add_mem (inl_mem c m hm y.1) (inr_mem c m hm y.2)

/-- `s⋆(0, i_q(a))` is a nonzero multiple of `i_q(a)`. -/
lemma adjoint_op_inr_coord (q : Bool × ℕ) (a : A) :
    (op c m).adjoint (inr A E H (c.coord q a)) =
      star (weight m q * (2⁻¹ : ℂ) ^ q.2) • c.coord q a := by
  refine hinner_ext_of_dense_span (A := A) c.dense ?_
  rintro _ ⟨⟨p, b⟩, rfl⟩
  change ⟪c.coord p b, (op c m).adjoint (inr A E H (c.coord q a))⟫_[A] =
    ⟪c.coord p b, star (weight m q * (2⁻¹ : ℂ) ^ q.2) • c.coord q a⟫_[A]
  have hinl : ∀ (e : E) (h : H), ⟪inl A E H e, inr A E H h⟫_[A] = 0 := fun e h => by
    rw [hinner_adjoint]
    exact hinner_zero_right e
  have hinr : ∀ h h' : H, ⟪inr A E H h, inr A E H h'⟫_[A] = ⟪h, h'⟫_[A] := fun h h' => by
    rw [hinner_adjoint]
    rfl
  rw [← hinner_adjoint, op_coord, hinner_smul_left, hinner_add_left, hinl, zero_add,
    hinner_smul_left, hinr, hinner_smul_right]
  by_cases hpq : p = q
  · subst hpq
    rw [smul_smul, star_mul']
  · rw [c.hinner_coord_of_ne hpq, smul_zero, smul_zero, smul_zero]

/-- `s⋆` has dense range. -/
lemma denseRange_adj_op : DenseRange (op c m).adj := by
  have hsub : (Submodule.span ℂ (Set.range fun q : (Bool × ℕ) × A => c.coord q.1 q.2) : Set H) ⊆
      Set.range (op c m).adj := by
    have : Submodule.span ℂ (Set.range fun q : (Bool × ℕ) × A => c.coord q.1 q.2) ≤
        LinearMap.range (op c m).adj.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨q, a⟩, rfl⟩
      have hne : star (weight m q * (2⁻¹ : ℂ) ^ q.2) ≠ 0 :=
        star_ne_zero.2 (mul_ne_zero (weight_ne_zero m q) (pow_ne_zero _ (by norm_num)))
      have h := Submodule.smul_mem (LinearMap.range (op c m).adj.toLinearMap)
        (star (weight m q * (2⁻¹ : ℂ) ^ q.2))⁻¹ ⟨inr A E H (c.coord q a), rfl⟩
      rw [toLinearMap_apply, adj_apply, adjoint_op_inr_coord, inv_smul_smul₀ hne] at h
      exact h
    exact this
  exact c.dense.mono hsub

/-- The even unitary `E ⊕ H → H` of Kasparov stabilization for the generators `m`: the inverse
of the unitary part of the polar decomposition of `s` (vault
`graded_kasparov_stabilization_proof`, Step 4). -/
def unitary (hm : Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => m q.1 q.2) : Set E)) :
    EvenUnitary A (E ⊕[A] H) H :=
  (Adjointable.polarUnitary (op c m) (denseRange_op c m hm) (denseRange_adj_op c m)
    (isEvenMap_op c m)).symm

end Stabilization

/-- **Kasparov stabilization with multiplier generators** (vault
`graded_kasparov_stabilization`; a graded adaptation of Raeburn–Thompson, Theorem 2.3). Let `E`
be a graded Hilbert `A`-module that is countably generated in the multiplier module, and `H` a
graded Hilbert `A`-module with a standard coordinate system (such as the standard module `Ĥ_A`).
Then there is an even unitary `E ⊕ H → H`. No `σ`-unitality of `A` is needed, and the generators
need not be homogeneous. -/
theorem kasparov_stabilization (c : StandardCoordinates A H)
    (hE : CountablyGeneratedInMultiplier A E) : Nonempty (EvenUnitary A (E ⊕[A] H) H) := by
  obtain ⟨m, hm⟩ := hE
  exact ⟨Stabilization.unitary c m hm⟩

/-- Kasparov stabilization for an (ordinarily) countably generated module. -/
theorem kasparov_stabilization_of_countablyGenerated (c : StandardCoordinates A H)
    (hE : CountablyGenerated A E) : Nonempty (EvenUnitary A (E ⊕[A] H) H) :=
  kasparov_stabilization c hE.inMultiplier

/-- `A ⊕ H ≅ H` for every graded C⋆-algebra `A`, unital or not. -/
theorem kasparov_stabilization_self (c : StandardCoordinates A H) :
    Nonempty (EvenUnitary A (A ⊕[A] H) H) :=
  kasparov_stabilization c countablyGeneratedInMultiplier_self

/-- A graded Hilbert module with standard coordinates is unique up to an even unitary: if `H` and
`H'` both carry standard coordinates, then `H ≅ H' ⊕ H ≅ H ⊕ H' ≅ H'`. In particular the
standard module `Ĥ_A` is characterized by its coordinates. -/
theorem StandardCoordinates.unique (c : StandardCoordinates A H) (c' : StandardCoordinates A G) :
    Nonempty (EvenUnitary A H G) := by
  obtain ⟨U⟩ := kasparov_stabilization c c'.countablyGeneratedInMultiplier
  obtain ⟨V⟩ := kasparov_stabilization c' c.countablyGeneratedInMultiplier
  exact ⟨(U.symm.trans (EvenUnitary.sumComm A G H)).trans V⟩

end IndexTheory.HilbertModules

end
