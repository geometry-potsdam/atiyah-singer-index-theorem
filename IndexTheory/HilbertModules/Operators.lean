/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import IndexTheory.CStarAlgebra.ClosedStarIdeal

@[expose] public section

/-!
# Adjointable and compact operators on (graded) Hilbert modules

Vault: `definitions/lance_adjointable_and_compact_operators.md`,
`propositions/lance_adjointable_maps_form_c_star_algebra.md`,
`definitions/adjointable_and_compact_operators.md`,
`propositions/grading_on_operator_algebras.md`.

* `𝓛[A](E, F)` (`Adjointable A E F`): Lance's adjointable maps, i.e. maps `t : E → F` for which
  there is `t⋆ : F → E` with `⟨t x, y⟩ = ⟨x, t⋆ y⟩`. The adjoint is stored as data but is
  unique (`Adjointable.ext`).
* Adjointable maps are `A`-linear and bounded (`Adjointable.toLinearMap`,
  `Adjointable.continuous`, the latter via the closed graph theorem). The norm on `𝓛[A](E, F)` is
  the operator norm, transported from `E →L[ℂ] F`.
* `𝓛[A](E)` is a (unital) C⋆-algebra: the C⋆-identity (`instCStarRing`) and completeness
  (`instCompleteSpace`) follow Lance, via Cauchy–Schwarz (`norm_hinner_le`) and `‖t⋆‖ = ‖t‖`
  (`norm_adj`).
* `θ x y : 𝓛[A](F, E)`, `z ↦ x ⟨y, z⟩`, and `compactOperators A E F = 𝒦(F, E)`, the closed linear
  span of the `θ`'s. It absorbs adjointable maps on both sides (`comp_mem_compactOperators_left`,
  `comp_mem_compactOperators_right`), so `𝒦[A](E)` is a closed ⋆-ideal of `𝓛[A](E)`
  (`ClosedStarIdeal`), hence a C⋆-algebra.
* For graded `E`: the grading `T ↦ γ_E T γ_E` on `𝓛[A](E)` and its restriction to `𝒦[A](E)`.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

/-- Lance's **adjointable maps** `𝓛(E, F)`: maps `t : E → F` with a map `t⋆ : F → E` such that
`⟨t x, y⟩ = ⟨x, t⋆ y⟩`. -/
structure Adjointable (A E F : Type*) [Inner Aᵐᵒᵖ E] [Inner Aᵐᵒᵖ F] where
  /-- The map `t`. -/
  toFun : E → F
  /-- The adjoint `t⋆`. -/
  adjoint : F → E
  hinner_adjoint' : ∀ x y, ⟪toFun x, y⟫_[A] = ⟪x, adjoint y⟫_[A]

@[inherit_doc] scoped notation "𝓛[" A "](" E ", " F ")" => Adjointable A E F
/-- `𝓛(E) = 𝓛(E, E)`. -/
scoped notation "𝓛[" A "](" E ")" => Adjointable A E E

namespace Adjointable

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]

instance : FunLike 𝓛[A](E, F) E F where
  coe t := t.toFun
  coe_injective := by
    rintro ⟨s, s', hs⟩ ⟨t, t', ht⟩ (rfl : s = t)
    -- the adjoint is unique by nondegeneracy
    have : s' = t' := funext fun y => hinner_ext (A := A) fun x => by rw [← hs, ht]
    subst this; rfl

lemma hinner_adjoint (t : 𝓛[A](E, F)) (x : E) (y : F) : ⟪t x, y⟫_[A] = ⟪x, t.adjoint y⟫_[A] :=
  t.hinner_adjoint' x y

lemma adjoint_hinner (t : 𝓛[A](E, F)) (x : E) (y : F) : ⟪t.adjoint y, x⟫_[A] = ⟪y, t x⟫_[A] := by
  rw [← star_hinner, ← hinner_adjoint, star_hinner]

@[ext] lemma ext {s t : 𝓛[A](E, F)} (h : ∀ x, s x = t x) : s = t := DFunLike.ext _ _ h

@[simp] lemma coe_mk (f : E → F) (f' : F → E) (h) : ⇑(⟨f, f', h⟩ : 𝓛[A](E, F)) = f := rfl

/-! #### Adjointable maps are linear, `A`-linear and bounded -/

lemma map_add (t : 𝓛[A](E, F)) (x y : E) : t (x + y) = t x + t y :=
  hinner_ext_left (A := A) fun z => by simp [hinner_adjoint]

lemma map_smul (t : 𝓛[A](E, F)) (c : ℂ) (x : E) : t (c • x) = c • t x :=
  hinner_ext_left (A := A) fun z => by simp [hinner_adjoint]

/-- Adjointable maps are complex-linear, so Mathlib's `map_add`, `map_sum`, `map_sub`, … apply. -/
instance : LinearMapClass 𝓛[A](E, F) ℂ E F where
  map_add t := t.map_add
  map_smulₛₗ t := t.map_smul

lemma map_neg (t : 𝓛[A](E, F)) (x : E) : t (-x) = -t x :=
  hinner_ext_left (A := A) fun z => by simp [hinner_adjoint]

/-- Adjointable maps are `A`-linear: `t (x a) = t(x) a`. -/
lemma map_smul_op (t : 𝓛[A](E, F)) (x : E) (a : A) : t (x <• a) = t x <• a :=
  hinner_ext_left (A := A) fun z => by simp [hinner_adjoint]

/-- The underlying complex-linear map of an adjointable map. -/
def toLinearMap (t : 𝓛[A](E, F)) : E →ₗ[ℂ] F where
  toFun := t
  map_add' := t.map_add
  map_smul' := t.map_smul

@[simp] lemma toLinearMap_apply (t : 𝓛[A](E, F)) (x : E) : t.toLinearMap x = t x := rfl

lemma toLinearMap_injective : Function.Injective (toLinearMap : 𝓛[A](E, F) → E →ₗ[ℂ] F) :=
  fun _ _ h => ext fun x => LinearMap.congr_fun h x

variable [CompleteSpace E] [CompleteSpace F]

/-- Adjointable maps between Hilbert modules are bounded (closed graph theorem). -/
lemma continuous (t : 𝓛[A](E, F)) : Continuous t := by
  refine LinearMap.continuous_of_isClosed_graph t.toLinearMap ?_
  have hgraph : (t.toLinearMap.graph : Set (E × F)) =
      ⋂ z : F, {p : E × F | ⟪p.2, z⟫_[A] = ⟪p.1, t.adjoint z⟫_[A]} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, toLinearMap_apply, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro rfl z; exact hinner_adjoint t x z
    · intro h; exact hinner_ext_left (A := A) fun z => by rw [h z, hinner_adjoint]
  rw [hgraph]
  refine isClosed_iInter fun z => isClosed_eq ?_ ?_
  · exact continuous_unop.comp
      (CStarModule.continuous_inner.comp (continuous_snd.prodMk continuous_const))
  · exact continuous_unop.comp
      (CStarModule.continuous_inner.comp (continuous_fst.prodMk continuous_const))

/-- An adjointable map as a bounded linear map. -/
def toCLM (t : 𝓛[A](E, F)) : E →L[ℂ] F := ⟨t.toLinearMap, t.continuous⟩

@[simp] lemma toCLM_apply (t : 𝓛[A](E, F)) (x : E) : t.toCLM x = t x := rfl

lemma toCLM_injective : Function.Injective (toCLM : 𝓛[A](E, F) → E →L[ℂ] F) :=
  fun _ _ h => ext fun x => congr($h x)

end Adjointable

/-! ### Algebraic structure -/

namespace Adjointable

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]

instance : Zero 𝓛[A](E, F) := ⟨⟨0, 0, fun _ _ => by simp⟩⟩

instance : Add 𝓛[A](E, F) :=
  ⟨fun s t => ⟨s + t, s.adjoint + t.adjoint, fun x y => by simp [hinner_adjoint]⟩⟩

instance : Neg 𝓛[A](E, F) := ⟨fun t => ⟨-t, -t.adjoint, fun x y => by simp [hinner_adjoint]⟩⟩

instance : Sub 𝓛[A](E, F) :=
  ⟨fun s t => ⟨s - t, s.adjoint - t.adjoint, fun x y => by simp [hinner_adjoint]⟩⟩

instance : SMul ℂ 𝓛[A](E, F) :=
  ⟨fun c t => ⟨c • ⇑t, star c • t.adjoint, fun x y => by simp [hinner_adjoint]⟩⟩

instance : SMul ℕ 𝓛[A](E, F) := ⟨fun n t => (n : ℂ) • t⟩
instance : SMul ℤ 𝓛[A](E, F) := ⟨fun n t => (n : ℂ) • t⟩

@[simp] lemma zero_apply (x : E) : (0 : 𝓛[A](E, F)) x = 0 := rfl
@[simp] lemma add_apply (s t : 𝓛[A](E, F)) (x : E) : (s + t) x = s x + t x := rfl
@[simp] lemma neg_apply (t : 𝓛[A](E, F)) (x : E) : (-t) x = -t x := rfl
@[simp] lemma sub_apply (s t : 𝓛[A](E, F)) (x : E) : (s - t) x = s x - t x := rfl
@[simp] lemma smul_apply (c : ℂ) (t : 𝓛[A](E, F)) (x : E) : (c • t) x = c • t x := rfl

instance : AddCommGroup 𝓛[A](E, F) :=
  toLinearMap_injective.addCommGroup _ (by ext; rfl) (fun _ _ => by ext; rfl)
    (fun _ => by ext; rfl) (fun _ _ => by ext; rfl)
    (fun t n => by ext x; exact Nat.cast_smul_eq_nsmul ℂ n (t x))
    (fun t n => by ext x; exact Int.cast_smul_eq_zsmul ℂ n (t x))

/-- `t ↦ t.toLinearMap` as an additive homomorphism. -/
def toLinearMapAddHom : 𝓛[A](E, F) →+ (E →ₗ[ℂ] F) where
  toFun := toLinearMap
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℂ 𝓛[A](E, F) :=
  toLinearMap_injective.module ℂ toLinearMapAddHom (fun _ _ => rfl)

/-- Finite sums of adjointable maps are evaluated termwise. -/
lemma sum_apply {ι : Type*} (s : Finset ι) (t : ι → 𝓛[A](E, F)) (x : E) :
    (∑ i ∈ s, t i) x = ∑ i ∈ s, t i x :=
  (congrArg (fun f : E →ₗ[ℂ] F => f x) (map_sum toLinearMapAddHom t s)).trans
    (LinearMap.sum_apply s (fun i => (t i).toLinearMap) x)

/-! The adjoint of a sum, a multiple, … -/

@[simp] lemma adjoint_zero : (0 : 𝓛[A](E, F)).adjoint = 0 := rfl
@[simp] lemma adjoint_add (s t : 𝓛[A](E, F)) : (s + t).adjoint = s.adjoint + t.adjoint := rfl
@[simp] lemma adjoint_neg (t : 𝓛[A](E, F)) : (-t).adjoint = -t.adjoint := rfl
@[simp] lemma adjoint_sub (s t : 𝓛[A](E, F)) : (s - t).adjoint = s.adjoint - t.adjoint := rfl
@[simp] lemma adjoint_smul (c : ℂ) (t : 𝓛[A](E, F)) :
    (c • t).adjoint = star c • t.adjoint := rfl

/-- The adjoint `t ↦ t⋆ : 𝓛(E, F) → 𝓛(F, E)`. -/
def adj (t : 𝓛[A](E, F)) : 𝓛[A](F, E) := ⟨t.adjoint, t, fun y x => adjoint_hinner t x y⟩

@[simp] lemma adj_apply (t : 𝓛[A](E, F)) (y : F) : t.adj y = t.adjoint y := rfl
@[simp] lemma adj_adj (t : 𝓛[A](E, F)) : t.adj.adj = t := rfl

/-- Composition of adjointable maps. -/
def comp (s : 𝓛[A](F, G)) (t : 𝓛[A](E, F)) : 𝓛[A](E, G) :=
  ⟨s ∘ t, t.adjoint ∘ s.adjoint, fun x z => by simp [hinner_adjoint]⟩

@[simp] lemma comp_apply (s : 𝓛[A](F, G)) (t : 𝓛[A](E, F)) (x : E) : s.comp t x = s (t x) := rfl

@[simp] lemma adjoint_comp (s : 𝓛[A](F, G)) (t : 𝓛[A](E, F)) :
    (s.comp t).adjoint = t.adjoint ∘ s.adjoint := rfl

variable (A E) in
/-- The identity. -/
def id : 𝓛[A](E) := ⟨_root_.id, _root_.id, fun _ _ => rfl⟩

@[simp] lemma id_apply (x : E) : id A E x = x := rfl

/-! #### `𝓛(E)` is a ring with involution and a complex ⋆-algebra -/

instance : One 𝓛[A](E) := ⟨id A E⟩
instance : Mul 𝓛[A](E) := ⟨comp⟩
instance : Pow 𝓛[A](E) ℕ := ⟨fun t n => npowRec n t⟩
instance : NatCast 𝓛[A](E) := ⟨fun n => (n : ℂ) • (1 : 𝓛[A](E))⟩
instance : IntCast 𝓛[A](E) := ⟨fun n => (n : ℂ) • (1 : 𝓛[A](E))⟩
instance : Star 𝓛[A](E) := ⟨adj⟩

@[simp] lemma one_apply (x : E) : (1 : 𝓛[A](E)) x = x := rfl
@[simp] lemma mul_apply (s t : 𝓛[A](E)) (x : E) : (s * t) x = s (t x) := rfl
@[simp] lemma star_apply (t : 𝓛[A](E)) (x : E) : (star t) x = t.adjoint x := rfl
@[simp] lemma adjoint_one : (1 : 𝓛[A](E)).adjoint = _root_.id := rfl
@[simp] lemma adjoint_mul (s t : 𝓛[A](E)) : (s * t).adjoint = t.adjoint ∘ s.adjoint := rfl
@[simp] lemma adjoint_star (t : 𝓛[A](E)) : (star t).adjoint = t := rfl

instance : Ring 𝓛[A](E) :=
  toLinearMap_injective.ring _ (by ext; rfl) (by ext; rfl) (fun _ _ => by ext; rfl)
    (fun _ _ => by ext; rfl) (fun _ => by ext; rfl) (fun _ _ => by ext; rfl)
    (fun n t => by ext x; exact Nat.cast_smul_eq_nsmul ℂ n (t x))
    (fun n t => by ext x; exact Int.cast_smul_eq_zsmul ℂ n (t x))
    (fun t n => by
      induction n with
      | zero => ext; rfl
      | succ n ih =>
        rw [pow_succ, ← ih]
        ext; rfl)
    (fun n => by
      ext x; change (n : ℂ) • x = _
      rw [natCast_apply_eq_smul, Nat.cast_smul_eq_nsmul])
    (fun n => by
      ext x; change (n : ℂ) • x = _
      rw [intCast_apply_eq_smul, Int.cast_smul_eq_zsmul])

instance : Algebra ℂ 𝓛[A](E) :=
  Algebra.ofModule (fun _ _ _ => by ext; rfl) (fun c s t => by ext; simp [s.map_smul])

instance : StarRing 𝓛[A](E) where
  star_involutive _ := rfl
  star_mul _ _ := rfl
  star_add _ _ := rfl

instance : StarModule ℂ 𝓛[A](E) where
  star_smul _ _ := by ext; rfl

/-! #### The norm: operator norm -/

variable [CompleteSpace E] [CompleteSpace F]

/-- `toCLM` as a linear map. -/
def toCLMₗ : 𝓛[A](E, F) →ₗ[ℂ] (E →L[ℂ] F) where
  toFun := toCLM
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator norm on `𝓛(E, F)`, transported from `E →L[ℂ] F`. -/
noncomputable instance : NormedAddCommGroup 𝓛[A](E, F) :=
  NormedAddCommGroup.induced _ _ (toCLMₗ : 𝓛[A](E, F) →ₗ[ℂ] (E →L[ℂ] F)) toCLM_injective

noncomputable instance : NormedSpace ℂ 𝓛[A](E, F) :=
  NormedSpace.induced ℂ _ _ (toCLMₗ : 𝓛[A](E, F) →ₗ[ℂ] (E →L[ℂ] F))

lemma norm_def (t : 𝓛[A](E, F)) : ‖t‖ = ‖t.toCLM‖ := rfl

lemma norm_apply_le (t : 𝓛[A](E, F)) (x : E) : ‖t x‖ ≤ ‖t‖ * ‖x‖ := t.toCLM.le_opNorm x

noncomputable instance : NormedRing 𝓛[A](E) :=
  { (inferInstance : Ring 𝓛[A](E)), (inferInstance : NormedAddCommGroup 𝓛[A](E)) with
  norm_mul_le s t := by
    simp only [norm_def]
    exact (s.toCLM.opNorm_comp_le t.toCLM :) }

noncomputable instance : NormedAlgebra ℂ 𝓛[A](E) :=
  { (inferInstance : Algebra ℂ 𝓛[A](E)) with norm_smul_le := fun c t => norm_smul_le c t }

/-- Cauchy–Schwarz for the `A`-valued inner product: `‖⟨x, y⟩‖ ≤ ‖x‖ ‖y‖`. -/
lemma norm_hinner_le (x y : E) : ‖⟪x, y⟫_[A]‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← norm_op, op_hinner]
  exact CStarModule.norm_inner_le (A := Aᵐᵒᵖ) E

/-- `‖t x‖² ≤ ‖x‖ ‖t⋆ t x‖`. -/
lemma norm_apply_sq_le (t : 𝓛[A](E, F)) (x : E) : ‖t x‖ ^ 2 ≤ ‖x‖ * ‖t.adjoint (t x)‖ := by
  rw [norm_sq_eq_norm_hinner (A := A), hinner_adjoint]
  exact norm_hinner_le _ _

/-- `‖t⋆‖ ≤ ‖t‖`. -/
lemma norm_adj_le (t : 𝓛[A](E, F)) : ‖t.adj‖ ≤ ‖t‖ := by
  rw [norm_def, norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [toCLM_apply, adj_apply]
  have h1 : ‖t.adjoint y‖ ^ 2 ≤ ‖t (t.adjoint y)‖ * ‖y‖ := by
    rw [norm_sq_eq_norm_hinner (A := A), ← hinner_adjoint]
    exact norm_hinner_le _ _
  have h2 : ‖t (t.adjoint y)‖ ≤ ‖t.toCLM‖ * ‖t.adjoint y‖ := t.toCLM.le_opNorm _
  have h3 : ‖t.adjoint y‖ ^ 2 ≤ ‖t.toCLM‖ * ‖y‖ * ‖t.adjoint y‖ :=
    calc _ ≤ _ := h1
      _ ≤ ‖t.toCLM‖ * ‖t.adjoint y‖ * ‖y‖ := by gcongr
      _ = _ := by ring
  rcases (norm_nonneg (t.adjoint y)).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right (by rwa [← pow_two]) h

@[simp] lemma norm_adj (t : 𝓛[A](E, F)) : ‖t.adj‖ = ‖t‖ :=
  le_antisymm (norm_adj_le t) (by simpa using norm_adj_le t.adj)

/-- `t ↦ t⋆` as an additive homomorphism `𝓛(E, F) → 𝓛(F, E)`. -/
def adjAddHom : 𝓛[A](E, F) →+ 𝓛[A](F, E) where
  toFun := adj
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `toCLM` is an isometry (the norm on `𝓛(E, F)` is induced from `E →L[ℂ] F`). -/
lemma isometry_toCLM : Isometry (toCLM : 𝓛[A](E, F) → E →L[ℂ] F) :=
  AddMonoidHomClass.isometry_of_norm (toCLMₗ : 𝓛[A](E, F) →ₗ[ℂ] (E →L[ℂ] F)) fun _ => rfl

/-- Lance: `𝓛(E, F)` is complete (for `E = F`, part of "`𝓛(E)` is a C⋆-algebra"). If `uₙ` is
Cauchy then so are `uₙ` and `uₙ⋆` as bounded operators; their limits `T`, `S` satisfy
`⟨T x, y⟩ = ⟨x, S y⟩`. -/
instance instCompleteSpace : CompleteSpace 𝓛[A](E, F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete
    (isometry_toCLM.uniformContinuous.comp_cauchySeq hu)
  have hadj : UniformContinuous (adj : 𝓛[A](E, F) → 𝓛[A](F, E)) :=
    (AddMonoidHomClass.lipschitz_of_bound (adjAddHom : 𝓛[A](E, F) →+ 𝓛[A](F, E)) 1
      fun t => by rw [one_mul]; exact norm_adj_le t).uniformContinuous
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete
    (isometry_toCLM.uniformContinuous.comp_cauchySeq (hadj.comp_cauchySeq hu))
  have hinL : ∀ y : F, Continuous fun z : F => ⟪z, y⟫_[A] := fun y =>
    continuous_unop.comp (CStarModule.continuous_inner.comp (continuous_id.prodMk continuous_const))
  have hinR : ∀ x : E, Continuous fun z : E => ⟪x, z⟫_[A] := fun x =>
    continuous_unop.comp (CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id))
  let L : 𝓛[A](E, F) := ⟨T, S, fun x y => by
    refine tendsto_nhds_unique
      (((hinL y).tendsto _).comp (((continuous_eval_const x).tendsto T).comp hT)) ?_
    exact (((hinR x).tendsto _).comp (((continuous_eval_const y).tendsto S).comp hS)).congr fun n =>
      (hinner_adjoint (u n) x y).symm⟩
  exact ⟨L, isometry_toCLM.isUniformInducing.isInducing.tendsto_nhds_iff.2 hT⟩

/-- **The C⋆-identity** `‖t⋆ t‖ = ‖t‖²` for `𝓛(E)` (Lance, `𝓛(E)` is a C⋆-algebra):
`‖t x‖² ≤ ‖x‖ ‖t⋆ t x‖ ≤ ‖t⋆ t‖ ‖x‖²`. -/
instance instCStarRing : CStarRing 𝓛[A](E) where
  norm_mul_self_le t := by
    have h : ‖t‖ ≤ √‖star t * t‖ := by
      rw [norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      rw [toCLM_apply]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      calc ‖t x‖ ^ 2 ≤ ‖x‖ * ‖(star t * t) x‖ := norm_apply_sq_le t x
        _ ≤ ‖x‖ * (‖star t * t‖ * ‖x‖) := by gcongr; exact norm_apply_le _ _
        _ = ‖star t * t‖ * ‖x‖ ^ 2 := by ring
    calc ‖t‖ * ‖t‖ ≤ √‖star t * t‖ * √‖star t * t‖ := mul_self_le_mul_self (norm_nonneg _) h
      _ = ‖star t * t‖ := Real.mul_self_sqrt (norm_nonneg _)

/-- `𝓛(E)` is a (unital) C⋆-algebra. -/
noncomputable instance instCStarAlgebra : CStarAlgebra 𝓛[A](E) where

end Adjointable

/-! ### Rank-one operators and compact operators -/

section Compact

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H] [CompleteSpace H]

/-! #### Composition is bounded -/

lemma Adjointable.toCLM_comp (S : 𝓛[A](F, G)) (T : 𝓛[A](E, F)) :
    (S.comp T).toCLM = S.toCLM.comp T.toCLM := ContinuousLinearMap.ext fun _ => rfl

lemma Adjointable.norm_comp_le (S : 𝓛[A](F, G)) (T : 𝓛[A](E, F)) : ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  simp only [norm_def, toCLM_comp]
  exact S.toCLM.opNorm_comp_le T.toCLM

/-- Left composition `K ↦ S ∘ K` as a linear map. -/
def Adjointable.compLeftₗ (S : 𝓛[A](E, G)) : 𝓛[A](F, E) →ₗ[ℂ] 𝓛[A](F, G) where
  toFun K := S.comp K
  map_add' K L := by ext; simp [S.map_add]
  map_smul' c K := by ext; simp [S.map_smul]

lemma Adjointable.continuous_compLeftₗ (S : 𝓛[A](E, G)) :
    Continuous (S.compLeftₗ : 𝓛[A](F, E) →ₗ[ℂ] 𝓛[A](F, G)) :=
  AddMonoidHomClass.continuous_of_bound S.compLeftₗ ‖S‖ fun K => S.norm_comp_le K

/-- Right composition `K ↦ K ∘ T` as a linear map. -/
def Adjointable.compRightₗ (T : 𝓛[A](H, F)) : 𝓛[A](F, E) →ₗ[ℂ] 𝓛[A](H, E) where
  toFun K := K.comp T
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma Adjointable.continuous_compRightₗ (T : 𝓛[A](H, F)) :
    Continuous (T.compRightₗ : 𝓛[A](F, E) →ₗ[ℂ] 𝓛[A](H, E)) :=
  AddMonoidHomClass.continuous_of_bound T.compRightₗ ‖T‖ fun K => by
    rw [mul_comm]; exact K.norm_comp_le T

variable (A) in
/-- The rank-one operator `θ_{x,y} : F → E`, `z ↦ x ⟨y, z⟩`, with adjoint `θ_{y,x}`. -/
def θ (x : E) (y : F) : 𝓛[A](F, E) :=
  ⟨fun z => x <• ⟪y, z⟫_[A], fun w => y <• ⟪x, w⟫_[A], fun z w => by
    simp⟩

@[simp] lemma θ_apply (x : E) (y : F) (z : F) : θ A x y z = x <• ⟪y, z⟫_[A] := rfl

variable (A E F) in
/-- Lance's **compact operators** `𝒦(F, E)`: the closed linear span of the `θ_{x,y}`. -/
def compactOperators : Submodule ℂ 𝓛[A](F, E) :=
  (Submodule.span ℂ (Set.range fun p : E × F => θ A p.1 p.2)).topologicalClosure

lemma θ_mem_compactOperators (x : E) (y : F) : θ A x y ∈ compactOperators A E F :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, y), rfl⟩)

lemma isClosed_compactOperators : IsClosed (compactOperators A E F : Set 𝓛[A](F, E)) :=
  Submodule.isClosed_topologicalClosure _

/-- `S θ_{x,y} = θ_{S x, y}` (Lance (1.6)). -/
lemma comp_θ (S : 𝓛[A](E, G)) (x : E) (y : F) : S.comp (θ A x y) = θ A (S x) y := by
  ext z; simp [Adjointable.map_smul_op]

/-- `θ_{x,y} T = θ_{x, T⋆ y}` (Lance (1.6)). -/
lemma θ_comp (x : E) (y : F) (T : 𝓛[A](H, F)) : (θ A x y).comp T = θ A x (T.adjoint y) := by
  ext z; simp [Adjointable.adjoint_hinner]

/-- `𝒦(F, E)` absorbs adjointable maps on the left: `S K ∈ 𝒦(F, G)` for `K ∈ 𝒦(F, E)`. -/
lemma comp_mem_compactOperators_left (S : 𝓛[A](E, G)) {K : 𝓛[A](F, E)}
    (hK : K ∈ compactOperators A E F) : S.comp K ∈ compactOperators A G F :=
  map_mem_of_mem_closure_span (s := Set.range fun p : E × F => θ A p.1 p.2)
    (p := compactOperators A G F) isClosed_compactOperators S.compLeftₗ S.continuous_compLeftₗ
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; change S.comp _ ∈ _; rw [comp_θ]; exact θ_mem_compactOperators _ _)
    hK

/-- `𝒦(F, E)` absorbs adjointable maps on the right: `K T ∈ 𝒦(H, E)` for `K ∈ 𝒦(F, E)`. -/
lemma comp_mem_compactOperators_right {K : 𝓛[A](F, E)} (hK : K ∈ compactOperators A E F)
    (T : 𝓛[A](H, F)) : K.comp T ∈ compactOperators A E H :=
  map_mem_of_mem_closure_span (s := Set.range fun p : E × F => θ A p.1 p.2)
    (p := compactOperators A E H) isClosed_compactOperators T.compRightₗ T.continuous_compRightₗ
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; change (θ A x y).comp T ∈ _; rw [θ_comp]
        exact θ_mem_compactOperators _ _)
    hK

/-- `T θ_{x,y} = θ_{T x, y}` (Lance (1.6)). -/
lemma mul_θ (T : 𝓛[A](E)) (x y : E) : T * θ A x y = θ A (T x) y := comp_θ T x y

/-- `θ_{x,y} T = θ_{x, T⋆ y}` (Lance (1.6)). -/
lemma θ_mul (x y : E) (T : 𝓛[A](E)) : θ A x y * T = θ A x (star T y) := θ_comp x y T

/-- `(θ_{x,y})⋆ = θ_{y,x}`. -/
lemma star_θ (x y : E) : star (θ A x y) = θ A y x := rfl

variable (A E) in
/-- Lance's **compact operators** `𝒦(E)`, as a closed ⋆-ideal of `𝓛(E)`: the closed linear span
of the `θ_{x,y}`, which is closed under `⋆` and under multiplication by `𝓛(E)` on both sides. -/
def compacts : ClosedStarIdeal 𝓛[A](E) :=
  ClosedStarIdeal.ofClosure (Set.range fun p : E × E => θ A p.1 p.2)
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact ⟨(y, x), (star_θ x y).symm⟩)
    (by rintro T _ ⟨⟨x, y⟩, rfl⟩; exact ⟨(T x, y), (mul_θ T x y).symm⟩)
    (by rintro T _ ⟨⟨x, y⟩, rfl⟩; exact ⟨(x, star T y), (θ_mul x y T).symm⟩)

@[inherit_doc compacts] scoped notation "𝒦[" A "](" E ")" => compacts A E

lemma mem_compacts_iff (T : 𝓛[A](E)) : T ∈ 𝒦[A](E) ↔ T ∈ compactOperators A E E := Iff.rfl

lemma θ_mem_compacts (x y : E) : θ A x y ∈ 𝒦[A](E) := θ_mem_compactOperators x y

/-- `𝒦(E)` is a C⋆-algebra (a closed ⋆-ideal of `𝓛(E)`). -/
example : NonUnitalCStarAlgebra 𝒦[A](E) := inferInstance

end Compact

/-! ### Gradings on `𝓛(E)` and `𝒦(E)` -/

section Grading

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]

/-- `⟨γ u, v⟩ = ε ⟨u, γ v⟩`. -/
lemma hinner_gradingOp_left (u v : E) :
    ⟪gradingOp (A := A) u, v⟫_[A] = grading ⟪u, gradingOp (A := A) v⟫_[A] := by
  conv_lhs => rw [← GradedHilbertModule.gradingOp_gradingOp (A := A) v]
  exact GradedHilbertModule.hinner_gradingOp _ _

variable (A E) in
/-- `γ_E T γ_E` for `T ∈ 𝓛(E)`; it is adjointable with adjoint `γ_E T⋆ γ_E`. (Note that `γ_E`
itself is in general *not* adjointable: it is only `ε_A`-semilinear.) -/
def gradingConj (T : 𝓛[A](E)) : 𝓛[A](E) :=
  ⟨fun x => gradingOp A (T (gradingOp A x)), fun y => gradingOp A (T.adjoint (gradingOp A y)),
    fun x y => by
      rw [hinner_gradingOp_left, Adjointable.hinner_adjoint, hinner_gradingOp_left,
        Grading.grading_grading]⟩

@[simp] lemma gradingConj_apply (T : 𝓛[A](E)) (x : E) :
    gradingConj A E T x = gradingOp A (T (gradingOp A x)) := rfl

variable (A E) in
/-- The grading `T ↦ γ_E T γ_E` of `𝓛(E)` as a ⋆-endomorphism. -/
def operatorGrading : 𝓛[A](E) →⋆ₙₐ[ℂ] 𝓛[A](E) where
  toFun := gradingConj A E
  map_smul' c T := by ext; simp
  map_zero' := by ext; simp
  map_add' S T := by ext; simp
  map_mul' S T := by ext; simp
  map_star' T := by ext; rfl

/-- The graded C⋆-algebra `𝓛(E)`: grading `T ↦ γ_E T γ_E`. -/
noncomputable instance instGradingAdjointable : Grading 𝓛[A](E) where
  grading := operatorGrading A E
  grading_grading T := by ext; simp [operatorGrading]

lemma grading_adjointable_apply (T : 𝓛[A](E)) (x : E) :
    grading T x = gradingOp A (T (gradingOp A x)) := rfl

/-- `γ θ_{x,y} γ = θ_{γx, γy}`. -/
lemma grading_θ (x y : E) :
    grading (θ A x y) = θ A (gradingOp (A := A) x) (gradingOp (A := A) y) := by
  ext z
  rw [grading_adjointable_apply, θ_apply, θ_apply, GradedHilbertModule.gradingOp_smul_op,
    hinner_gradingOp_left (A := A) y]

lemma grading_mem_compacts {T : 𝓛[A](E)} (hT : T ∈ 𝒦[A](E)) : grading T ∈ 𝒦[A](E) :=
  map_mem_of_mem_closure_span (s := Set.range fun p : E × E => θ A p.1 p.2) (p := 𝒦[A](E))
    (ClosedStarIdeal.isClosed _) (grading : 𝓛[A](E) →⋆ₙₐ[ℂ] 𝓛[A](E)) (map_continuous _)
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; change grading (θ A x y) ∈ _; rw [grading_θ]
        exact θ_mem_compacts _ _)
    hT

/-- `𝒦(E)` is a grading-invariant closed ⋆-ideal, hence a graded C⋆-algebra with the grading
restricted from `𝓛(E)` (`ClosedStarIdeal.instGrading`). -/
instance instGradingInvariantCompacts : (𝒦[A](E)).GradingInvariant :=
  ⟨grading_mem_compacts⟩

@[simp] lemma coe_grading_compacts (T : 𝒦[A](E)) :
    ((grading T : 𝒦[A](E)) : 𝓛[A](E)) = grading (T : 𝓛[A](E)) := rfl

end Grading

end IndexTheory.HilbertModules

end
