/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.GradedSubalgebra
public import IndexTheory.HilbertModules.IsometryConstructions
public import IndexTheory.HilbertModules.Stabilization
public import IndexTheory.KTheory.Concordances
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

/-!
# Essential embeddings, supports and reductions of cycles

Vault: `definitions/support_of_a_cycle.md`, `statements/support_restriction.md`,
`statements/support_reduction_theorem.md` (part 2), and the rotation argument of
`proofs/standard_form_theorem_proof.md`.

* `Cycle.EssEmb r z` (`r ≼ z`): there is an even isometry `j : r.E → z.E` with
  `z.φ = j_* ∘ r.φ`; equivalently `j` intertwines the operators and its range contains the
  ranges of all `z.φ(f)` (`EssEmb.of_comm_range`).
* `Cycle.EssEmb.exists_homFamily`, `Cycle.EssEmb.equiv`: if `r ≼ z₁` and `r ≼ z₂`, the rotation
  `t ↦ (cos t · j₁, sin t · j₂)_* ∘ r.φ` (`Cycle.rotHomFamily`) is a fixed-carrier homotopy on
  `z₁.E ⊕ z₂.E` from `z₁.φ ⊕ 0` to `0 ⊕ z₂.φ`; hence `z₁ ∼ z₂`.
* `Cycle.restrict z N`: the restriction of a cycle to a closed graded submodule `N` containing
  the ranges of all `z.φ(f)`; `Cycle.support`, `Cycle.red`: the support and the reduction.
  `restrict_essEmb`, `restrict_equiv` (support reduction, part 2), `red_nondegenerate`.
* `Cycle.EssEmb.iso_of_nondegenerate`: two nondegenerate cycles essentially embedded in the same
  cycle are isomorphic, by `Cycle.isoOfEmb`.

Plain version only.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

universe u

/-- Along the canonical approximate unit of a C⋆-algebra, `e a e → a`. -/
lemma CStarAlgebra.tendsto_mul_mul_approximateUnit {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) :
    Filter.Tendsto (fun e : A => e * a * e) (CStarAlgebra.approximateUnit A) (nhds a) := by
  have hl := CStarAlgebra.increasingApproximateUnit (A := A)
  have h1 : Filter.Tendsto (fun e : A => a * e - a) (CStarAlgebra.approximateUnit A) (nhds 0) := by
    simpa using (hl.tendsto_mul_left a).sub_const a
  have h2 : Filter.Tendsto (fun e : A => e * a - a) (CStarAlgebra.approximateUnit A) (nhds 0) := by
    simpa using (hl.tendsto_mul_right a).sub_const a
  have h3 : Filter.Tendsto (fun e : A => e * (a * e - a)) (CStarAlgebra.approximateUnit A)
      (nhds 0) := by
    refine squeeze_zero_norm' (a := fun e : A => ‖a * e - a‖) ?_ (by simpa using h1.norm)
    filter_upwards [hl.eventually_norm] with e he
    calc ‖e * (a * e - a)‖ ≤ ‖e‖ * ‖a * e - a‖ := norm_mul_le _ _
      _ ≤ 1 * ‖a * e - a‖ := by gcongr
      _ = ‖a * e - a‖ := one_mul _
  have h4 := ((h3.add h2).add_const a)
  simp only [add_zero, zero_add] at h4
  refine h4.congr fun e => ?_
  rw [mul_sub, mul_assoc]
  abel

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

namespace Cycle

variable {r r' z z' z₁ z₂ : Cycle A}

/-! ### The operators of a cycle -/

lemma continuous_op (z : Cycle A) : Continuous fun f : 𝒮 => z.op f :=
  continuous_subtype_val.comp z.φ.continuous

lemma op_star (z : Cycle A) (f : 𝒮) (e : z.E) : z.op (star f) e = (z.op f).adjoint e :=
  congrArg (fun T : 𝒦[A](z.E) => (T : 𝓛[A](z.E)) e) (map_star z.φ f)

lemma op_grading (z : Cycle A) (f : 𝒮) (e : z.E) :
    z.op (grading f) (gradingOp A e) = gradingOp A (z.op f e) := by
  have := congrArg (fun T : 𝒦[A](z.E) => (T : 𝓛[A](z.E)) (gradingOp A e)) (z.φ.map_grading f)
  simp only [coe_grading_compacts, grading_adjointable_apply,
    GradedHilbertModule.gradingOp_gradingOp] at this
  exact this

lemma op_mul (z : Cycle A) (f g : 𝒮) : z.op (f * g) = z.op f * z.op g :=
  congrArg Subtype.val (map_mul z.φ f g)

/-! ### Essential embeddings -/

/-- `r ≼ z`: the cycle `r` is **essentially embedded** in `z`: there is an even isometry
`j : r.E → z.E` such that `z.φ(f) = j_*(r.φ(f))` for all `f`. -/
def EssEmb (r z : Cycle A) : Prop :=
  ∃ j : EvenIsometry A r.E z.E, ∀ f, z.φ f = j.embCompacts (r.φ f)

lemma EssEmb.of_isEmb (j : EvenIsometry A r.E z.E)
    (h : ∀ f, EvenIsometry.IsEmb j (r.op f) (z.op f)) : r.EssEmb z :=
  ⟨j, fun f => Subtype.ext (EvenIsometry.embCompacts_eq_of_isEmb (h f)).symm⟩

/-- If `j` intertwines the operators and its range contains the ranges of the `z.φ(f)`, then
`z.φ = j_* ∘ r.φ`. -/
lemma eq_embCompacts_of_comm_range (j : EvenIsometry A r.E z.E)
    (hc : ∀ f e, z.op f (j e) = j (r.op f e)) (hr : ∀ f y, z.op f y ∈ Set.range j) (f : 𝒮) :
    z.φ f = j.embCompacts (r.φ f) :=
  Subtype.ext (EvenIsometry.embCompacts_eq_of_isEmb
    (⟨hc f, fun e => by rw [← op_star, hc, op_star], hr f, fun y => by
      rw [← op_star]; exact hr _ y⟩ : EvenIsometry.IsEmb j (r.op f) (z.op f))).symm

/-- `r ≼ z` if `j` intertwines the operators and its range contains the ranges of the
`z.φ(f)`. -/
lemma EssEmb.of_comm_range (j : EvenIsometry A r.E z.E)
    (hc : ∀ f e, z.op f (j e) = j (r.op f e)) (hr : ∀ f y, z.op f y ∈ Set.range j) :
    r.EssEmb z :=
  ⟨j, eq_embCompacts_of_comm_range j hc hr⟩

lemma EssEmb.refl (z : Cycle A) : z.EssEmb z :=
  .of_isEmb (EvenIsometry.refl A z.E) fun _ => EvenIsometry.IsEmb.refl _

lemma EssEmb.trans (h : r.EssEmb z) (h' : z.EssEmb z') : r.EssEmb z' := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨j', hj'⟩ := h'
  exact ⟨j'.comp j, fun f => by rw [hj', hj, EvenIsometry.embCompacts_comp]; rfl⟩

/-- For an isomorphism of cycles with unitary `U`, `φ'(f) = U_*(φ(f)) = U φ(f) U⁻¹`. -/
lemma Iso.φ_eq (i : z.Iso z') (f : 𝒮) : z'.φ f = i.U.toIsometry.embCompacts (z.φ f) :=
  Subtype.ext (EvenIsometry.embCompacts_eq_of_isEmb
    (j := i.U.toIsometry) (K := z.φ f) (S := z'.op f)
    ⟨fun e => i.conj f e,
      fun e => by
        change (z'.op f).adjoint (i.U e) = i.U ((z.op f).adjoint e)
        rw [← op_star, ← op_star]; exact i.conj (star f) e,
      fun y => i.U.surjective _, fun y => i.U.surjective _⟩).symm

/-- Isomorphic cycles are essentially embedded in each other. -/
lemma Iso.essEmb (i : z.Iso z') : z.EssEmb z' := ⟨i.U.toIsometry, i.φ_eq⟩

/-- `z ≼ (M ⊕ z.E, 0 ⊕ z.φ)`. -/
lemma essEmb_zero_directSum (z : Cycle A) (M : GHilb A) :
    z.EssEmb ⟨M.sum z.E, (0 : 𝒮 →⋆ᵍ 𝒦[A](M)).directSum z.φ⟩ :=
  .of_isEmb (EvenIsometry.inr A M z.E) fun f => EvenIsometry.isEmb_inr (z.op f)

/-- `z ≼ (z.E ⊕ M, z.φ ⊕ 0)`. -/
lemma essEmb_directSum_zero (z : Cycle A) (M : GHilb A) :
    z.EssEmb ⟨z.E.sum M, z.φ.directSum (0 : 𝒮 →⋆ᵍ 𝒦[A](M))⟩ :=
  .of_isEmb (EvenIsometry.inl A z.E M) fun f => EvenIsometry.isEmb_inl (z.op f)

/-! ### Cycles with a common core are equivalent -/

/-- The rotation homotopy `t ↦ (cos t · j₁, sin t · j₂)_* ∘ r.φ` on `z₁.E ⊕ z₂.E` of two even
isometries `j₁ : r.E → z₁.E`, `j₂ : r.E → z₂.E` (vault `standard_form_theorem_proof`, the maps
`k_θ`). -/
def rotHomFamily (r : Cycle A) {E₁ E₂ : GHilb A} (j₁ : EvenIsometry A r.E E₁)
    (j₂ : EvenIsometry A r.E E₂) : HomFamily 𝒮 A (E₁ ⊕[A] E₂) :=
  ⟨fun t => (EvenIsometry.rotFamily j₁ j₂ t).embCompacts.comp r.φ, fun f =>
    continuous_subtype_val.comp (EvenIsometry.continuous_embCompacts
      (EvenIsometry.rotFamily j₁ j₂) (EvenIsometry.continuous_rotFamily j₁ j₂) (r.φ f))⟩

lemma rotHomFamily_apply (r : Cycle A) {E₁ E₂ : GHilb A} (j₁ : EvenIsometry A r.E E₁)
    (j₂ : EvenIsometry A r.E E₂) (t : unitInterval) :
    (rotHomFamily r j₁ j₂).toFun t = (EvenIsometry.rotFamily j₁ j₂ t).embCompacts.comp r.φ :=
  rfl

lemma rotHomFamily_zero {j₁ : EvenIsometry A r.E z₁.E} (hj₁ : ∀ f, z₁.φ f = j₁.embCompacts (r.φ f))
    (j₂ : EvenIsometry A r.E z₂.E) :
    (rotHomFamily r j₁ j₂).toFun 0 = z₁.φ.directSum (0 : 𝒮 →⋆ᵍ 𝒦[A](z₂.E)) := by
  refine GradedHom.ext fun f => ?_
  change (EvenIsometry.rotFamily j₁ j₂ 0).embCompacts (r.φ f) = _
  rw [EvenIsometry.rotFamily_zero, EvenIsometry.embCompacts_comp, GradedHom.comp_apply, ← hj₁]
  exact Subtype.ext (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inl (z₁.op f)))

lemma rotHomFamily_one (j₁ : EvenIsometry A r.E z₁.E) {j₂ : EvenIsometry A r.E z₂.E}
    (hj₂ : ∀ f, z₂.φ f = j₂.embCompacts (r.φ f)) :
    (rotHomFamily r j₁ j₂).toFun 1 = (0 : 𝒮 →⋆ᵍ 𝒦[A](z₁.E)).directSum z₂.φ := by
  refine GradedHom.ext fun f => ?_
  change (EvenIsometry.rotFamily j₁ j₂ 1).embCompacts (r.φ f) = _
  rw [EvenIsometry.rotFamily_one, EvenIsometry.embCompacts_comp, GradedHom.comp_apply, ← hj₂]
  exact Subtype.ext (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inr (z₂.op f)))

/-- The rotation homotopy: if `r ≼ z₁` and `r ≼ z₂`, there is a fixed-carrier homotopy on
`z₁.E ⊕ z₂.E` from `z₁.φ ⊕ 0` to `0 ⊕ z₂.φ` (`rotHomFamily`). -/
theorem EssEmb.exists_homFamily (h₁ : r.EssEmb z₁) (h₂ : r.EssEmb z₂) :
    ∃ χ : HomFamily 𝒮 A (z₁.E ⊕[A] z₂.E),
      χ.toFun 0 = z₁.φ.directSum (0 : 𝒮 →⋆ᵍ 𝒦[A](z₂.E)) ∧
      χ.toFun 1 = (0 : 𝒮 →⋆ᵍ 𝒦[A](z₁.E)).directSum z₂.φ := by
  obtain ⟨j₁, hj₁⟩ := h₁
  obtain ⟨j₂, hj₂⟩ := h₂
  exact ⟨rotHomFamily r j₁ j₂, rotHomFamily_zero hj₁ j₂, rotHomFamily_one j₁ hj₂⟩

/-- Cycles with a common essentially embedded cycle are equivalent. -/
theorem EssEmb.equiv (h₁ : r.EssEmb z₁) (h₂ : r.EssEmb z₂) : Cycle.Equiv z₁ z₂ := by
  obtain ⟨χ, h0, h1⟩ := h₁.exists_homFamily h₂
  have hχ := Cycle.Equiv.of_homFamily (H := z₁.E.sum z₂.E) χ
  rw [h0, h1] at hχ
  have e₁ : Cycle.Equiv z₁ (z₁.sum (zeroOn z₂.E)) := .zeroSummand z₁ z₂.E
  have e₂ : Cycle.Equiv z₂ (z₂.sum (zeroOn z₁.E)) := .zeroSummand z₂ z₁.E
  have e₃ : Cycle.Equiv ((zeroOn z₁.E).sum z₂) (z₂.sum (zeroOn z₁.E)) :=
    .of_iso ⟨Iso.sumComm _ _⟩
  exact (e₁.trans hχ).trans (e₃.trans e₂.symm)

/-! ### Supports -/

/-- The **support** `E_φ` of a cycle `(E, φ)` (vault `support_of_a_cycle`): the closed linear
span of the `φ(f) e`. It is a closed graded submodule (vault `support_restriction`, part 1). -/
def support (z : Cycle A) : HilbertSubmodule A z.E where
  toSubmodule :=
    (Submodule.span ℂ (Set.range fun p : 𝒮 × z.E => z.op p.1 p.2)).topologicalClosure
  isClosed := Submodule.isClosed_topologicalClosure _
  smul_op_mem x hx b :=
    map_mem_of_mem_closure_span (Submodule.isClosed_topologicalClosure _) (rightMul A z.E b)
      (continuous_smul_op b)
      (by
        rintro _ ⟨⟨f, e⟩, rfl⟩
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨(f, e <• b), Adjointable.map_smul_op _ _ _⟩)) hx
  gradingOp_mem x hx :=
    map_mem_of_mem_closure_span (Submodule.isClosed_topologicalClosure _) (gradingOp A)
      continuous_gradingOp
      (by
        rintro _ ⟨⟨f, e⟩, rfl⟩
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨(grading f, gradingOp A e), op_grading z f e⟩)) hx

lemma op_mem_support (z : Cycle A) (f : 𝒮) (e : z.E) : z.op f e ∈ z.support.toSubmodule :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(f, e), rfl⟩)

/-- A cycle is **nondegenerate** if the `φ(f) e` span a dense subspace of its module, i.e. if
the module is its own support. -/
def Nondegenerate (r : Cycle A) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun p : 𝒮 × r.E => r.op p.1 p.2) : Set r.E)

/-! ### Restriction to a closed graded submodule -/

end Cycle

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule A E]

/-- `K ↦ ι_*(K)` as a linear map `𝒦(N) → 𝓛(E)`, for the inclusion `ι : N → E` of a closed graded
submodule. -/
def _root_.IndexTheory.HilbertModules.HilbertSubmodule.embInclₗ (N : HilbertSubmodule A E) :
    𝒦[A](N.toSubmodule) →ₗ[ℂ] 𝓛[A](E) where
  toFun K := (N.incl.embCompacts K : 𝓛[A](E))
  map_add' K K' := congrArg Subtype.val (map_add N.incl.embCompacts K K')
  map_smul' c K := congrArg Subtype.val (map_smul N.incl.embCompacts c K)

lemma _root_.IndexTheory.HilbertModules.HilbertSubmodule.isClosed_range_embInclₗ
    (N : HilbertSubmodule A E) : IsClosed (LinearMap.range N.embInclₗ : Set 𝓛[A](E)) := by
  rw [LinearMap.coe_range]
  exact (AddMonoidHomClass.isometry_of_norm N.embInclₗ
    fun K => N.incl.norm_embCompacts K).isClosedEmbedding.isClosed_range

/-- If `P` and `Q⋆` map `E` into the closed submodule `N`, then `P T Q` is in the image of
`𝒦(N)` for every compact `T`: it is so for `T = θ_{x,y}`, where `P θ_{x,y} Q = θ_{Px, Q⋆y}`. -/
lemma _root_.IndexTheory.HilbertModules.HilbertSubmodule.mul_mul_mem_range_embInclₗ
    (N : HilbertSubmodule A E) (P Q : 𝓛[A](E)) (hP : ∀ x, P x ∈ N.toSubmodule)
    (hQ : ∀ y, Q.adjoint y ∈ N.toSubmodule) {T : 𝓛[A](E)} (hT : T ∈ 𝒦[A](E)) :
    P * T * Q ∈ LinearMap.range N.embInclₗ := by
  have h := map_mem_of_mem_closure_span (p := LinearMap.range N.embInclₗ)
    N.isClosed_range_embInclₗ ((LinearMap.mulLeft ℂ P).comp (LinearMap.mulRight ℂ Q))
    (continuous_const.mul (continuous_id.mul continuous_const))
    (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      refine ⟨⟨θ A (⟨P x, hP x⟩ : N.toSubmodule) ⟨Q.adjoint y, hQ y⟩, θ_mem_compacts _ _⟩, ?_⟩
      change (N.incl.embCompacts _ : 𝓛[A](E)) = P * (θ A x y * Q)
      rw [EvenIsometry.embCompacts_θ, θ_mul, mul_θ]
      rfl) hT
  rw [mul_assoc]
  exact h

end Restrict

namespace Cycle

variable {r r' z z' z₁ z₂ : Cycle A}

section Restrict

variable (z : Cycle A) (N : HilbertSubmodule A z.E) (hN : ∀ f e, z.op f e ∈ N.toSubmodule)

include hN in
/-- Vault `support_restriction_proof`, part 2: every `φ(f)` lies in the image of `𝒦(N)`, being
the limit of the `φ(e) φ(f) φ(e)` along an approximate unit of `𝒮`. -/
lemma op_mem_range_embInclₗ (f : 𝒮) : z.op f ∈ LinearMap.range N.embInclₗ := by
  let _ : PartialOrder 𝒮 := CStarAlgebra.spectralOrder 𝒮
  have _ : StarOrderedRing 𝒮 := CStarAlgebra.spectralOrderedRing 𝒮
  have _ := (CStarAlgebra.increasingApproximateUnit (A := 𝒮)).neBot
  refine N.isClosed_range_embInclₗ.mem_of_tendsto
    ((z.continuous_op.tendsto f).comp (CStarAlgebra.tendsto_mul_mul_approximateUnit f))
    (Filter.Eventually.of_forall fun e => ?_)
  change z.op (e * f * e) ∈ LinearMap.range N.embInclₗ
  rw [op_mul, op_mul]
  exact N.mul_mul_mem_range_embInclₗ _ _ (hN e) (fun y => by rw [← op_star]; exact hN _ y)
    (z.φ f).2

/-- The restriction of `φ(f)` to `N`, as a compact operator on `N`. -/
def restrictFun (f : 𝒮) : 𝒦[A](N.toSubmodule) :=
  Classical.choose (z.op_mem_range_embInclₗ N hN f)

lemma embCompacts_restrictFun (f : 𝒮) :
    N.incl.embCompacts (z.restrictFun N hN f) = z.φ f :=
  Subtype.ext (Classical.choose_spec (z.op_mem_range_embInclₗ N hN f))

/-- The restricted homomorphism `f ↦ φ(f)|_N : 𝒮 → 𝒦(N)`. -/
def restrictHom : 𝒮 →⋆ᵍ 𝒦[A](N.toSubmodule) where
  toFun := z.restrictFun N hN
  map_smul' c f := N.incl.embCompacts_injective <|
    (z.embCompacts_restrictFun N hN (c • f)).trans <| (map_smul z.φ c f).trans <|
      (congrArg (c • ·) (z.embCompacts_restrictFun N hN f)).symm.trans
        (map_smul N.incl.embCompacts c _).symm
  map_zero' := N.incl.embCompacts_injective <|
    (z.embCompacts_restrictFun N hN 0).trans <| (map_zero z.φ).trans
      (map_zero N.incl.embCompacts).symm
  map_add' f g := N.incl.embCompacts_injective <|
    (z.embCompacts_restrictFun N hN (f + g)).trans <| (map_add z.φ f g).trans <|
      (congrArg₂ (· + ·) (z.embCompacts_restrictFun N hN f)
        (z.embCompacts_restrictFun N hN g)).symm.trans (map_add N.incl.embCompacts _ _).symm
  map_mul' f g := N.incl.embCompacts_injective <|
    (z.embCompacts_restrictFun N hN (f * g)).trans <| (map_mul z.φ f g).trans <|
      (congrArg₂ (· * ·) (z.embCompacts_restrictFun N hN f)
        (z.embCompacts_restrictFun N hN g)).symm.trans (map_mul N.incl.embCompacts _ _).symm
  map_star' f := N.incl.embCompacts_injective <|
    (z.embCompacts_restrictFun N hN (star f)).trans <| (map_star z.φ f).trans <|
      (congrArg star (z.embCompacts_restrictFun N hN f)).symm.trans
        (map_star N.incl.embCompacts _).symm
  map_grading' f := N.incl.embCompacts_injective <|
    (z.embCompacts_restrictFun N hN (grading f)).trans <| (z.φ.map_grading f).trans <|
      (congrArg grading (z.embCompacts_restrictFun N hN f)).symm.trans
        (N.incl.embCompacts.map_grading _).symm

/-- The **restriction** of a cycle `(E, φ)` to a closed graded submodule `N` containing the
ranges of all `φ(f)` (vault `support_restriction`, part 2, for `N = E_φ`). -/
def restrict : Cycle A := ⟨GHilb.of N.toSubmodule, z.restrictHom N hN⟩

/-- The restriction is essentially embedded in the cycle. -/
lemma restrict_essEmb : (z.restrict N hN).EssEmb z :=
  ⟨N.incl, fun f => (z.embCompacts_restrictFun N hN f).symm⟩

/-- Vault `support_reduction_theorem`, part 2: a cycle is equivalent to its restriction to any
closed graded submodule containing the ranges of all `φ(f)`. -/
theorem restrict_equiv : Cycle.Equiv (z.restrict N hN) z :=
  (EssEmb.refl _).equiv (z.restrict_essEmb N hN)

/-- The operators of the restriction are the restrictions of the operators. -/
lemma incl_restrict_op (f : 𝒮) (n : (z.restrict N hN).E) :
    N.incl ((z.restrict N hN).op f n) = z.op f (N.incl n) := by
  have h := EvenIsometry.embCompacts_apply N.incl (z.restrictFun N hN f) n
  rw [embCompacts_restrictFun] at h
  exact h.symm

end Restrict

/-! ### The reduction -/

/-- The **reduction** `(E_φ, φ_red)` of a cycle (vault `support_of_a_cycle`). -/
def red (z : Cycle A) : Cycle A := z.restrict z.support z.op_mem_support

lemma red_essEmb (z : Cycle A) : z.red.EssEmb z := z.restrict_essEmb _ _

/-- Vault `support_reduction_theorem`, part 2: `(E, φ) ∼ (E_φ, φ_red)`. -/
theorem red_equiv (z : Cycle A) : Cycle.Equiv z.red z := z.restrict_equiv _ _

/-- `φ(e f) x → φ(f) x` along the approximate unit of `𝒮`. -/
lemma op_mem_closure_op (z : Cycle A) (f : 𝒮) (x : z.E) :
    z.op f x ∈ closure (Set.range fun e : 𝒮 => z.op e (z.op f x)) := by
  let _ : PartialOrder 𝒮 := CStarAlgebra.spectralOrder 𝒮
  have _ : StarOrderedRing 𝒮 := CStarAlgebra.spectralOrderedRing 𝒮
  have hl := CStarAlgebra.increasingApproximateUnit (A := 𝒮)
  have _ := hl.neBot
  have hcont : Continuous fun g : 𝒮 => z.op g x :=
    (ContinuousLinearMap.apply ℂ z.E x).continuous.comp
      (Adjointable.isometry_toCLM.continuous.comp z.continuous_op)
  refine mem_closure_of_tendsto ((hcont.tendsto f).comp (hl.tendsto_mul_right f))
    (Filter.Eventually.of_forall fun e => ⟨e, ?_⟩)
  change z.op e (z.op f x) = z.op (e * f) x
  rw [op_mul]
  rfl

/-- The reduction of a cycle is nondegenerate. -/
theorem red_nondegenerate (z : Cycle A) : z.red.Nondegenerate := by
  intro x
  have hind : Topology.IsInducing (z.support.toSubmodule.subtype : z.red.E → z.E) :=
    z.support.incl.isometry.isEmbedding.isInducing
  refine (Set.ext_iff.1 (hind.closure_eq_preimage_closure_image _) x).2 ?_
  change z.support.toSubmodule.subtype x ∈
    closure (⇑z.support.toSubmodule.subtype '' (Submodule.span ℂ
    (Set.range fun p : 𝒮 × z.red.E => z.red.op p.1 p.2) : Set z.red.E))
  -- the closed span `C` of the `φ(g) n`, `n ∈ E_φ`
  set T : Set z.E := Set.range fun p : 𝒮 × z.support.toSubmodule => z.op p.1 (p.2 : z.E)
  have himg : ⇑z.support.toSubmodule.subtype '' (Submodule.span ℂ (Set.range fun p : 𝒮 × z.red.E =>
      z.red.op p.1 p.2) : Set z.red.E) = (Submodule.span ℂ T : Set z.E) := by
    have h1 := Submodule.map_coe z.support.toSubmodule.subtype
      (Submodule.span ℂ (Set.range fun p : 𝒮 × z.red.E => z.red.op p.1 p.2))
    rw [Submodule.map_span] at h1
    have h2 : (⇑z.support.toSubmodule.subtype '' Set.range fun p : 𝒮 × z.red.E =>
        z.red.op p.1 p.2) = T := by
      ext y
      constructor
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨((p.1, p.2) : 𝒮 × z.support.toSubmodule),
          (z.incl_restrict_op _ _ p.1 p.2).symm⟩
      · rintro ⟨p, rfl⟩
        exact ⟨z.red.op p.1 p.2, ⟨(p.1, p.2), rfl⟩, z.incl_restrict_op _ _ p.1 p.2⟩
    rw [h2] at h1
    exact h1.symm
  rw [himg, ← Submodule.topologicalClosure_coe]
  -- `E_φ ⊆ C`: each generator `φ(f) e` is a limit of the `φ(u) (φ(f) e) ∈ T`
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _) x.2
  rintro _ ⟨⟨f, e⟩, rfl⟩
  rw [SetLike.mem_coe, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine closure_mono ?_ (z.op_mem_closure_op f e)
  rintro _ ⟨u, rfl⟩
  exact Submodule.subset_span ⟨(u, ⟨z.op f e, z.op_mem_support f e⟩), rfl⟩

/-! ### Uniqueness of nondegenerate cores -/

/-- If `r` is nondegenerate and `z.φ = j_* ∘ r.φ`, the range of `j` is the support of `z`. -/
lemma range_eq_support (hr : r.Nondegenerate) (j : EvenIsometry A r.E z.E)
    (h : ∀ f, z.φ f = j.embCompacts (r.φ f)) :
    Set.range j = (z.support.toSubmodule : Set z.E) := by
  have hop : ∀ f, z.op f = (j.embCompacts (r.φ f) : 𝓛[A](z.E)) := fun f =>
    congrArg Subtype.val (h f)
  apply Set.Subset.antisymm
  · rintro _ ⟨e, rfl⟩
    refine mem_of_dense_span hr z.support.isClosed j.toLinearMap j.continuous ?_ e
    rintro _ ⟨⟨f, e'⟩, rfl⟩
    change j (r.op f e') ∈ z.support.toSubmodule
    rw [← EvenIsometry.embCompacts_apply, ← hop]
    exact z.op_mem_support f _
  · have hle : z.support.toSubmodule ≤ LinearMap.range j.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (by rw [LinearMap.coe_range]; exact j.isClosed_range)
      rintro _ ⟨⟨f, y⟩, rfl⟩
      change z.op f y ∈ Set.range j
      rw [hop]
      exact j.embCompacts_mem_range _ y
    exact hle

/-- The isomorphism `j'⁻¹ j : r ≅ r'` of two nondegenerate cycles with `z.φ = j_* ∘ r.φ` and
`z.φ = j'_* ∘ r'.φ`: both `j` and `j'` have range the support of `z`. -/
def isoOfEmb (hr : r.Nondegenerate) (hr' : r'.Nondegenerate) {j : EvenIsometry A r.E z.E}
    (hj : ∀ f, z.φ f = j.embCompacts (r.φ f)) {j' : EvenIsometry A r'.E z.E}
    (hj' : ∀ f, z.φ f = j'.embCompacts (r'.φ f)) : r.Iso r' where
  U := EvenIsometry.factorUnitary j j'
    ((range_eq_support hr j hj).trans (range_eq_support hr' j' hj').symm)
  conj f e := j'.injective <| by
    have h1 : ∀ e', j' (r'.op f e') = z.op f (j' e') := fun e' => by
      rw [← EvenIsometry.embCompacts_apply, ← hj']
    have h2 : ∀ e', j (r.op f e') = z.op f (j e') := fun e' => by
      rw [← EvenIsometry.embCompacts_apply, ← hj]
    rw [h1, EvenIsometry.apply_factorUnitary, EvenIsometry.apply_factorUnitary, h2]

/-- Two nondegenerate cycles essentially embedded in the same cycle are isomorphic. -/
theorem EssEmb.iso_of_nondegenerate (hr : r.Nondegenerate) (hr' : r'.Nondegenerate)
    (h : r.EssEmb z) (h' : r'.EssEmb z) : Nonempty (r.Iso r') := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨j', hj'⟩ := h'
  exact ⟨isoOfEmb hr hr' hj hj'⟩

end Cycle


end IndexTheory.KTheory

end
