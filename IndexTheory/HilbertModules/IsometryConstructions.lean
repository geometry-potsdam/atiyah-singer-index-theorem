/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Isometries
public import IndexTheory.HilbertModules.Submodules
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Constructions of even isometries

* `EvenIsometry.inl`, `EvenIsometry.inr`: the inclusions of the summands of `E ⊕ F`, and the
  transports `K ↦ K ⊕ 0`, `K ↦ 0 ⊕ K` of operators along them.
* `EvenIsometry.rot c s j₁ j₂ : R → M₁ ⊕ M₂`, `e ↦ (c j₁ e, s j₂ e)` for `c² + s² = 1`, and the
  rotation family `EvenIsometry.rotFamily j₁ j₂ t`, `t ∈ [0,1]`, from `(j₁, 0)` to `(0, j₂)`
  (vault `support_reduction_theorem_proof`, `standard_form_theorem_proof`: the maps `j_θ`,
  `k_θ`).
* `HilbertSubmodule.incl`: the inclusion of a closed graded submodule.
* `EvenIsometry.factor j j' h`: if `j(E) ⊆ j'(E')`, the even isometry `w : E → E'` with
  `j' ∘ w = j`; `EvenIsometry.factorUnitary` if the ranges agree.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E F R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule A F]
  [NormedAddCommGroup R] [NormedSpace ℂ R] [SMul Aᵐᵒᵖ R] [CStarModule Aᵐᵒᵖ R] [CompleteSpace R]
  [GradedHilbertModule A R]

namespace EvenIsometry

/-! ### The summands of a direct sum -/

variable (A E F) in
/-- The inclusion `E → E ⊕ F`, `e ↦ (e, 0)`. -/
def inl : EvenIsometry A E (E ⊕[A] F) where
  toLinearMap := (Adjointable.inl A E F).toLinearMap
  map_smul_op' e a := (Adjointable.inl A E F).map_smul_op e a
  hinner_map' e e' := by
    change ⟪Adjointable.inl A E F e, Adjointable.inl A E F e'⟫_[A] = ⟪e, e'⟫_[A]
    rw [Adjointable.hinner_adjoint]; rfl
  map_gradingOp' e :=
    DirectSum.ext rfl (show (0 : F) = gradingOp A (0 : F) from (_root_.map_zero _).symm)

variable (A E F) in
/-- The inclusion `F → E ⊕ F`, `f ↦ (0, f)`. -/
def inr : EvenIsometry A F (E ⊕[A] F) where
  toLinearMap := (Adjointable.inr A E F).toLinearMap
  map_smul_op' e a := (Adjointable.inr A E F).map_smul_op e a
  hinner_map' e e' := by
    change ⟪Adjointable.inr A E F e, Adjointable.inr A E F e'⟫_[A] = ⟪e, e'⟫_[A]
    rw [Adjointable.hinner_adjoint]; rfl
  map_gradingOp' e :=
    DirectSum.ext (show (0 : E) = gradingOp A (0 : E) from (_root_.map_zero _).symm) rfl

lemma inl_apply (e : E) : inl A E F e = Adjointable.inl A E F e := rfl
lemma inr_apply (f : F) : inr A E F f = Adjointable.inr A E F f := rfl

/-- `K ⊕ 0` is the transport of `K` along `E → E ⊕ F`. -/
lemma isEmb_inl (K : 𝓛[A](E)) : IsEmb (inl A E F) K (K.blockDiag (0 : 𝓛[A](F))) where
  comm _ := rfl
  comm_adj _ := rfl
  range y := ⟨K y.1, rfl⟩
  range_adj y := ⟨K.adjoint y.1, DirectSum.ext rfl rfl⟩

/-- `0 ⊕ K` is the transport of `K` along `F → E ⊕ F`. -/
lemma isEmb_inr (K : 𝓛[A](F)) : IsEmb (inr A E F) K ((0 : 𝓛[A](E)).blockDiag K) where
  comm _ := rfl
  comm_adj _ := rfl
  range y := ⟨K y.2, rfl⟩
  range_adj y := ⟨K.adjoint y.2, DirectSum.ext rfl rfl⟩

/-! ### Rotations -/

lemma hinner_inl_inr (e : E) (f : F) :
    ⟪Adjointable.inl A E F e, Adjointable.inr A E F f⟫_[A] = 0 := by
  rw [Adjointable.hinner_adjoint]
  exact hinner_zero_right e

lemma hinner_inr_inl (f : F) (e : E) :
    ⟪Adjointable.inr A E F f, Adjointable.inl A E F e⟫_[A] = 0 := by
  rw [Adjointable.hinner_adjoint]
  exact hinner_zero_right f

/-- The even isometry `e ↦ (c j₁(e), s j₂(e))` into `M₁ ⊕ M₂`, for `c² + s² = 1`. -/
def rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (j₁ : EvenIsometry A R E) (j₂ : EvenIsometry A R F) :
    EvenIsometry A R (E ⊕[A] F) where
  toLinearMap := (c : ℂ) • ((Adjointable.inl A E F).toLinearMap ∘ₗ j₁.toLinearMap) +
    (s : ℂ) • ((Adjointable.inr A E F).toLinearMap ∘ₗ j₂.toLinearMap)
  map_smul_op' e a := DirectSum.ext
    (by
      change (c : ℂ) • j₁ (e <• a) + (s : ℂ) • (0 : E) = ((c : ℂ) • j₁ e + (s : ℂ) • (0 : E)) <• a
      rw [smul_zero, add_zero, add_zero, j₁.map_smul_op, smul_op_smul_complex])
    (by
      change (c : ℂ) • (0 : F) + (s : ℂ) • j₂ (e <• a) = ((c : ℂ) • (0 : F) + (s : ℂ) • j₂ e) <• a
      rw [smul_zero, zero_add, zero_add, j₂.map_smul_op, smul_op_smul_complex])
  hinner_map' e e' := by
    change ⟪(c : ℂ) • Adjointable.inl A E F (j₁ e) + (s : ℂ) • Adjointable.inr A E F (j₂ e),
      (c : ℂ) • Adjointable.inl A E F (j₁ e') + (s : ℂ) • Adjointable.inr A E F (j₂ e')⟫_[A] =
        ⟪e, e'⟫_[A]
    have hl : ∀ x x' : E, ⟪Adjointable.inl A E F x, Adjointable.inl A E F x'⟫_[A] = ⟪x, x'⟫_[A] :=
      fun x x' => by rw [Adjointable.hinner_adjoint]; rfl
    have hr : ∀ y y' : F, ⟪Adjointable.inr A E F y, Adjointable.inr A E F y'⟫_[A] = ⟪y, y'⟫_[A] :=
      fun y y' => by rw [Adjointable.hinner_adjoint]; rfl
    have hcs : ((c : ℂ) * c + s * s) = 1 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h
      simpa [sq] using this
    simp only [hinner_add_left, hinner_add_right, hinner_smul_left, hinner_smul_right, hl, hr,
      hinner_inl_inr, hinner_inr_inl, j₁.hinner_map, j₂.hinner_map, smul_zero, add_zero,
      zero_add, Complex.star_def, Complex.conj_ofReal, smul_smul]
    rw [← add_smul, hcs, one_smul]
  map_gradingOp' e := DirectSum.ext
    (by
      change (c : ℂ) • j₁ (gradingOp A e) + (s : ℂ) • (0 : E) =
        gradingOp A ((c : ℂ) • j₁ e + (s : ℂ) • (0 : E))
      rw [smul_zero, add_zero, add_zero, j₁.map_gradingOp, _root_.map_smul])
    (by
      change (c : ℂ) • (0 : F) + (s : ℂ) • j₂ (gradingOp A e) =
        gradingOp A ((c : ℂ) • (0 : F) + (s : ℂ) • j₂ e)
      rw [smul_zero, zero_add, zero_add, j₂.map_gradingOp, _root_.map_smul])

lemma rot_apply (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (j₁ : EvenIsometry A R E)
    (j₂ : EvenIsometry A R F) (e : R) :
    rot c s h j₁ j₂ e = (c : ℂ) • Adjointable.inl A E F (j₁ e) +
      (s : ℂ) • Adjointable.inr A E F (j₂ e) := rfl

lemma rot_one_zero (j₁ : EvenIsometry A R E) (j₂ : EvenIsometry A R F) :
    rot 1 0 (by norm_num) j₁ j₂ = (inl A E F).comp j₁ := ext fun e => by
  rw [rot_apply]
  simp
  rfl

lemma rot_zero_one (j₁ : EvenIsometry A R E) (j₂ : EvenIsometry A R F) :
    rot 0 1 (by norm_num) j₁ j₂ = (inr A E F).comp j₂ := ext fun e => by
  rw [rot_apply]
  simp
  rfl

/-- The rotation family `t ↦ (cos(tπ/2) j₁, sin(tπ/2) j₂)`, `t ∈ [0,1]`. -/
def rotFamily (j₁ : EvenIsometry A R E) (j₂ : EvenIsometry A R F) (t : unitInterval) :
    EvenIsometry A R (E ⊕[A] F) :=
  rot (Real.cos (t * (Real.pi / 2))) (Real.sin (t * (Real.pi / 2)))
    (Real.cos_sq_add_sin_sq _) j₁ j₂

lemma rotFamily_zero (j₁ : EvenIsometry A R E) (j₂ : EvenIsometry A R F) :
    rotFamily j₁ j₂ 0 = (inl A E F).comp j₁ := by
  rw [← rot_one_zero j₁ j₂]
  unfold rotFamily
  congr 1 <;> simp

lemma rotFamily_one (j₁ : EvenIsometry A R E) (j₂ : EvenIsometry A R F) :
    rotFamily j₁ j₂ 1 = (inr A E F).comp j₂ := by
  rw [← rot_zero_one j₁ j₂]
  unfold rotFamily
  congr 1 <;> simp

lemma continuous_rotFamily (j₁ : EvenIsometry A R E) (j₂ : EvenIsometry A R F) (e : R) :
    Continuous fun t => rotFamily j₁ j₂ t e := by
  have h : ∀ t : unitInterval, rotFamily j₁ j₂ t e =
      ((Real.cos (t * (Real.pi / 2)) : ℝ) : ℂ) • Adjointable.inl A E F (j₁ e) +
        ((Real.sin (t * (Real.pi / 2)) : ℝ) : ℂ) • Adjointable.inr A E F (j₂ e) := fun _ => rfl
  simp only [h]
  fun_prop

/-! ### Factoring through an isometry with larger range -/

/-- If `j(E) ⊆ j'(F)`, the map `w : E → F` with `j' ∘ w = j`. -/
def factorFun (j : EvenIsometry A E R) (j' : EvenIsometry A F R)
    (h : Set.range j ⊆ Set.range j') (e : E) : F := Classical.choose (h ⟨e, rfl⟩)

lemma apply_factorFun (j : EvenIsometry A E R) (j' : EvenIsometry A F R)
    (h : Set.range j ⊆ Set.range j') (e : E) : j' (factorFun j j' h e) = j e :=
  Classical.choose_spec (h ⟨e, rfl⟩)

/-- If `j(E) ⊆ j'(F)`, the even isometry `w : E → F` with `j' ∘ w = j`. -/
def factor (j : EvenIsometry A E R) (j' : EvenIsometry A F R) (h : Set.range j ⊆ Set.range j') :
    EvenIsometry A E F where
  toLinearMap :=
    { toFun := factorFun j j' h
      map_add' := fun e e' => j'.injective (by simp [apply_factorFun])
      map_smul' := fun c e => j'.injective (by simp [apply_factorFun]) }
  map_smul_op' e a := j'.injective (by
    change j' (factorFun j j' h (e <• a)) = j' (factorFun j j' h e <• a)
    rw [j'.map_smul_op, apply_factorFun, apply_factorFun, j.map_smul_op])
  hinner_map' e e' := by
    change ⟪factorFun j j' h e, factorFun j j' h e'⟫_[A] = ⟪e, e'⟫_[A]
    rw [← j'.hinner_map, apply_factorFun, apply_factorFun, j.hinner_map]
  map_gradingOp' e := j'.injective (by
    change j' (factorFun j j' h (gradingOp A e)) = j' (gradingOp A (factorFun j j' h e))
    rw [j'.map_gradingOp, apply_factorFun, apply_factorFun, j.map_gradingOp])

@[simp] lemma apply_factor (j : EvenIsometry A E R) (j' : EvenIsometry A F R)
    (h : Set.range j ⊆ Set.range j') (e : E) : j' (factor j j' h e) = j e :=
  apply_factorFun j j' h e

/-- If `j(E) = j'(F)`, the even unitary `w : E → F` with `j' ∘ w = j`. -/
def factorUnitary (j : EvenIsometry A E R) (j' : EvenIsometry A F R)
    (h : Set.range j = Set.range j') : EvenUnitary A E F where
  toLinearMap := (factor j j' h.le).toLinearMap
  map_smul_op' := (factor j j' h.le).map_smul_op'
  hinner_map' := (factor j j' h.le).hinner_map'
  surjective' f := by
    obtain ⟨e, he⟩ := h.ge ⟨f, rfl⟩
    exact ⟨e, j'.injective ((apply_factor j j' h.le e).trans he)⟩
  map_gradingOp' := (factor j j' h.le).map_gradingOp'

@[simp] lemma apply_factorUnitary (j : EvenIsometry A E R) (j' : EvenIsometry A F R)
    (h : Set.range j = Set.range j') (e : E) : j' (factorUnitary j j' h e) = j e :=
  apply_factor j j' h.le e

end EvenIsometry

/-- `(φ ⊕ φ')(f) = ι₁_*(φ(f)) + ι₂_*(φ'(f))` for the summand inclusions `ι₁, ι₂`. -/
theorem directSum_eq_add {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]
    (φ : C →⋆ᵍ 𝒦[A](E)) (φ' : C →⋆ᵍ 𝒦[A](F)) (f : C) :
    φ.directSum φ' f = (EvenIsometry.inl A E F).embCompacts (φ f) +
      (EvenIsometry.inr A E F).embCompacts (φ' f) := by
  refine Subtype.ext ?_
  change (φ f : 𝓛[A](E)).blockDiag (φ' f : 𝓛[A](F)) =
    ((EvenIsometry.inl A E F).embCompacts (φ f) : 𝓛[A](E ⊕[A] F)) +
      ((EvenIsometry.inr A E F).embCompacts (φ' f) : 𝓛[A](E ⊕[A] F))
  rw [EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inl (φ f : 𝓛[A](E))),
    EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inr (φ' f : 𝓛[A](F)))]
  ext x
  · change (φ f : 𝓛[A](E)) x.1 = (φ f : 𝓛[A](E)) x.1 + 0
    rw [add_zero]
  · change (φ' f : 𝓛[A](F)) x.2 = 0 + (φ' f : 𝓛[A](F)) x.2
    rw [zero_add]

/-! ### Closed graded submodules -/

namespace HilbertSubmodule

/-- The inclusion of a closed graded submodule, an even isometry. -/
def incl (N : HilbertSubmodule A E) : EvenIsometry A N.toSubmodule E where
  toLinearMap := N.toSubmodule.subtype
  map_smul_op' _ _ := rfl
  hinner_map' _ _ := rfl
  map_gradingOp' _ := rfl

@[simp] lemma incl_apply (N : HilbertSubmodule A E) (x : N.toSubmodule) : N.incl x = (x : E) :=
  rfl

lemma range_incl (N : HilbertSubmodule A E) : Set.range N.incl = (N.toSubmodule : Set E) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end HilbertSubmodule

end IndexTheory.HilbertModules

end
