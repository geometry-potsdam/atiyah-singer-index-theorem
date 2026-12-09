/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Completion
public import IndexTheory.HilbertModules.Stabilization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

/-!
# The standard graded Hilbert module

Vault: `definitions/standard_hilbert_module.md`, `statements/graded_kasparov_stabilization.md`.

The vault defines `Ĥ_A = ℓ̂² ⊗ A` with `ℓ̂² = L²([0,∞)) ⊕ L²([0,∞))`. By Step 2 of the proof of
the stabilization theorem, a homogeneous orthonormal basis of `ℓ̂²` gives a standard coordinate
system on `Ĥ_A`, and by `StandardCoordinates.unique` a graded Hilbert module with a standard
coordinate system is unique up to an even unitary. Here the standard module is constructed
directly in these coordinates:

* `PreStandardModule A`: finitely supported families `(a_p)`, `p ∈ {even, odd} × ℕ`, in `A`, with
  `⟨a, b⟩ = ∑_p a_p⋆ b_p`, the right action `(a c)_p = a_p c` and the grading
  `(γ a)_p = (-1)^{deg p} ε_A(a_p)`; an inner-product `A`-module.
* `StandardModule A`: its completion, the graded Hilbert `A`-module `ℓ̂²(A)`.
* `StandardModule.coordinates A : StandardCoordinates A (StandardModule A)`, with
  `i_p(a) = a δ_p`.
* `StandardModule.stabilization`: `E ⊕ Ĥ_A ≅ Ĥ_A` for `E` countably generated in the multiplier
  module (vault `graded_kasparov_stabilization`), and the examples `E = A` and `E = Ĥ_A`.

Plain version only.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

@[simp] lemma star_degreeSign (d : Bool) : star (degreeSign d) = degreeSign d := by
  cases d <;> simp

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Finitely supported families `(a_p)` in `A`, indexed by a degree and a natural number: the
algebraic direct sum of countably many even and countably many odd copies of `A`. -/
def PreStandardModule : Type _ := (Bool × ℕ) →₀ A

namespace PreStandardModule

variable {A}

instance : AddCommGroup (PreStandardModule A) :=
  inferInstanceAs (AddCommGroup ((Bool × ℕ) →₀ A))
instance : Module ℂ (PreStandardModule A) := inferInstanceAs (Module ℂ ((Bool × ℕ) →₀ A))
instance : FunLike (PreStandardModule A) (Bool × ℕ) A :=
  inferInstanceAs (FunLike ((Bool × ℕ) →₀ A) (Bool × ℕ) A)
/-- The right action `(a c)_p = a_p c`. -/
instance : SMul Aᵐᵒᵖ (PreStandardModule A) := inferInstanceAs (SMul Aᵐᵒᵖ ((Bool × ℕ) →₀ A))

@[ext] lemma ext {x y : PreStandardModule A} (h : ∀ i, x i = y i) : x = y := Finsupp.ext h

@[simp] lemma add_apply (x y : PreStandardModule A) (i : Bool × ℕ) : (x + y) i = x i + y i := rfl
@[simp] lemma smul_apply (c : ℂ) (x : PreStandardModule A) (i : Bool × ℕ) :
    (c • x) i = c • x i := rfl
@[simp] lemma zero_apply (i : Bool × ℕ) : (0 : PreStandardModule A) i = 0 := rfl
@[simp] lemma smul_op_apply (x : PreStandardModule A) (a : A) (i : Bool × ℕ) :
    (x <• a) i = x i * a := rfl

/-- The support of a finitely supported family. -/
def support (x : PreStandardModule A) : Finset (Bool × ℕ) := Finsupp.support x

lemma notMem_support {x : PreStandardModule A} {i : Bool × ℕ} : i ∉ support x ↔ x i = 0 :=
  Finsupp.notMem_support_iff

/-- The family `a δ_p`. -/
def single (p : Bool × ℕ) (a : A) : PreStandardModule A := Finsupp.single p a

@[simp] lemma single_apply_self (p : Bool × ℕ) (a : A) : single p a p = a :=
  Finsupp.single_eq_same

lemma single_apply_of_ne {p i : Bool × ℕ} (h : i ≠ p) (a : A) : single p a i = 0 :=
  Finsupp.single_eq_of_ne h

lemma support_single_subset (p : Bool × ℕ) (a : A) : support (single p a) ⊆ {p} :=
  Finsupp.support_single_subset

lemma smul_single (c : ℂ) (p : Bool × ℕ) (a : A) : c • single p a = single p (c • a) :=
  Finsupp.smul_single c p a

/-! ### The inner product -/

/-- `⟨a, b⟩ = ∑_p a_p⋆ b_p`. -/
def innerA (x y : PreStandardModule A) : A := ∑ i ∈ support x, star (x i) * y i

lemma innerA_eq_sum {x : PreStandardModule A} {s : Finset (Bool × ℕ)} (hs : support x ⊆ s)
    (y : PreStandardModule A) : innerA x y = ∑ i ∈ s, star (x i) * y i :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support.1 hi, star_zero, zero_mul]

lemma innerA_eq_sum' (x : PreStandardModule A) {y : PreStandardModule A}
    {s : Finset (Bool × ℕ)} (hs : support y ⊆ s) : innerA x y = ∑ i ∈ s, star (x i) * y i := by
  rw [innerA_eq_sum (s := support x ∪ s) Finset.subset_union_left]
  exact (Finset.sum_subset Finset.subset_union_right fun i _ hi => by
    rw [notMem_support.1 fun h => hi (hs h), mul_zero]).symm

instance : Inner Aᵐᵒᵖ (PreStandardModule A) := ⟨fun x y => op (innerA x y)⟩

instance : Norm (PreStandardModule A) := ⟨fun x => √‖inner Aᵐᵒᵖ x x‖⟩

lemma inner_def (x y : PreStandardModule A) : inner Aᵐᵒᵖ x y = op (innerA x y) := rfl

/-- The finitely supported families form an inner-product `A`-module. -/
instance instCStarModule : CStarModule Aᵐᵒᵖ (PreStandardModule A) where
  inner_add_right {x y z} := by
    rw [inner_def, inner_def, inner_def, ← op_add]
    congr 1
    simp only [innerA, add_apply, mul_add, Finset.sum_add_distrib]
  inner_self_nonneg {x} := by
    rw [inner_def, MulOpposite.op_nonneg]
    exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg (x i)
  inner_self {x} := by
    rw [inner_def, op_eq_zero_iff]
    constructor
    · intro h
      ext i
      by_contra hi
      have hmem : i ∈ support x := by
        by_contra hn
        exact hi (notMem_support.1 hn)
      exact hi (star_mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => star_mul_self_nonneg (x j)).1 h i hmem))
    · rintro rfl
      exact Finset.sum_eq_zero fun i _ => by rw [zero_apply, mul_zero]
  inner_op_smul_right {a x y} := by
    induction a using MulOpposite.rec' with | _ a => ?_
    change op (innerA x (y <• a)) = op a * op (innerA x y)
    rw [← op_mul]
    congr 1
    simp only [innerA, smul_op_apply, Finset.sum_mul, mul_assoc]
  inner_smul_right_complex {c x y} := by
    rw [inner_def, inner_def, ← op_smul]
    congr 1
    simp only [innerA, smul_apply, mul_smul_comm, Finset.smul_sum]
  star_inner x y := by
    rw [inner_def, inner_def, ← op_star]
    congr 1
    rw [innerA_eq_sum (s := support x ∪ support y) Finset.subset_union_left,
      innerA_eq_sum (s := support x ∪ support y) Finset.subset_union_right, star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]
  norm_eq_sqrt_norm_inner_self _ := rfl

instance : NormedAddCommGroup (PreStandardModule A) :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore Aᵐᵒᵖ)

instance : NormedSpace ℂ (PreStandardModule A) := .ofCore (CStarModule.normedSpaceCore Aᵐᵒᵖ)

lemma hinner_def (x y : PreStandardModule A) : ⟪x, y⟫_[A] = innerA x y := rfl

lemma hinner_single (p : Bool × ℕ) (a : A) (x : PreStandardModule A) :
    ⟪single p a, x⟫_[A] = star a * x p := by
  rw [hinner_def, innerA_eq_sum (support_single_subset p a), Finset.sum_singleton,
    single_apply_self]

/-- The coordinates are bounded: `‖x_p‖ ≤ ‖x‖`, since `x_p⋆ x_p ≤ ∑_q x_q⋆ x_q`. -/
lemma norm_apply_le (x : PreStandardModule A) (p : Bool × ℕ) : ‖x p‖ ≤ ‖x‖ := by
  have hle : star (x p) * x p ≤ ⟪x, x⟫_[A] := by
    rw [hinner_def, innerA_eq_sum (s := insert p (support x)) (Finset.subset_insert _ _)]
    exact Finset.single_le_sum (f := fun i => star (x i) * x i)
      (fun i _ => star_mul_self_nonneg (x i)) (Finset.mem_insert_self p _)
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg (x p))
  rw [CStarRing.norm_star_mul_self, ← norm_sq_eq_norm_hinner, ← sq] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h

/-- The `p`-th coordinate as a bounded linear map. -/
def evalCLM (p : Bool × ℕ) : PreStandardModule A →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun x => x p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun x => by rw [one_mul]; exact norm_apply_le x p

@[simp] lemma evalCLM_apply (p : Bool × ℕ) (x : PreStandardModule A) : evalCLM p x = x p := rfl

/-! ### The grading -/

/-- `(γ a)_p = (-1)^{deg p} ε_A(a_p)`. -/
def gradingFun (x : PreStandardModule A) : PreStandardModule A :=
  Finsupp.onFinset (support x) (fun i => degreeSign i.1 • grading (x i)) fun i hi => by
    by_contra hn
    exact hi (by rw [notMem_support.1 hn, map_zero, smul_zero])

@[simp] lemma gradingFun_apply (x : PreStandardModule A) (i : Bool × ℕ) :
    gradingFun x i = degreeSign i.1 • grading (x i) := rfl

lemma support_gradingFun_subset (x : PreStandardModule A) :
    support (gradingFun x) ⊆ support x := Finsupp.support_onFinset_subset

/-- The finitely supported families form a graded inner-product `A`-module. -/
instance instGradedHilbertModule : GradedHilbertModule A (PreStandardModule A) where
  gradingOp :=
    { toFun := gradingFun
      map_add' := fun x y => ext fun i => by
        simp only [gradingFun_apply, add_apply, map_add, smul_add]
      map_smul' := fun c x => ext fun i => by
        simp only [gradingFun_apply, smul_apply, map_smul, RingHom.id_apply]
        exact smul_comm _ _ _ }
  gradingOp_gradingOp x := ext fun i => by
    change degreeSign i.1 • grading (degreeSign i.1 • grading (x i)) = x i
    rw [map_smul, smul_smul, degreeSign_mul_self, one_smul, Grading.grading_grading]
  gradingOp_smul_op x a := ext fun i => by
    change degreeSign i.1 • grading (x i * a) = (degreeSign i.1 • grading (x i)) * grading a
    rw [map_mul, smul_mul_assoc]
  hinner_gradingOp x y := by
    change innerA (gradingFun x) (gradingFun y) = grading (innerA x y)
    rw [innerA_eq_sum (support_gradingFun_subset x), innerA, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradingFun_apply, gradingFun_apply, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      star_degreeSign, degreeSign_mul_self, one_smul, map_mul, map_star]

lemma gradingOp_apply (x : PreStandardModule A) (i : Bool × ℕ) :
    gradingOp A x i = degreeSign i.1 • grading (x i) := rfl

lemma gradingOp_single (p : Bool × ℕ) (a : A) :
    gradingOp A (single p a) = single p (degreeSign p.1 • grading a) := ext fun i => by
  rw [gradingOp_apply]
  by_cases h : i = p
  · subst h
    rw [single_apply_self, single_apply_self]
  · rw [single_apply_of_ne h, single_apply_of_ne h, map_zero, smul_zero]

end PreStandardModule

/-- The **standard graded Hilbert `A`-module** `Ĥ_A` (vault `standard_hilbert_module`), realized
as `ℓ̂²(A)`: the completion of the finitely supported families `(a_p)`, `p ∈ {even, odd} × ℕ`,
for `⟨a, b⟩ = ∑_p a_p⋆ b_p`. -/
abbrev StandardModule : Type _ := HilbertCompletion A (PreStandardModule A)

namespace StandardModule

open HilbertCompletion PreStandardModule

/-- The `p`-th coordinate `Ĥ_A → A`, the adjoint of `i_p`. -/
def coordAdjoint (p : Bool × ℕ) : StandardModule A →L[ℂ] A := extend A (evalCLM p)

@[simp] lemma coordAdjoint_toCompl (p : Bool × ℕ) (x : PreStandardModule A) :
    coordAdjoint A p (toCompl A x) = x p := extend_toCompl _ x

/-- The coordinate map `i_p : A → Ĥ_A`, `a ↦ a δ_p`, with adjoint the `p`-th coordinate. -/
def coord (p : Bool × ℕ) : 𝓛[A](A, StandardModule A) :=
  ⟨fun a => toCompl A (single p a), fun u => coordAdjoint A p u, fun a u => by
    induction u using HilbertCompletion.induction_on with
    | hP =>
      exact isClosed_eq (continuous_const.hinner continuous_id)
        (continuous_const.hinner (coordAdjoint A p).continuous)
    | h x => rw [hinner_toCompl, coordAdjoint_toCompl, hinner_self_def, hinner_single]⟩

@[simp] lemma coord_apply (p : Bool × ℕ) (a : A) : coord A p a = toCompl A (single p a) := rfl

@[simp] lemma coord_adjoint_apply (p : Bool × ℕ) (u : StandardModule A) :
    (coord A p).adjoint u = coordAdjoint A p u := rfl

/-- The standard coordinate system of the standard module. -/
def coordinates : StandardCoordinates A (StandardModule A) where
  coord := coord A
  adj_comp_coord p q := Adjointable.ext fun a => by
    change coordAdjoint A p (toCompl A (single q a)) = (if p = q then Adjointable.id A A else 0) a
    rw [coordAdjoint_toCompl]
    by_cases h : p = q
    · subst h
      simp
    · simp [h, single_apply_of_ne h]
  hasDegree p a := by
    change toCompl A (single p (grading a)) =
      degreeSign p.1 • gradingOp A (toCompl A (single p a))
    rw [gradingOp_toCompl, gradingOp_single, ← map_smul, smul_single, smul_smul,
      degreeSign_mul_self, one_smul]
  dense := by
    refine Dense.mono ?_ (denseRange_toCompl (A := A) (M := PreStandardModule A))
    rintro _ ⟨x, rfl⟩
    have hx : toCompl A x = ∑ i ∈ support x, toCompl A (single i (x i)) := by
      rw [← map_sum]
      exact congrArg (toCompl A) (Finsupp.sum_single x).symm
    rw [SetLike.mem_coe, hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(i, x i), rfl⟩

variable {A}
variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]

/-- **Graded Kasparov stabilization** (vault `graded_kasparov_stabilization`): if the graded
Hilbert `A`-module `E` is countably generated in the multiplier module, i.e. there are
adjointable maps `m_k : A → E` with `E = closure (span {m_k(a)})`, then there is an even unitary
`E ⊕ Ĥ_A → Ĥ_A`. -/
theorem stabilization (hE : CountablyGeneratedInMultiplier A E) :
    Nonempty (EvenUnitary A (E ⊕[A] StandardModule A) (StandardModule A)) :=
  kasparov_stabilization (coordinates A) hE

/-- Stabilization for (ordinarily) countably generated modules (Lance, Theorem 6.2). -/
theorem stabilization_of_countablyGenerated (hE : CountablyGenerated A E) :
    Nonempty (EvenUnitary A (E ⊕[A] StandardModule A) (StandardModule A)) :=
  stabilization hE.inMultiplier

variable (A)

/-- `A ⊕ Ĥ_A ≅ Ĥ_A`, for every graded C⋆-algebra `A`. -/
theorem stabilization_self :
    Nonempty (EvenUnitary A (A ⊕[A] StandardModule A) (StandardModule A)) :=
  stabilization countablyGeneratedInMultiplier_self

/-- `Ĥ_A` is countably generated in the multiplier module, for every `A`. -/
theorem countablyGeneratedInMultiplier : CountablyGeneratedInMultiplier A (StandardModule A) :=
  (coordinates A).countablyGeneratedInMultiplier

/-- `Ĥ_A ⊕ Ĥ_A ≅ Ĥ_A`. -/
theorem stabilization_standard :
    Nonempty (EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)) :=
  stabilization (countablyGeneratedInMultiplier A)

end StandardModule

end IndexTheory.HilbertModules

end
