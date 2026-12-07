/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.GradedAlgebra
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

/-!
# Closed ⋆-ideals of C⋆-algebras

Vault: `definitions/c_star_algebra_conventions.md` ("a closed ideal is a norm-closed two-sided
ideal").

Mathlib has `TwoSidedIdeal`, which is purely algebraic (no closedness, no `star`, no `ℂ`-scalars),
and nothing for closed ideals of C⋆-algebras. We define:

* `ClosedStarIdeal A`: a norm-closed `NonUnitalStarSubalgebra ℂ A` absorbing multiplication by `A`
  on both sides. Every closed two-sided ideal of a C⋆-algebra is automatically closed under `⋆`
  and under `ℂ`-scalars, but this needs approximate units; we take both as part of the definition.
  Being a closed ⋆-subalgebra, a closed ⋆-ideal is a C⋆-algebra (via Mathlib's
  `NonUnitalStarSubalgebra.nonUnitalCStarAlgebra`).
* `ClosedStarIdeal.toTwoSidedIdeal`: the underlying Mathlib `TwoSidedIdeal`.
* The complete lattice structure (intersections).
* `ClosedStarIdeal.ofClosure`: the closure of the `ℂ`-span of a set that is closed under `⋆` and
  under multiplication by `A` on both sides; `map_mem_of_mem_closure_span` reduces statements
  about it to the generators.
* `ClosedStarIdeal.GradingInvariant`: a grading-invariant closed ⋆-ideal of a graded C⋆-algebra is
  a graded C⋆-algebra with the restricted grading.

Quotients `A ⧸ I` are not formalized.
-/

noncomputable section

namespace IndexTheory

open IndexTheory.HilbertModules

/-! ### Closures of spans -/

/-- To show that a continuous linear map `f` sends the closed `ℂ`-span of `s` into a closed
`ℂ`-submodule-like set `p`, it suffices to check it on `s`. -/
lemma map_mem_of_mem_closure_span {M N F S : Type*}
    [AddCommMonoid M] [Module ℂ M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul ℂ M]
    [AddCommMonoid N] [Module ℂ N] [TopologicalSpace N]
    [FunLike F M N] [LinearMapClass F ℂ M N] [SetLike S N] [AddSubmonoidClass S N]
    [SMulMemClass S ℂ N]
    {s : Set M} {p : S} (hp : IsClosed (p : Set N)) (f : F) (hf : Continuous f)
    (hs : ∀ x ∈ s, f x ∈ p) {x : M} (hx : x ∈ (Submodule.span ℂ s).topologicalClosure) :
    f x ∈ p := by
  have hspan : ∀ y ∈ Submodule.span ℂ s, f y ∈ p := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y h => exact hs y h
    | zero => rw [map_zero]; exact zero_mem p
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact SMulMemClass.smul_mem c hy
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal (fun y (hy : y ∈ (Submodule.span ℂ s : Set M)) => hspan y hy)
    (hp.preimage hf) hx

/-! ### Closed ⋆-ideals -/

/-- A **closed ⋆-ideal** of a C⋆-algebra `A`: a norm-closed ⋆-subalgebra that absorbs
multiplication by `A` on both sides. -/
structure ClosedStarIdeal (A : Type*) [NonUnitalCStarAlgebra A]
    extends NonUnitalStarSubalgebra ℂ A where
  mul_mem_left' : ∀ (a : A) {x : A}, x ∈ carrier → a * x ∈ carrier
  mul_mem_right' : ∀ {x : A} (a : A), x ∈ carrier → x * a ∈ carrier
  isClosed' : IsClosed carrier

namespace ClosedStarIdeal

variable {A : Type*} [NonUnitalCStarAlgebra A]

instance : SetLike (ClosedStarIdeal A) A where
  coe I := I.carrier
  coe_injective := fun I J h => by
    rcases I with ⟨I, _, _, _⟩
    rcases J with ⟨J, _, _, _⟩
    congr
    exact SetLike.coe_injective h

instance : PartialOrder (ClosedStarIdeal A) := .ofSetLike (ClosedStarIdeal A)

lemma le_def {I J : ClosedStarIdeal A} : I ≤ J ↔ ∀ ⦃x⦄, x ∈ I → x ∈ J := Iff.rfl

instance : NonUnitalSubringClass (ClosedStarIdeal A) A where
  add_mem {I} := I.add_mem'
  zero_mem I := I.zero_mem'
  mul_mem {I} := I.mul_mem'
  neg_mem {I} _ hx := I.toNonUnitalStarSubalgebra.neg_mem hx

instance : SMulMemClass (ClosedStarIdeal A) ℂ A where
  smul_mem {I} c _ hx := I.smul_mem' c hx

instance : StarMemClass (ClosedStarIdeal A) A where
  star_mem {I} _ hx := I.star_mem' hx

variable (I J : ClosedStarIdeal A)

/-- A closed ⋆-ideal is closed (as an instance, so that Mathlib's
`NonUnitalStarSubalgebra.nonUnitalCStarAlgebra` makes it a C⋆-algebra). -/
instance instIsClosed : IsClosed (I : Set A) := I.isClosed'

/-- A closed ⋆-ideal is a C⋆-algebra. -/
example : NonUnitalCStarAlgebra I := inferInstance

lemma isClosed : IsClosed (I : Set A) := I.isClosed'

@[ext] lemma ext {I J : ClosedStarIdeal A} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

@[simp] lemma mem_carrier {x : A} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp] lemma mem_toNonUnitalStarSubalgebra {x : A} :
    x ∈ I.toNonUnitalStarSubalgebra ↔ x ∈ I := Iff.rfl

@[simp] lemma coe_toNonUnitalStarSubalgebra :
    (I.toNonUnitalStarSubalgebra : Set A) = I := rfl

lemma toNonUnitalStarSubalgebra_injective :
    Function.Injective (toNonUnitalStarSubalgebra : ClosedStarIdeal A → _) :=
  fun _ _ h => ext fun x => by
    rw [← mem_toNonUnitalStarSubalgebra, h, mem_toNonUnitalStarSubalgebra]

variable {I} in
lemma mul_mem_left (a : A) {x : A} (hx : x ∈ I) : a * x ∈ I := I.mul_mem_left' a hx

variable {I} in
lemma mul_mem_right {x : A} (hx : x ∈ I) (a : A) : x * a ∈ I := I.mul_mem_right' a hx

/-! #### The underlying two-sided ideal -/

/-- The underlying (algebraic) two-sided ideal. -/
def toTwoSidedIdeal : TwoSidedIdeal A :=
  .mk' I (zero_mem I) add_mem neg_mem (fun hy => mul_mem_left _ hy) (fun hx => mul_mem_right hx _)

@[simp] lemma mem_toTwoSidedIdeal {x : A} : x ∈ I.toTwoSidedIdeal ↔ x ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-! #### Intersections and the complete lattice structure -/

instance : InfSet (ClosedStarIdeal A) where
  sInf S :=
    { toNonUnitalStarSubalgebra := sInf (toNonUnitalStarSubalgebra '' S)
      mul_mem_left' a _ hx := NonUnitalStarAlgebra.mem_sInf.mpr <| by
        rintro _ ⟨I, hI, rfl⟩
        exact I.mul_mem_left' a (NonUnitalStarAlgebra.mem_sInf.mp hx _ ⟨I, hI, rfl⟩)
      mul_mem_right' a hx := NonUnitalStarAlgebra.mem_sInf.mpr <| by
        rintro _ ⟨I, hI, rfl⟩
        exact I.mul_mem_right' a (NonUnitalStarAlgebra.mem_sInf.mp hx _ ⟨I, hI, rfl⟩)
      isClosed' := by
        change IsClosed ((sInf (toNonUnitalStarSubalgebra '' S) : NonUnitalStarSubalgebra ℂ A) :
          Set A)
        rw [NonUnitalStarAlgebra.coe_sInf, Set.biInter_image]
        exact isClosed_biInter fun I _ => I.isClosed' }

@[simp] lemma mem_sInf {S : Set (ClosedStarIdeal A)} {x : A} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ sInf (toNonUnitalStarSubalgebra '' S) ↔ _
  simp [NonUnitalStarAlgebra.mem_sInf]

@[simp] lemma coe_sInf (S : Set (ClosedStarIdeal A)) : (↑(sInf S) : Set A) = ⋂ I ∈ S, ↑I := by
  ext x; simp

instance : CompleteLattice (ClosedStarIdeal A) :=
  completeLatticeOfInf _ fun _ =>
    ⟨fun I hI _ hx => mem_sInf.mp hx I hI,
      fun _ hJ _ hx => mem_sInf.mpr fun _ hI => le_def.mp (hJ hI) hx⟩

@[simp] lemma mem_inf {x : A} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := by
  constructor
  · intro h
    exact ⟨le_def.mp inf_le_left h, le_def.mp inf_le_right h⟩
  · rintro ⟨hI, hJ⟩
    change x ∈ sInf {I, J}
    exact mem_sInf.mpr fun K hK => by rcases hK with rfl | rfl <;> assumption

@[simp] lemma mem_top {x : A} : x ∈ (⊤ : ClosedStarIdeal A) :=
  le_def.mp (le_top (a := ⊤)) (mem_sInf.mpr fun _ h => h.elim)

/-! #### Closed ⋆-ideals generated by ⋆-closed, absorbing sets -/

section OfClosure

variable {s : Set A}

lemma mul_mem_span_left (hl : ∀ a, ∀ x ∈ s, a * x ∈ s) (a : A) {x : A}
    (hx : x ∈ Submodule.span ℂ s) : a * x ∈ Submodule.span ℂ s := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span (hl a x h)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

lemma mul_mem_span_right (hr : ∀ a, ∀ x ∈ s, x * a ∈ s) (a : A) {x : A}
    (hx : x ∈ Submodule.span ℂ s) : x * a ∈ Submodule.span ℂ s := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span (hr a x h)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

lemma star_mem_span (hstar : ∀ x ∈ s, star x ∈ s) {x : A} (hx : x ∈ Submodule.span ℂ s) :
    star x ∈ Submodule.span ℂ s := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span (hstar x h)
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- Push a closed-span membership through a continuous map that preserves the span. -/
lemma map_mem_closure_of_span {f : A → A} (hf : Continuous f)
    (hspan : ∀ x ∈ Submodule.span ℂ s, f x ∈ Submodule.span ℂ s) {x : A}
    (hx : x ∈ (Submodule.span ℂ s).topologicalClosure) :
    f x ∈ (Submodule.span ℂ s).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  exact map_mem_closure hf hx fun y (hy : y ∈ (Submodule.span ℂ s : Set A)) => hspan y hy

/-- The closed ⋆-ideal `closure (span_ℂ s)` generated by a set `s` that is closed under `⋆` and
under multiplication by `A` on both sides. -/
def ofClosure (s : Set A) (hstar : ∀ x ∈ s, star x ∈ s) (hl : ∀ a, ∀ x ∈ s, a * x ∈ s)
    (hr : ∀ a, ∀ x ∈ s, x * a ∈ s) : ClosedStarIdeal A where
  carrier := (Submodule.span ℂ s).topologicalClosure
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' c _ hx := Submodule.smul_mem _ c hx
  mul_mem' {_ y} hx _ :=
    map_mem_closure_of_span (continuous_id.mul continuous_const)
      (fun _ hz => mul_mem_span_right hr y hz) hx
  star_mem' hx := map_mem_closure_of_span continuous_star (fun _ hz => star_mem_span hstar hz) hx
  mul_mem_left' a _ hx :=
    map_mem_closure_of_span (continuous_const.mul continuous_id)
      (fun _ hz => mul_mem_span_left hl a hz) hx
  mul_mem_right' a hx :=
    map_mem_closure_of_span (continuous_id.mul continuous_const)
      (fun _ hz => mul_mem_span_right hr a hz) hx
  isClosed' := Submodule.isClosed_topologicalClosure _

variable (hstar : ∀ x ∈ s, star x ∈ s) (hl : ∀ a, ∀ x ∈ s, a * x ∈ s)
  (hr : ∀ a, ∀ x ∈ s, x * a ∈ s)

lemma mem_ofClosure {x : A} :
    x ∈ ofClosure s hstar hl hr ↔ x ∈ (Submodule.span ℂ s).topologicalClosure := Iff.rfl

lemma subset_ofClosure : s ⊆ ofClosure s hstar hl hr := fun _ hx =>
  Submodule.le_topologicalClosure _ (Submodule.subset_span hx)

/-- `ofClosure s` is the smallest closed ⋆-ideal containing `s`. -/
lemma ofClosure_le {I : ClosedStarIdeal A} (h : s ⊆ I) : ofClosure s hstar hl hr ≤ I :=
  fun _ hx => map_mem_of_mem_closure_span (p := I) I.isClosed (LinearMap.id : A →ₗ[ℂ] A)
    continuous_id h hx

end OfClosure

/-! #### Graded closed ⋆-ideals -/

section Grading

variable [Grading A]

/-- A closed ⋆-ideal of a graded C⋆-algebra is **grading-invariant** if `ε(I) ⊆ I`. -/
class GradingInvariant (I : ClosedStarIdeal A) : Prop where
  grading_mem : ∀ {x : A}, x ∈ I → grading x ∈ I

variable [I.GradingInvariant]

/-- A grading-invariant closed ⋆-ideal is a graded C⋆-algebra, with the restricted grading. -/
noncomputable instance instGrading : Grading I where
  grading :=
    { toFun := fun x => ⟨grading (x : A), GradingInvariant.grading_mem x.2⟩
      map_smul' := fun c _ => Subtype.ext (map_smul _ c _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_star' := fun _ => Subtype.ext (map_star _ _) }
  grading_grading x := Subtype.ext (Grading.grading_grading (x : A))

@[simp] lemma coe_grading (x : I) : ((grading x : I) : A) = grading (x : A) := rfl

end Grading

end ClosedStarIdeal

end IndexTheory

end
