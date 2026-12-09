/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.GradedAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

/-!
# Closed graded ⋆-subalgebras and direct sums of graded C⋆-algebras

Vault: `definitions/cone_and_suspension_algebras.md` (item 1) and
`definitions/mapping_cone_algebra.md` (items 1, 2) construct graded C⋆-algebras as norm-closed
⋆-subalgebras that are mapped into themselves by the grading, with the restricted structures.
This file provides that construction once.

* `GradedHom.norm_apply_le`, `GradedHom.continuous`: graded ⋆-homomorphisms are norm-decreasing.
* `Grading (A × B)`, `GradedHom.fst`, `GradedHom.snd`, `GradedHom.prod`: the direct sum `A ⊕ B`
  (Mathlib's product C⋆-algebra, with the maximum norm) and its componentwise grading.
* `GradedSubalgebra X`: a norm-closed, grading-invariant ⋆-subalgebra of `X`.
* `GradedSubalgebra.Carrier`: its underlying type, a graded C⋆-algebra. It is a type synonym of
  the subtype, so that it can carry the canonical (spectral) order of a C⋆-algebra as its
  `PartialOrder`/`StarOrderedRing` instances without clashing with the subtype order.
* `GradedSubalgebra.incl`, `GradedSubalgebra.lift`: the inclusion and the corestriction of graded
  ⋆-homomorphisms.
* `GradedSubalgebra.equalizer f g = {x | f x = g x}` for graded ⋆-homomorphisms `f`, `g`.
-/

noncomputable section

universe u

namespace IndexTheory

open IndexTheory.HilbertModules

/-! ### Graded ⋆-homomorphisms are norm-decreasing -/

namespace HilbertModules.GradedHom

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [Grading A] [Grading B] [Grading C]

/-- Vault `murphy_homomorphisms_are_contractive`: ⋆-homomorphisms are norm-decreasing. -/
lemma norm_apply_le (f : A →⋆ᵍ B) (a : A) : ‖f a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le f.toNonUnitalStarAlgHom a

protected lemma continuous (f : A →⋆ᵍ B) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 fun a => by rw [one_mul]; exact f.norm_apply_le a

/-- Vault `murphy_homomorphisms_are_contractive` (Murphy, Theorem 3.1.5): injective
⋆-homomorphisms are isometric. -/
protected lemma isometry (f : A →⋆ᵍ B) (hf : Function.Injective f) : Isometry f :=
  NonUnitalStarAlgHom.isometry f hf

@[simp] lemma id_apply (a : A) : GradedHom.id A a = a := rfl

@[simp] lemma comp_id (f : A →⋆ᵍ B) : f.comp (GradedHom.id A) = f := rfl

@[simp] lemma id_comp (f : A →⋆ᵍ B) : (GradedHom.id B).comp f = f := rfl

lemma comp_assoc {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] (h : C →⋆ᵍ D) (g : B →⋆ᵍ C)
    (f : A →⋆ᵍ B) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma zero_comp (f : A →⋆ᵍ B) : (0 : B →⋆ᵍ C).comp f = 0 := rfl

@[simp] lemma comp_zero (g : B →⋆ᵍ C) : g.comp (0 : A →⋆ᵍ B) = 0 :=
  GradedHom.ext fun _ => map_zero g

end HilbertModules.GradedHom

/-! ### Direct sums -/

section Prod

variable {A B X : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra X] [Grading A] [Grading B] [Grading X]

/-- The direct sum `A ⊕ B` (vault `mapping_cone_algebra`, item 1) is graded componentwise:
`ε(a, b) = (ε_A a, ε_B b)`. -/
instance Prod.instGrading : Grading (A × B) where
  grading :=
    { toFun := fun x => (grading x.1, grading x.2)
      map_smul' := fun c x => Prod.ext (map_smul grading c x.1) (map_smul grading c x.2)
      map_zero' := Prod.ext (map_zero grading) (map_zero grading)
      map_add' := fun x y => Prod.ext (map_add grading x.1 y.1) (map_add grading x.2 y.2)
      map_mul' := fun x y => Prod.ext (map_mul grading x.1 y.1) (map_mul grading x.2 y.2)
      map_star' := fun x => Prod.ext (map_star grading x.1) (map_star grading x.2) }
  grading_grading x := Prod.ext (Grading.grading_grading x.1) (Grading.grading_grading x.2)

@[simp] lemma Prod.grading_def (x : A × B) : grading x = (grading x.1, grading x.2) := rfl

namespace HilbertModules.GradedHom

variable (A B) in
/-- The coordinate projection `A ⊕ B → A`. -/
def fst : A × B →⋆ᵍ A where
  toFun x := x.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

variable (A B) in
/-- The coordinate projection `A ⊕ B → B`. -/
def snd : A × B →⋆ᵍ B where
  toFun x := x.2
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

/-- The graded ⋆-homomorphism `x ↦ (f x, g x)` into the direct sum. -/
def prod (f : X →⋆ᵍ A) (g : X →⋆ᵍ B) : X →⋆ᵍ A × B where
  toFun x := (f x, g x)
  map_smul' c x := Prod.ext (map_smul f c x) (map_smul g c x)
  map_zero' := Prod.ext (map_zero f) (map_zero g)
  map_add' x y := Prod.ext (map_add f x y) (map_add g x y)
  map_mul' x y := Prod.ext (map_mul f x y) (map_mul g x y)
  map_star' x := Prod.ext (map_star f x) (map_star g x)
  map_grading' x := Prod.ext (f.map_grading x) (g.map_grading x)

@[simp] lemma fst_apply (x : A × B) : fst A B x = x.1 := rfl
@[simp] lemma snd_apply (x : A × B) : snd A B x = x.2 := rfl
@[simp] lemma prod_apply (f : X →⋆ᵍ A) (g : X →⋆ᵍ B) (x : X) : f.prod g x = (f x, g x) := rfl

end HilbertModules.GradedHom

end Prod

/-! ### Closed graded ⋆-subalgebras -/

/-- A norm-closed ⋆-subalgebra of a graded C⋆-algebra that is mapped into itself by the
grading. -/
structure GradedSubalgebra (X : Type u) [NonUnitalCStarAlgebra X] [Grading X]
    extends NonUnitalStarSubalgebra ℂ X where
  isClosed' : IsClosed carrier
  grading_mem' : ∀ {x : X}, x ∈ carrier → grading x ∈ carrier

namespace GradedSubalgebra

variable {X : Type u} [NonUnitalCStarAlgebra X] [Grading X]

instance : SetLike (GradedSubalgebra X) X where
  coe S := S.carrier
  coe_injective := fun S T h => by
    rcases S with ⟨S, _, _⟩
    rcases T with ⟨T, _, _⟩
    congr
    exact SetLike.coe_injective h

variable (S : GradedSubalgebra X)

@[simp] lemma mem_toNonUnitalStarSubalgebra {x : X} :
    x ∈ S.toNonUnitalStarSubalgebra ↔ x ∈ S := Iff.rfl

instance instIsClosed : IsClosed (S.toNonUnitalStarSubalgebra : Set X) := S.isClosed'

/-- The underlying type of a closed graded ⋆-subalgebra; a graded C⋆-algebra with the restricted
operations, norm and grading. -/
def Carrier : Type u := S.toNonUnitalStarSubalgebra

instance : NonUnitalCStarAlgebra S.Carrier :=
  inferInstanceAs (NonUnitalCStarAlgebra S.toNonUnitalStarSubalgebra)

/-- The order of the C⋆-algebra `S.Carrier` is its canonical (spectral) order. -/
instance : PartialOrder S.Carrier := CStarAlgebra.spectralOrder _

instance : StarOrderedRing S.Carrier := CStarAlgebra.spectralOrderedRing _

instance : Grading S.Carrier where
  grading :=
    { toFun := fun x => ⟨grading x.1, S.grading_mem' x.2⟩
      map_smul' := fun c _ => Subtype.ext (map_smul _ c _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_star' := fun _ => Subtype.ext (map_star _ _) }
  grading_grading x := Subtype.ext (Grading.grading_grading x.1)

/-- The inclusion `S → X`, a graded ⋆-homomorphism. -/
def incl : S.Carrier →⋆ᵍ X where
  toFun x := x.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

variable {S}

lemma incl_injective : Function.Injective S.incl := fun _ _ h => Subtype.ext h

@[ext] lemma ext {x y : S.Carrier} (h : S.incl x = S.incl y) : x = y := incl_injective h

@[simp] lemma incl_mem (x : S.Carrier) : S.incl x ∈ S := x.2

@[simp] lemma norm_incl (x : S.Carrier) : ‖S.incl x‖ = ‖x‖ := rfl

lemma isometry_incl : Isometry S.incl := AddMonoidHomClass.isometry_of_norm _ norm_incl

/-- A map into `S` is continuous iff it is continuous as a map into the ambient algebra. -/
lemma continuous_iff {T : Type*} [TopologicalSpace T] {f : T → S.Carrier} :
    Continuous f ↔ Continuous fun t => S.incl (f t) :=
  isometry_incl.isEmbedding.isInducing.continuous_iff

variable (S)

/-- The element of `S` given by an element of `X` lying in `S`. -/
def of (x : X) (hx : x ∈ S) : S.Carrier := ⟨x, hx⟩

@[simp] lemma incl_of (x : X) (hx : x ∈ S) : S.incl (S.of x hx) = x := rfl

lemma exists_of_mem {x : X} (hx : x ∈ S) : ∃ y : S.Carrier, S.incl y = x := ⟨S.of x hx, rfl⟩

variable {Y : Type*} [NonUnitalCStarAlgebra Y] [Grading Y]

/-- Corestriction of a graded ⋆-homomorphism with values in `S`. -/
def lift (f : Y →⋆ᵍ X) (hf : ∀ y, f y ∈ S) : Y →⋆ᵍ S.Carrier where
  toFun y := ⟨f y, hf y⟩
  map_smul' c y := Subtype.ext (map_smul f c y)
  map_zero' := Subtype.ext (map_zero f)
  map_add' y z := Subtype.ext (map_add f y z)
  map_mul' y z := Subtype.ext (map_mul f y z)
  map_star' y := Subtype.ext (map_star f y)
  map_grading' y := Subtype.ext (f.map_grading y)

@[simp] lemma incl_lift (f : Y →⋆ᵍ X) (hf : ∀ y, f y ∈ S) (y : Y) :
    S.incl (S.lift f hf y) = f y := rfl

@[simp] lemma incl_comp_lift (f : Y →⋆ᵍ X) (hf : ∀ y, f y ∈ S) :
    S.incl.comp (S.lift f hf) = f := rfl

/-- The closed graded ⋆-subalgebra `{x | f x = g x}` on which two graded ⋆-homomorphisms agree. -/
def equalizer (f g : X →⋆ᵍ Y) : GradedSubalgebra X where
  carrier := {x | f x = g x}
  add_mem' {x y} (hx : f x = g x) (hy : f y = g y) :=
    show f (x + y) = g (x + y) by rw [map_add, map_add, hx, hy]
  zero_mem' := show f 0 = g 0 by rw [map_zero, map_zero]
  mul_mem' {x y} (hx : f x = g x) (hy : f y = g y) :=
    show f (x * y) = g (x * y) by rw [map_mul, map_mul, hx, hy]
  smul_mem' c x (hx : f x = g x) := show f (c • x) = g (c • x) by rw [map_smul, map_smul, hx]
  star_mem' {x} (hx : f x = g x) := show f (star x) = g (star x) by rw [map_star, map_star, hx]
  isClosed' := isClosed_eq f.continuous g.continuous
  grading_mem' {x} (hx : f x = g x) :=
    show f (grading x) = g (grading x) by rw [f.map_grading, g.map_grading, hx]

@[simp] lemma mem_equalizer {f g : X →⋆ᵍ Y} {x : X} : x ∈ equalizer f g ↔ f x = g x := Iff.rfl

end GradedSubalgebra

end IndexTheory

end
