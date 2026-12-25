/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.Parity

@[expose] public section

/-!
# Complex conjugate spaces and Real structures

Vault: `definitions/real_decorator_convention.md`, `definitions/graded_c_star_algebra.md`.

**Pilot** for the Real version, encoded through conjugate spaces.

* `Conj X` is `X` with the conjugated scalar action `c • x = c̄ x`; everything else (addition,
  multiplication, star, norm, grading) is unchanged. A conjugate-linear map `X → Y` is the same as
  a `ℂ`-linear map `X → Conj Y`, so the plain (`ℂ`-linear) theory applies to it.
* `Conj.mapGraded f : Conj A →⋆ᵍ Conj B` is the same function as `f : A →⋆ᵍ B`, and
  `Conj.conjConj : Conj (Conj A) →⋆ᵍ A` identifies the double conjugate. (`Conj (Conj A)` is not
  `A` as a `ℂ`-module up to definitional equality, since `conj (conj c) = c` is not `rfl` in `ℂ`.)
* A **Real structure** (`RealStructure A`) on a graded C⋆-algebra is a graded ⋆-homomorphism
  `τ : A →⋆ᵍ Conj A` with `τ ∘ τ = id` on the underlying functions. Its underlying function is
  `realConj : A → A`. A graded ⋆-homomorphism is **Real** (`GradedHom.IsReal`) if it commutes
  with `realConj`.
* `A →⋆ᵍʳ B` (`RGradedHom`) bundles a graded ⋆-homomorphism with its Realness; it is what
  `KR.map` takes. Realness used by instance-level constructions (Real structures on kernels and
  mapping cones, Real interior tensor products) is the class `GradedHom.IsRealHom`:
  `RGradedHom.isRealHom` provides it for bundled maps, and `RGradedHom.of` bundles a map whose
  `IsRealHom` instance is known.

The Real structure of `ℂ` (complex conjugation) is in `Real/MaxGradedTensor.lean`, where the
global grading instance on `ℂ` is available.
-/

noncomputable section

namespace IndexTheory.Real

open ComplexConjugate HilbertModules

universe u v w

/-- The complex conjugate `X̄` of `X`: the same type, with conjugated scalar action. -/
def Conj (X : Type u) : Type u := X

namespace Conj

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The identity map `X → X̄`. -/
def toConj : X ≃ Conj X := Equiv.refl X

/-- The identity map `X̄ → X`. -/
def ofConj : Conj X ≃ X := Equiv.refl X

@[simp] lemma ofConj_toConj (x : X) : ofConj (toConj x) = x := rfl
@[simp] lemma toConj_ofConj (x : Conj X) : toConj (ofConj x) = x := rfl

lemma ofConj_injective : Function.Injective (ofConj : Conj X → X) := ofConj.injective

/-! ### Structure unchanged by conjugation -/

instance [h : NormedAddCommGroup X] : NormedAddCommGroup (Conj X) := h
instance [NormedAddCommGroup X] [h : CompleteSpace X] : CompleteSpace (Conj X) := h
instance [h : NonUnitalNormedRing X] : NonUnitalNormedRing (Conj X) := h
instance [NonUnitalNormedRing X] [h : StarRing X] : StarRing (Conj X) := h
instance [NonUnitalNormedRing X] [StarRing X] [h : CStarRing X] : CStarRing (Conj X) := h
instance [h : PartialOrder X] : PartialOrder (Conj X) := h
instance [NonUnitalNormedRing X] [StarRing X] [PartialOrder X] [h : StarOrderedRing X] :
    StarOrderedRing (Conj X) := h

/-! ### The conjugated scalar action -/

instance [NormedAddCommGroup X] [Module ℂ X] : Module ℂ (Conj X) :=
  Module.compHom X (starRingEnd ℂ)

@[simp] lemma ofConj_smul [NormedAddCommGroup X] [Module ℂ X] (c : ℂ) (x : Conj X) :
    ofConj (c • x) = conj c • ofConj x := rfl

@[simp] lemma toConj_smul [NormedAddCommGroup X] [Module ℂ X] (c : ℂ) (x : X) :
    toConj (c • x) = conj c • toConj x := by
  apply ofConj_injective; simp

@[simp] lemma ofConj_add [NormedAddCommGroup X] (x y : Conj X) :
    ofConj (x + y) = ofConj x + ofConj y := rfl
@[simp] lemma ofConj_zero [NormedAddCommGroup X] : ofConj (0 : Conj X) = 0 := rfl
@[simp] lemma ofConj_neg [NormedAddCommGroup X] (x : Conj X) : ofConj (-x) = -ofConj x := rfl
@[simp] lemma norm_ofConj [NormedAddCommGroup X] (x : Conj X) : ‖ofConj x‖ = ‖x‖ := rfl
@[simp] lemma ofConj_mul [NonUnitalNormedRing X] (x y : Conj X) :
    ofConj (x * y) = ofConj x * ofConj y := rfl
@[simp] lemma ofConj_star [NonUnitalNormedRing X] [StarRing X] (x : Conj X) :
    ofConj (star x) = star (ofConj x) := rfl

lemma continuous_ofConj [NormedAddCommGroup X] : Continuous (ofConj : Conj X → X) :=
  continuous_id
lemma continuous_toConj [NormedAddCommGroup X] : Continuous (toConj : X → Conj X) :=
  continuous_id

instance [NormedAddCommGroup X] [NormedSpace ℂ X] : NormedSpace ℂ (Conj X) where
  norm_smul_le c x := by
    change ‖conj c • ofConj x‖ ≤ ‖c‖ * ‖ofConj x‖
    rw [norm_smul, Complex.norm_conj]

instance [NonUnitalNormedRing X] [Module ℂ X] [h : IsScalarTower ℂ X X] :
    IsScalarTower ℂ (Conj X) (Conj X) :=
  ⟨fun c x y => (smul_mul_assoc (conj c) (ofConj x) (ofConj y) :)⟩

instance [NonUnitalNormedRing X] [Module ℂ X] [h : SMulCommClass ℂ X X] :
    SMulCommClass ℂ (Conj X) (Conj X) :=
  ⟨fun c x y => (mul_smul_comm (conj c) (ofConj x) (ofConj y)).symm⟩

instance [NonUnitalNormedRing X] [StarRing X] [Module ℂ X] [StarModule ℂ X] :
    StarModule ℂ (Conj X) :=
  ⟨fun c x => by
    change star (conj c • ofConj x) = conj (star c) • star (ofConj x)
    rw [star_smul]; simp⟩

/-- The conjugate of a C⋆-algebra is a C⋆-algebra. -/
instance [NonUnitalCStarAlgebra X] : NonUnitalCStarAlgebra (Conj X) where

/-! Instance checks: the ring and the module paths to the same structures agree. -/

example [NonUnitalCStarAlgebra X] :
    (inferInstance : NormedAddCommGroup (Conj X)) =
      NonUnitalNormedRing.toNormedAddCommGroup := rfl
example [NonUnitalCStarAlgebra X] :
    (inferInstance : NormedSpace ℂ (Conj X)) = NonUnitalCStarAlgebra.toNormedSpace := rfl
example [NonUnitalCStarAlgebra X] [PartialOrder X] [StarOrderedRing X] :
    StarOrderedRing (Conj X) := inferInstance
example [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    CompleteSpace (Conj X) := inferInstance

/-- A complex subspace of `X`, as a complex subspace of `X̄`. -/
def submodule [NormedAddCommGroup X] [Module ℂ X] (p : Submodule ℂ X) : Submodule ℂ (Conj X) where
  carrier := ofConj ⁻¹' p
  add_mem' := p.add_mem
  zero_mem' := p.zero_mem
  smul_mem' c _ hx := p.smul_mem (conj c) hx

@[simp] lemma mem_submodule [NormedAddCommGroup X] [Module ℂ X] {p : Submodule ℂ X}
    {x : Conj X} : x ∈ Conj.submodule p ↔ ofConj x ∈ p := Iff.rfl

/-- A conjugate-linear map `X → Y`, as a `ℂ`-linear map `X → Ȳ`. -/
def ofSemilinear {X : Type*} [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup Y] [Module ℂ Y]
    (S : X →ₗ⋆[ℂ] Y) : X →ₗ[ℂ] Conj Y where
  toFun x := toConj (S x)
  map_add' x y := congrArg toConj (S.map_add x y)
  map_smul' c x := congrArg toConj (S.map_smulₛₗ c x)

@[simp] lemma ofSemilinear_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup Y]
    [Module ℂ Y] (S : X →ₗ⋆[ℂ] Y) (x : X) : ofSemilinear S x = toConj (S x) := rfl

/-! ### Conjugates of maps -/

section Maps

variable [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y] [NonUnitalCStarAlgebra Z]

/-- The conjugate `f̄ : X̄ → Ȳ` of a ⋆-homomorphism: the same function. -/
def mapStarAlgHom (f : X →⋆ₙₐ[ℂ] Y) : Conj X →⋆ₙₐ[ℂ] Conj Y where
  toFun x := toConj (f (ofConj x))
  map_smul' c x := by
    apply ofConj_injective
    change f (conj c • ofConj x) = conj c • f (ofConj x)
    exact map_smul f _ _
  map_zero' := map_zero f
  map_add' x y := map_add f (ofConj x) (ofConj y)
  map_mul' x y := map_mul f (ofConj x) (ofConj y)
  map_star' x := map_star f (ofConj x)

@[simp] lemma ofConj_mapStarAlgHom (f : X →⋆ₙₐ[ℂ] Y) (x : Conj X) :
    ofConj (mapStarAlgHom f x) = f (ofConj x) := rfl

/-- The grading of `X̄`: the grading of `X`. -/
instance [Grading X] : Grading (Conj X) where
  grading := mapStarAlgHom (grading : X →⋆ₙₐ[ℂ] X)
  grading_grading x := Grading.grading_grading (ofConj x)

@[simp] lemma ofConj_grading [Grading X] (x : Conj X) :
    ofConj (grading x) = grading (ofConj x) := rfl

lemma isEven_ofConj [Grading X] {x : Conj X} : IsEven (ofConj x) ↔ IsEven x := Iff.rfl
lemma isOdd_ofConj [Grading X] {x : Conj X} : IsOdd (ofConj x) ↔ IsOdd x := Iff.rfl

variable [Grading X] [Grading Y] [Grading Z]

/-- The conjugate `f̄ : X̄ → Ȳ` of a graded ⋆-homomorphism: the same function. -/
def mapGraded (f : X →⋆ᵍ Y) : Conj X →⋆ᵍ Conj Y where
  toNonUnitalStarAlgHom := mapStarAlgHom f.toNonUnitalStarAlgHom
  map_grading' x := toConj.injective.eq_iff.mpr (f.map_grading (ofConj x))

@[simp] lemma ofConj_mapGraded (f : X →⋆ᵍ Y) (x : Conj X) :
    ofConj (mapGraded f x) = f (ofConj x) := rfl

lemma mapGraded_comp (g : Y →⋆ᵍ Z) (f : X →⋆ᵍ Y) :
    mapGraded (g.comp f) = (mapGraded g).comp (mapGraded f) := rfl

/-- The double conjugate is the original algebra: `ofConj ∘ ofConj : X̄̄ → X` is `ℂ`-linear. -/
def conjConj : Conj (Conj X) →⋆ᵍ X where
  toFun x := ofConj (ofConj x)
  map_smul' c x := by
    change conj (conj c) • ofConj (ofConj x) = c • ofConj (ofConj x)
    rw [Complex.conj_conj]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

@[simp] lemma conjConj_apply (x : Conj (Conj X)) : conjConj x = ofConj (ofConj x) := rfl

/-- Graded commutation is unchanged by conjugation. -/
lemma _root_.IndexTheory.HilbertModules.GradedHom.GradedCommute.conj {φ : X →⋆ᵍ Z} {ψ : Y →⋆ᵍ Z}
    (h : GradedHom.GradedCommute φ ψ) :
    GradedHom.GradedCommute (mapGraded φ) (mapGraded ψ) where
  even_left a b ha := toConj.injective.eq_iff.mpr (h.even_left (ofConj a) (ofConj b) ha)
  even_right a b hb := toConj.injective.eq_iff.mpr (h.even_right (ofConj a) (ofConj b) hb)
  odd_odd a b ha hb := toConj.injective.eq_iff.mpr (h.odd_odd (ofConj a) (ofConj b) ha hb)

end Maps

end Conj

open Conj

/-! ### Real structures -/

/-- A **Real structure** on a graded C⋆-algebra (vault `graded_c_star_algebra`): a conjugate-linear
graded ⋆-automorphism of order two, encoded as a graded ⋆-homomorphism `A →⋆ᵍ Ā`. -/
class RealStructure (A : Type u) [NonUnitalCStarAlgebra A] [Grading A] where
  /-- The Real structure `τ_A`, as a `ℂ`-linear map into the conjugate. -/
  conjHom : A →⋆ᵍ Conj A
  conjHom_conjHom : ∀ a, ofConj (conjHom (ofConj (conjHom a))) = a

section RealStructure

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [Grading A] [Grading B] [Grading C]

/-- Build a Real structure from `τ : A → Ā` with `τ̄ ∘ τ = id` as graded ⋆-homomorphisms. -/
@[instance_reducible]
def RealStructure.ofHom (τ : A →⋆ᵍ Conj A)
    (h : conjConj.comp ((mapGraded τ).comp τ) = GradedHom.id A) : RealStructure A where
  conjHom := τ
  conjHom_conjHom a := DFunLike.congr_fun h a

variable [RealStructure A] [RealStructure B] [RealStructure C]

/-- The Real structure `τ_A : A → A` as a function (conjugate-linear). -/
def realConj (a : A) : A := ofConj (RealStructure.conjHom a)

@[simp] lemma realConj_realConj (a : A) : realConj (realConj a) = a :=
  RealStructure.conjHom_conjHom a

lemma realConj_involutive : Function.Involutive (realConj : A → A) := realConj_realConj

@[simp] lemma realConj_add (a b : A) : realConj (a + b) = realConj a + realConj b :=
  congrArg ofConj (map_add RealStructure.conjHom a b)
@[simp] lemma realConj_mul (a b : A) : realConj (a * b) = realConj a * realConj b :=
  congrArg ofConj (map_mul RealStructure.conjHom a b)
@[simp] lemma realConj_star (a : A) : realConj (star a) = star (realConj a) :=
  congrArg ofConj (map_star RealStructure.conjHom a)
@[simp] lemma realConj_zero : realConj (0 : A) = 0 :=
  congrArg ofConj (map_zero (RealStructure.conjHom (A := A)))
@[simp] lemma realConj_smul (c : ℂ) (a : A) : realConj (c • a) = conj c • realConj a :=
  congrArg ofConj (map_smul RealStructure.conjHom c a)
@[simp] lemma realConj_grading (a : A) : realConj (grading a) = grading (realConj a) :=
  congrArg ofConj (RealStructure.conjHom.map_grading a)

@[simp] lemma realConj_neg (a : A) : realConj (-a) = -realConj a :=
  congrArg ofConj (map_neg RealStructure.conjHom a)

@[simp] lemma realConj_sub (a b : A) : realConj (a - b) = realConj a - realConj b :=
  congrArg ofConj (map_sub RealStructure.conjHom a b)

lemma realConj_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    realConj (∑ i ∈ s, f i) = ∑ i ∈ s, realConj (f i) :=
  congrArg ofConj (map_sum RealStructure.conjHom f s)

lemma norm_realConj_le (a : A) : ‖realConj a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le (RealStructure.conjHom (A := A)).toNonUnitalStarAlgHom a

@[simp] lemma norm_realConj (a : A) : ‖realConj a‖ = ‖a‖ :=
  le_antisymm (norm_realConj_le a) (by simpa using norm_realConj_le (realConj a))

variable (A) in
/-- `realConj` as a conjugate-linear map. -/
def realConjₛₗ : A →ₗ⋆[ℂ] A where
  toFun := realConj
  map_add' := realConj_add
  map_smul' := realConj_smul

@[simp] lemma realConjₛₗ_apply (a : A) : realConjₛₗ A a = realConj a := rfl

lemma continuous_conjHom : Continuous (RealStructure.conjHom : A → Conj A) :=
  AddMonoidHomClass.continuous_of_bound (RealStructure.conjHom (A := A)) 1 fun a => by
    rw [one_mul]; exact norm_realConj_le a

lemma continuous_realConj : Continuous (realConj : A → A) :=
  AddMonoidHomClass.continuous_of_bound (RealStructure.conjHom (A := A)) 1 fun a => by
    rw [one_mul]; exact norm_realConj_le a

/-- A graded ⋆-homomorphism is **Real** if it commutes with the Real structures. -/
def _root_.IndexTheory.HilbertModules.GradedHom.IsReal (f : A →⋆ᵍ B) : Prop :=
  ∀ a, f (realConj a) = realConj (f a)

/-- Realness as an equation of `ℂ`-linear maps `A → B̄`: `f̄ ∘ τ_A = τ_B ∘ f`. This is the form in
which uniqueness theorems for `ℂ`-linear maps (e.g. `MaxGradedTensor.hom_ext`) prove Realness. -/
lemma _root_.IndexTheory.HilbertModules.GradedHom.isReal_iff_comp (f : A →⋆ᵍ B) :
    f.IsReal ↔ (mapGraded f).comp RealStructure.conjHom = RealStructure.conjHom.comp f :=
  ⟨fun h => GradedHom.ext fun a => toConj.injective.eq_iff.mpr (h a),
    fun h a => congrArg ofConj (DFunLike.congr_fun h a)⟩

lemma _root_.IndexTheory.HilbertModules.GradedHom.isReal_id : (GradedHom.id A).IsReal :=
  fun _ => rfl

lemma _root_.IndexTheory.HilbertModules.GradedHom.IsReal.comp {g : B →⋆ᵍ C} {f : A →⋆ᵍ B}
    (hg : g.IsReal) (hf : f.IsReal) :
    (g.comp f).IsReal := fun a => by simp [hf a, hg (f a)]

/-- The inverse of a bijective Real graded ⋆-homomorphism is Real. -/
lemma isReal_gradedHomInv {φ : A →⋆ᵍ B} (hφ : Function.Bijective φ) (hr : φ.IsReal) :
    (gradedHomInv φ hφ).IsReal := fun d =>
  hφ.1 <| by rw [apply_gradedHomInv, hr, apply_gradedHomInv]

/-- A type-class version of `f.IsReal`, for instance search: Real structures on kernels, mapping
cones and interior tensor products depend on the Realness of a homomorphism, and Realness of
composites, suspensions, `C₀(Y, -)`, … is found by instances (in the style of
`CategoryTheory.IsIso` and `IsLocalHom`). -/
class _root_.IndexTheory.HilbertModules.GradedHom.IsRealHom (f : A →⋆ᵍ B) : Prop where
  out : f.IsReal

/-! ### Real graded ⋆-homomorphisms -/

/-- A **Real graded ⋆-homomorphism** `A →⋆ᵍʳ B`: a graded ⋆-homomorphism together with a proof
that it commutes with the Real structures. -/
structure RGradedHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [Grading A] [Grading B] [RealStructure A] [RealStructure B] extends A →⋆ᵍ B where
  isReal : toGradedHom.IsReal

@[inherit_doc] infixr:25 " →⋆ᵍʳ " => RGradedHom

namespace RGradedHom

instance : FunLike (A →⋆ᵍʳ B) A B where
  coe f := f.toGradedHom
  coe_injective f g h := by
    rcases f with ⟨f, _⟩
    rcases g with ⟨g, _⟩
    congr
    exact DFunLike.coe_injective h

instance : NonUnitalAlgHomClass (A →⋆ᵍʳ B) ℂ A B where
  map_add f := map_add f.toGradedHom
  map_zero f := map_zero f.toGradedHom
  map_mul f := map_mul f.toGradedHom
  map_smulₛₗ f := map_smulₛₗ f.toGradedHom

instance : StarHomClass (A →⋆ᵍʳ B) A B where
  map_star f := map_star f.toGradedHom

/-- The Realness of a bundled Real homomorphism, for the instance-level constructions (Real
structures on kernels and mapping cones, Real interior tensor products) taking `[ψ.IsRealHom]`. -/
instance factIsReal (f : A →⋆ᵍʳ B) : f.toGradedHom.IsRealHom := ⟨f.isReal⟩

/-- The underlying graded ⋆-homomorphism, as a coercion. -/
instance : CoeOut (A →⋆ᵍʳ B) (A →⋆ᵍ B) := ⟨toGradedHom⟩

@[simp] lemma coe_toGradedHom (f : A →⋆ᵍʳ B) : ⇑f.toGradedHom = f := rfl

@[simp] lemma coe_mk (f : A →⋆ᵍ B) (h : f.IsReal) : ⇑(⟨f, h⟩ : A →⋆ᵍʳ B) = f := rfl

lemma toGradedHom_injective : Function.Injective (toGradedHom : (A →⋆ᵍʳ B) → A →⋆ᵍ B) :=
  fun _ _ h => DFunLike.coe_injective (congrArg DFunLike.coe h :)

@[ext]
lemma ext {f g : A →⋆ᵍʳ B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h

lemma map_realConj (f : A →⋆ᵍʳ B) (a : A) : f (realConj a) = realConj (f a) := f.isReal a

@[simp] lemma map_grading (f : A →⋆ᵍʳ B) (a : A) : f (grading a) = grading (f a) :=
  f.toGradedHom.map_grading a

/-- A graded ⋆-homomorphism whose Realness is found by instance search (`GradedHom.IsRealHom`,
e.g. composites of mapping-cone, suspension and cylinder maps), bundled. -/
abbrev of (f : A →⋆ᵍ B) [h : f.IsRealHom] : A →⋆ᵍʳ B := ⟨f, h.out⟩

variable (A) in
/-- The identity Real graded ⋆-homomorphism. -/
def id : A →⋆ᵍʳ A := ⟨GradedHom.id A, GradedHom.isReal_id⟩

/-- Composition of Real graded ⋆-homomorphisms. -/
def comp (g : B →⋆ᵍʳ C) (f : A →⋆ᵍʳ B) : A →⋆ᵍʳ C :=
  ⟨g.toGradedHom.comp f.toGradedHom, g.isReal.comp f.isReal⟩

@[simp] lemma id_apply (a : A) : RGradedHom.id A a = a := rfl

@[simp] lemma comp_apply (g : B →⋆ᵍʳ C) (f : A →⋆ᵍʳ B) (a : A) : g.comp f a = g (f a) := rfl

@[simp] lemma toGradedHom_id : (RGradedHom.id A).toGradedHom = GradedHom.id A := rfl

@[simp] lemma toGradedHom_comp (g : B →⋆ᵍʳ C) (f : A →⋆ᵍʳ B) :
    (g.comp f).toGradedHom = g.toGradedHom.comp f.toGradedHom := rfl

/-- The zero Real graded ⋆-homomorphism. -/
instance : Zero (A →⋆ᵍʳ B) := ⟨⟨0, fun _ => realConj_zero.symm⟩⟩

@[simp] lemma zero_apply (a : A) : (0 : A →⋆ᵍʳ B) a = 0 := rfl

@[simp] lemma toGradedHom_zero : (0 : A →⋆ᵍʳ B).toGradedHom = 0 := rfl

end RGradedHom

end RealStructure

end IndexTheory.Real
