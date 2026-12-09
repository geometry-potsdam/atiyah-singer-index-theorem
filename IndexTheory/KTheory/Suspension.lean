/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.GradedSubalgebra
public import IndexTheory.KTheory.FunctionAlgebras

@[expose] public section

/-!
# Cone and suspension algebras

Vault: `definitions/cone_and_suspension_algebras.md`, `statements/path_algebra_functoriality.md`
(item 1).

* `IntervalAlgebra.map ψ = ψ[0,1] : A[0,1] → B[0,1]`, `f ↦ ψ ∘ f`.
* `Cone A = CA = {f ∈ A[0,1] | f 1 = 0}` and
  `Suspension A = SA = {f ∈ A[0,1] | f 0 = 0 ∧ f 1 = 0}`, as closed graded ⋆-subalgebras of
  `A[0,1]` (`GradedSubalgebra.Carrier`); their order is the canonical order of a C⋆-algebra.
* `Cone.map ψ = Cψ`, `Suspension.map ψ = Sψ`, the inclusion `Suspension.toCone : SA → CA`, and
  functoriality.
* `GCStarAlg`: bundled graded C⋆-algebras, used only to iterate the suspension:
  `Suspension.iter A n = SⁿA` and `Suspension.iterMap ψ n = Sⁿψ`, with `S⁰A = A`,
  `Sⁿ⁺¹A = S(SⁿA)` holding by `rfl`.

Plain version only.
-/

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {A B D : Type u} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B]
  [Grading B] [NonUnitalCStarAlgebra D] [Grading D]

/-! ### `ψ[0,1]` -/

/-- `ψ[0,1] : A[0,1] → B[0,1]`, `f ↦ ψ ∘ f` (vault `cone_and_suspension_algebras`, item 3). -/
def IntervalAlgebra.map (ψ : A →⋆ᵍ B) : C(unitInterval, A) →⋆ᵍ C(unitInterval, B) where
  toFun f := ⟨fun t => ψ (f t), ψ.continuous.comp f.continuous⟩
  map_smul' c f := by ext t; exact map_smul ψ c (f t)
  map_zero' := by ext t; exact map_zero ψ
  map_add' f g := by ext t; exact map_add ψ (f t) (g t)
  map_mul' f g := by ext t; exact map_mul ψ (f t) (g t)
  map_star' f := by ext t; exact map_star ψ (f t)
  map_grading' f := by ext t; exact ψ.map_grading (f t)

@[simp] lemma IntervalAlgebra.map_apply (ψ : A →⋆ᵍ B) (f : C(unitInterval, A))
    (t : unitInterval) : IntervalAlgebra.map ψ f t = ψ (f t) := rfl

/-! ### Functions in closed graded subalgebras of `A[0,1]` -/

/-- Elements of a closed graded ⋆-subalgebra of `A[0,1]` are functions `[0,1] → A`. -/
instance (S : GradedSubalgebra C(unitInterval, A)) : FunLike S.Carrier unitInterval A where
  coe f := S.incl f
  coe_injective _ _ h := GradedSubalgebra.incl_injective (DFunLike.coe_injective h)

@[simp] lemma _root_.IndexTheory.GradedSubalgebra.incl_apply'
    (S : GradedSubalgebra C(unitInterval, A)) (f : S.Carrier) (t : unitInterval) :
    S.incl f t = f t := rfl

lemma _root_.IndexTheory.GradedSubalgebra.continuous_coe
    (S : GradedSubalgebra C(unitInterval, A)) (f : S.Carrier) :
    Continuous (f : unitInterval → A) := (S.incl f).continuous

/-! ### The cone and the suspension -/

variable (A) in
/-- The cone as a closed graded ⋆-subalgebra of `A[0,1]`: the kernel of `ev_1`. -/
def coneSubalgebra : GradedSubalgebra C(unitInterval, A) := .equalizer (ev 1) 0

variable (A) in
/-- The suspension as a closed graded ⋆-subalgebra of `A[0,1]`: the common kernel of `ev_0` and
`ev_1`. -/
def suspensionSubalgebra : GradedSubalgebra C(unitInterval, A) :=
  .equalizer ((ev 0).prod (ev 1)) 0

variable (A) in
/-- The **cone** `CA = {f ∈ A[0,1] | f 1 = 0}` (vault `cone_and_suspension_algebras`, item 1). -/
abbrev Cone : Type u := (coneSubalgebra A).Carrier

variable (A) in
/-- The **suspension** `SA = {f ∈ A[0,1] | f 0 = 0 ∧ f 1 = 0}` (vault
`cone_and_suspension_algebras`, item 1). -/
abbrev Suspension : Type u := (suspensionSubalgebra A).Carrier

lemma mem_coneSubalgebra {f : C(unitInterval, A)} : f ∈ coneSubalgebra A ↔ f 1 = 0 := Iff.rfl

lemma mem_suspensionSubalgebra {f : C(unitInterval, A)} :
    f ∈ suspensionSubalgebra A ↔ f 0 = 0 ∧ f 1 = 0 :=
  Prod.ext_iff

namespace Cone

@[simp] lemma apply_one (f : Cone A) : f 1 = 0 := mem_coneSubalgebra.1 f.2

@[ext] lemma ext {f g : Cone A} (h : ∀ t, f t = g t) : f = g := DFunLike.ext _ _ h

/-- `Cψ : CA → CB`, `f ↦ ψ ∘ f` (vault `cone_and_suspension_algebras`, item 3). -/
def map (ψ : A →⋆ᵍ B) : Cone A →⋆ᵍ Cone B :=
  (coneSubalgebra B).lift ((IntervalAlgebra.map ψ).comp (coneSubalgebra A).incl) fun f =>
    mem_coneSubalgebra.2 <| by
      change ψ (f 1) = 0
      rw [apply_one, map_zero]

@[simp] lemma map_apply (ψ : A →⋆ᵍ B) (f : Cone A) (t : unitInterval) : map ψ f t = ψ (f t) := rfl

lemma map_comp (χ : B →⋆ᵍ D) (ψ : A →⋆ᵍ B) : map (χ.comp ψ) = (map χ).comp (map ψ) := rfl

@[simp] lemma map_id : map (GradedHom.id A) = GradedHom.id (Cone A) := rfl

@[simp] lemma map_zero : map (0 : A →⋆ᵍ B) = 0 := rfl

end Cone

namespace Suspension

@[simp] lemma apply_zero (f : Suspension A) : f 0 = 0 := (mem_suspensionSubalgebra.1 f.2).1

@[simp] lemma apply_one (f : Suspension A) : f 1 = 0 := (mem_suspensionSubalgebra.1 f.2).2

@[ext] lemma ext {f g : Suspension A} (h : ∀ t, f t = g t) : f = g := DFunLike.ext _ _ h

/-- `Sψ : SA → SB`, `f ↦ ψ ∘ f` (vault `cone_and_suspension_algebras`, item 3). -/
def map (ψ : A →⋆ᵍ B) : Suspension A →⋆ᵍ Suspension B :=
  (suspensionSubalgebra B).lift ((IntervalAlgebra.map ψ).comp (suspensionSubalgebra A).incl)
    fun f => mem_suspensionSubalgebra.2 <| by
      constructor
      · change ψ (f 0) = 0
        rw [apply_zero, _root_.map_zero]
      · change ψ (f 1) = 0
        rw [apply_one, _root_.map_zero]

@[simp] lemma map_apply (ψ : A →⋆ᵍ B) (f : Suspension A) (t : unitInterval) :
    map ψ f t = ψ (f t) := rfl

/-- Vault `path_algebra_functoriality`, item 1: `S(χ ∘ ψ) = Sχ ∘ Sψ`. -/
lemma map_comp (χ : B →⋆ᵍ D) (ψ : A →⋆ᵍ B) : map (χ.comp ψ) = (map χ).comp (map ψ) := rfl

/-- Vault `path_algebra_functoriality`, item 1: `S id_A = id_{SA}`. -/
@[simp] lemma map_id : map (GradedHom.id A) = GradedHom.id (Suspension A) := rfl

/-- Vault `path_algebra_functoriality`, item 1: `S0 = 0`. -/
@[simp] lemma map_zero : map (0 : A →⋆ᵍ B) = 0 := rfl

variable (A) in
/-- The inclusion `SA ⊆ CA`. -/
def toCone : Suspension A →⋆ᵍ Cone A :=
  (coneSubalgebra A).lift (suspensionSubalgebra A).incl fun f =>
    mem_coneSubalgebra.2 (apply_one f)

@[simp] lemma toCone_apply (f : Suspension A) (t : unitInterval) : toCone A f t = f t := rfl

/-- The element of `SA` given by a continuous path vanishing at both endpoints. -/
def of (f : C(unitInterval, A)) (h₀ : f 0 = 0) (h₁ : f 1 = 0) : Suspension A :=
  (suspensionSubalgebra A).of f (mem_suspensionSubalgebra.2 ⟨h₀, h₁⟩)

@[simp] lemma of_apply (f : C(unitInterval, A)) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (t : unitInterval) : of f h₀ h₁ t = f t := rfl

end Suspension

/-- The element of `CA` given by a continuous path vanishing at `1`. -/
def Cone.of (f : C(unitInterval, A)) (h₁ : f 1 = 0) : Cone A :=
  (coneSubalgebra A).of f (mem_coneSubalgebra.2 h₁)

@[simp] lemma Cone.of_apply (f : C(unitInterval, A)) (h₁ : f 1 = 0) (t : unitInterval) :
    Cone.of f h₁ t = f t := rfl

/-! ### Iterated suspensions -/

/-- A bundled graded C⋆-algebra (with its order). It is used to iterate constructions on graded
C⋆-algebras, such as the suspension. -/
structure GCStarAlg : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra carrier]
  [instPartialOrder : PartialOrder carrier]
  [instStarOrderedRing : StarOrderedRing carrier]
  [instGrading : Grading carrier]

namespace GCStarAlg

attribute [instance] instNonUnitalCStarAlgebra instPartialOrder instStarOrderedRing instGrading

instance : CoeSort GCStarAlg.{u} (Type u) := ⟨carrier⟩

/-- Bundle a graded C⋆-algebra. -/
abbrev of (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Grading A] : GCStarAlg := ⟨A⟩

end GCStarAlg

section Iter

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  {D : Type u} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]

/-- The **iterated suspension** `SⁿA` (vault `cone_and_suspension_algebras`, item 2):
`S⁰A = A` and `Sⁿ⁺¹A = S(SⁿA)`. -/
def Suspension.iter : ℕ → GCStarAlg.{u}
  | 0 => .of A
  | n + 1 => .of (Suspension (Suspension.iter n))

@[simp] lemma Suspension.iter_zero : Suspension.iter A 0 = .of A := rfl

@[simp] lemma Suspension.iter_succ (n : ℕ) :
    Suspension.iter A (n + 1) = .of (Suspension (Suspension.iter A n)) := rfl

variable {A}

/-- `Sⁿψ : SⁿA → SⁿB` (vault `cone_and_suspension_algebras`, item 3): `S⁰ψ = ψ` and
`Sⁿ⁺¹ψ = S(Sⁿψ)`. -/
def Suspension.iterMap (ψ : A →⋆ᵍ B) : ∀ n : ℕ, Suspension.iter A n →⋆ᵍ Suspension.iter B n
  | 0 => ψ
  | n + 1 => Suspension.map (Suspension.iterMap ψ n)

@[simp] lemma Suspension.iterMap_zero (ψ : A →⋆ᵍ B) : Suspension.iterMap ψ 0 = ψ := rfl

@[simp] lemma Suspension.iterMap_succ (ψ : A →⋆ᵍ B) (n : ℕ) :
    Suspension.iterMap ψ (n + 1) = Suspension.map (Suspension.iterMap ψ n) := rfl

/-- `Sⁿ(χ ∘ ψ) = Sⁿχ ∘ Sⁿψ`. -/
lemma Suspension.iterMap_comp (χ : B →⋆ᵍ D) (ψ : A →⋆ᵍ B) (n : ℕ) :
    Suspension.iterMap (χ.comp ψ) n = (Suspension.iterMap χ n).comp (Suspension.iterMap ψ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMap_succ, ih, Suspension.map_comp]; rfl

/-- `Sⁿ id_A = id`. -/
@[simp] lemma Suspension.iterMap_id (n : ℕ) :
    Suspension.iterMap (GradedHom.id A) n = GradedHom.id (Suspension.iter A n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMap_succ, ih, Suspension.map_id]; rfl

end Iter

end IndexTheory.KTheory

end
