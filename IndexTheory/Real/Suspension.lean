/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Functoriality
public import IndexTheory.KTheory.ShortExact

@[expose] public section

/-!
# Real structures on direct sums, subalgebras, cones and suspensions

Vault: `definitions/cone_and_suspension_algebras.md`, `definitions/mapping_cone_algebra.md`,
`definitions/graded_short_exact_sequence.md` (Real versions).

* `A × B` with `τ(a, b) = (τa, τb)`; the projections and `f.prod g` of Real maps are Real.
* `GradedSubalgebra.RealInvariant S`: `τ(S) ⊆ S`. Then `S` is a Real graded C⋆-algebra, the
  inclusion is Real, and corestrictions of Real maps are Real. Equalizers of Real maps are
  Real-invariant; so are the cone `CA`, the suspension `SA` and kernels `ker π` of Real `π`.
* `Cone.map ψ`, `Suspension.map ψ` and `Suspension.toCone` are Real for Real `ψ`, and the
  iterated suspensions `SⁿA` are Real (by instance).

Realness of homomorphisms is recorded as `GradedHom.IsRealHom` instances (used by the Real
structures of subalgebras, equalizers and kernels), and as bundled Real homomorphisms
(`RGradedHom.incl`, `RGradedHom.kernelIncl`, …) for `KR.map`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

universe u

/-! ### Direct sums -/

section Prod

variable {A B X : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra X] [Grading A] [Grading B] [Grading X]
  [RealStructure A] [RealStructure B] [RealStructure X]

/-- `τ(a, b) = (τa, τb)` on `A × B`, as a `ℂ`-linear map into the conjugate. -/
def prodConjHom : A × B →⋆ᵍ Conj (A × B) where
  toFun x := toConj (realConj x.1, realConj x.2)
  map_smul' c x := ofConj_injective (Prod.ext (realConj_smul c x.1) (realConj_smul c x.2))
  map_zero' := ofConj_injective (Prod.ext realConj_zero realConj_zero)
  map_add' x y := ofConj_injective (Prod.ext (realConj_add x.1 y.1) (realConj_add x.2 y.2))
  map_mul' x y := ofConj_injective (Prod.ext (realConj_mul x.1 y.1) (realConj_mul x.2 y.2))
  map_star' x := ofConj_injective (Prod.ext (realConj_star x.1) (realConj_star x.2))
  map_grading' x := ofConj_injective (Prod.ext (realConj_grading x.1) (realConj_grading x.2))

instance instRealStructureProd : RealStructure (A × B) where
  conjHom := prodConjHom
  conjHom_conjHom x := Prod.ext (realConj_realConj x.1) (realConj_realConj x.2)

@[simp] lemma realConj_prod (x : A × B) : realConj x = (realConj x.1, realConj x.2) := rfl

instance isRealHom_fst : (GradedHom.fst A B).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_snd : (GradedHom.snd A B).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_prod (f : X →⋆ᵍ A) (g : X →⋆ᵍ B) [hf : f.IsRealHom] [hg : g.IsRealHom] :
    (f.prod g).IsRealHom :=
  ⟨fun x => Prod.ext (hf.out x) (hg.out x)⟩

instance isRealHom_zero : (0 : X →⋆ᵍ A).IsRealHom := ⟨fun _ => realConj_zero.symm⟩

end Prod

/-! ### Real-invariant closed graded subalgebras -/

section Subalgebra

variable {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X] [RealStructure X]
  [NonUnitalCStarAlgebra Y] [Grading Y] [RealStructure Y]

/-- A closed graded ⋆-subalgebra is **Real-invariant** if `τ(S) ⊆ S`. -/
class _root_.IndexTheory.GradedSubalgebra.RealInvariant (S : GradedSubalgebra X) : Prop where
  realConj_mem : ∀ {x : X}, x ∈ S → realConj x ∈ S

variable (S : GradedSubalgebra X) [S.RealInvariant]

/-- The restricted Real structure `S → S̄`. -/
def subalgebraConjHom : S.Carrier →⋆ᵍ Conj S.Carrier where
  toFun x := toConj ⟨realConj (S.incl x), GradedSubalgebra.RealInvariant.realConj_mem x.2⟩
  map_smul' c x := Subtype.ext (realConj_smul c (S.incl x))
  map_zero' := Subtype.ext realConj_zero
  map_add' x y := Subtype.ext (realConj_add (S.incl x) (S.incl y))
  map_mul' x y := Subtype.ext (realConj_mul (S.incl x) (S.incl y))
  map_star' x := Subtype.ext (realConj_star (S.incl x))
  map_grading' x := Subtype.ext (realConj_grading (S.incl x))

instance instRealStructureSubalgebra : RealStructure S.Carrier where
  conjHom := subalgebraConjHom S
  conjHom_conjHom x := Subtype.ext (realConj_realConj (S.incl x))

@[simp] lemma incl_realConj (x : S.Carrier) : S.incl (realConj x) = realConj (S.incl x) := rfl

instance isRealHom_incl : S.incl.IsRealHom := ⟨fun _ => rfl⟩

/-- The inclusion `S → X` of a Real-invariant subalgebra, as a Real homomorphism. -/
def RGradedHom.incl : S.Carrier →⋆ᵍʳ X := ⟨S.incl, fun _ => rfl⟩

instance isRealHom_subalgebraLift (f : Y →⋆ᵍ X) (hf : ∀ y, f y ∈ S) [h : f.IsRealHom] :
    (S.lift f hf).IsRealHom :=
  ⟨fun y => GradedSubalgebra.incl_injective (h.out y)⟩

/-- The equalizer of two Real maps is Real-invariant. -/
instance realInvariant_equalizer (f g : X →⋆ᵍ Y) [hf : f.IsRealHom] [hg : g.IsRealHom] :
    (GradedSubalgebra.equalizer f g).RealInvariant :=
  ⟨fun {x} (h : f x = g x) => show f (realConj x) = g (realConj x) by
    rw [hf.out, hg.out, h]⟩

end Subalgebra

/-! ### Cones and suspensions -/

section ConeSuspension

variable {A B D : Type u} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [Grading B] [RealStructure B]
  [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]

instance realInvariant_coneSubalgebra : (coneSubalgebra A).RealInvariant :=
  realInvariant_equalizer (ev 1) 0

instance realInvariant_suspensionSubalgebra : (suspensionSubalgebra A).RealInvariant :=
  realInvariant_equalizer ((ev 0).prod (ev 1)) 0

@[simp] lemma realConj_cone_apply (f : Cone A) (t : unitInterval) :
    realConj f t = realConj (f t) := rfl

@[simp] lemma realConj_suspension_apply (f : Suspension A) (t : unitInterval) :
    realConj f t = realConj (f t) := rfl

instance isRealHom_coneMap (ψ : A →⋆ᵍ B) [hψ : ψ.IsRealHom] : (Cone.map ψ).IsRealHom :=
  ⟨fun f => Cone.ext fun t => hψ.out (f t)⟩

instance isRealHom_suspensionMap (ψ : A →⋆ᵍ B) [hψ : ψ.IsRealHom] :
    (Suspension.map ψ).IsRealHom :=
  ⟨fun f => Suspension.ext fun t => hψ.out (f t)⟩

instance isRealHom_toCone : (Suspension.toCone A).IsRealHom := ⟨fun _ => rfl⟩

end ConeSuspension

/-! ### Iterated suspensions -/

section Iter

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B]

/-- The Real structure of `SⁿA`. -/
@[instance_reducible]
def realStructureIter : ∀ n : ℕ, RealStructure (Suspension.iter A n)
  | 0 => inferInstanceAs (RealStructure A)
  | n + 1 =>
    letI := realStructureIter n
    inferInstanceAs (RealStructure (Suspension (Suspension.iter A n)))

instance instRealStructureIter (n : ℕ) : RealStructure (Suspension.iter A n) :=
  realStructureIter A n

variable {A}

lemma isReal_iterMap {ψ : A →⋆ᵍ B} (hψ : ψ.IsReal) :
    ∀ n, (Suspension.iterMap ψ n).IsReal
  | 0 => hψ
  | n + 1 => fun (f : Suspension (Suspension.iter A n)) =>
    Suspension.ext fun t => isReal_iterMap hψ n (f t)

instance isRealHom_iterMap (ψ : A →⋆ᵍ B) [hψ : ψ.IsRealHom] (n : ℕ) :
    (Suspension.iterMap ψ n).IsRealHom :=
  ⟨isReal_iterMap hψ.out n⟩

end Iter

/-! ### Kernels -/

section Kernel

variable {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B]

/-- The kernel of a Real `π` is a Real graded C⋆-algebra, and its inclusion is Real (both by
instance, as an equalizer). -/
example (π : A →⋆ᵍ B) [π.IsRealHom] : RealStructure (Kernel π) := inferInstance

example (π : A →⋆ᵍ B) [π.IsRealHom] : (Kernel.incl π).IsRealHom := inferInstance

/-- The inclusion `ker π → A` of a Real `π`, as a Real homomorphism. -/
abbrev RGradedHom.kernelIncl (π : A →⋆ᵍʳ B) : Kernel π.toGradedHom →⋆ᵍʳ A := RGradedHom.incl _

end Kernel

end IndexTheory.Real
