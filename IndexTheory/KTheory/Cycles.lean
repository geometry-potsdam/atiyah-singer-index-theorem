/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.InteriorTensor
public import IndexTheory.HilbertModules.InteriorTensorMaps
public import IndexTheory.KTheory.FunctionAlgebras

@[expose] public section

/-!
# Spectral cycles

Vault: `definitions/spectral_cycle.md`, `definitions/pushforward_of_cycles.md`.

A **spectral cycle** over a graded C⋆-algebra `A` is a pair `(E, φ)` of a graded Hilbert
`A`-module `E` and a graded ⋆-homomorphism `φ : 𝒮 → 𝒦_A(E)`.

To speak of "the set of all cycles" we bundle the carrier: `GHilb A` is the type of graded
Hilbert `A`-modules whose carrier lives in the same universe as `A`, and `Cycle A` the type of
cycles over `A`. (The universe of the carrier must be fixed to form a type of all cycles; using
the universe of `A` makes the pushforward `E ⊗_ψ B` land in the same universe.)
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

open MulOpposite

universe u

/-! ### Bundled graded Hilbert modules -/

/-- A graded Hilbert `A`-module, bundled (carrier in the universe of `A`). -/
structure GHilb (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Grading A] : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [instNormedAddCommGroup : NormedAddCommGroup carrier]
  [instNormedSpace : NormedSpace ℂ carrier]
  [instSMul : SMul Aᵐᵒᵖ carrier]
  [instCStarModule : CStarModule Aᵐᵒᵖ carrier]
  [instCompleteSpace : CompleteSpace carrier]
  [instGraded : GradedHilbertModule A carrier]

namespace GHilb

attribute [instance] instNormedAddCommGroup instNormedSpace instSMul instCStarModule
  instCompleteSpace instGraded

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

instance : CoeSort (GHilb A) (Type u) := ⟨carrier⟩

/-- Bundle a graded Hilbert `A`-module. -/
abbrev of (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E]
    [CStarModule Aᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule A E] : GHilb A := ⟨E⟩

variable (A) in
/-- The zero module. -/
abbrev zero : GHilb A := of PUnit.{u + 1}

/-- The direct sum `E ⊕ E'` of graded Hilbert modules. -/
abbrev sum (E E' : GHilb A) : GHilb A := of (E ⊕[A] E')

/-- The **opposite module** `Eᵒᵖ` (vault `graded_hilbert_module`, item 4): the same Hilbert module
with grading operator `-γ_E`. -/
def op (E : GHilb A) : GHilb A where
  carrier := E
  instGraded := GradedHilbertModule.opposite A E

end GHilb


/-! ### Cycles -/

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- A **spectral cycle** `(E, φ)` over `A`: a graded Hilbert `A`-module `E` and a graded
⋆-homomorphism `φ : 𝒮 → 𝒦_A(E)`. Every such pair is allowed, including `φ = 0`. -/
structure Cycle : Type (u + 1) where
  /-- The carrier module. -/
  E : GHilb A
  /-- The graded ⋆-homomorphism `φ : 𝒮 → 𝒦_A(E)`. -/
  φ : 𝒮 →⋆ᵍ 𝒦[A](E)

namespace Cycle

variable {A}

/-- The operator `φ(f) ∈ 𝓛(E)` of a cycle. -/
abbrev op (x : Cycle A) (f : 𝒮) : 𝓛[A](x.E) := (x.φ f : 𝓛[A](x.E))

/-- The zero cycle `(E, 0)` on `E`. -/
def zeroOn (E : GHilb A) : Cycle A := ⟨E, 0⟩

variable (A) in
/-- *The* zero cycle `(0, 0)` on the zero module. -/
def zero : Cycle A := zeroOn (GHilb.zero A)

/-- The direct sum `(E, φ) ⊕ (E', φ') = (E ⊕ E', φ ⊕ φ')`. -/
def sum (x y : Cycle A) : Cycle A := ⟨x.E.sum y.E, x.φ.directSum y.φ⟩

/-- `f ↦ φ(ε_𝒮 f)`, read as a graded ⋆-homomorphism `𝒮 → 𝒦_A(Eᵒᵖ)`. The operators are the
same as on `E`; it is graded because `T ↦ (-γ) T (-γ)` is the grading `T ↦ γ T γ` of `𝓛(E)`. -/
def oppositeHom {E : GHilb A} (φ : 𝒮 →⋆ᵍ 𝒦[A](E)) : 𝒮 →⋆ᵍ 𝒦[A](E.op) where
  toFun f := φ (grading f)
  map_smul' c f := by rw [map_smul, map_smul]; rfl
  map_zero' := by rw [map_zero, map_zero]; rfl
  map_add' f g := by rw [map_add, map_add]; rfl
  map_mul' f g := by rw [map_mul, map_mul]; rfl
  map_star' f := by rw [map_star, map_star]; rfl
  map_grading' f := by
    apply Subtype.ext; ext x
    change ((φ (grading (grading f)) : 𝓛[A](E)) x) =
      -gradingOp A ((φ (grading f) : 𝓛[A](E)) (-gradingOp A (show (E : Type u) from x)))
    rw [Adjointable.map_neg, map_neg, neg_neg, ← grading_adjointable_apply, ← coe_grading_compacts,
      ← GradedHom.map_grading]

/-- The **negative** `(Eᵒᵖ, φ ∘ ε_𝒮)` of a cycle (vault `k_group_is_abelian_group`, item 3). -/
def neg (x : Cycle A) : Cycle A := ⟨x.E.op, oppositeHom x.φ⟩


/-- An **isomorphism** of cycles `(E, φ) ≅ (E', φ')`: an even unitary `U : E → E'` with
`φ'(f) = U φ(f) U⁻¹` for all `f ∈ 𝒮`, stated in the equivalent form `φ'(f) ∘ U = U ∘ φ(f)`
(`U` is bijective). -/
structure Iso (x y : Cycle A) where
  /-- The even unitary. -/
  U : EvenUnitary A x.E y.E
  conj : ∀ (f : 𝒮) (e : x.E), y.op f (U e) = U (x.op f e)

@[simp] lemma sum_op_apply (x y : Cycle A) (f : 𝒮) (e : (x.sum y).E) :
    (x.sum y).op f e = HilbertModules.DirectSum.mk (A := A) (x.op f e.1) (y.op f e.2) := rfl

@[simp] lemma zeroOn_op (E : GHilb A) (f : 𝒮) : (zeroOn E).op f = 0 := rfl

namespace Iso

variable {x y z w : Cycle A}

/-- The identity isomorphism. -/
def refl (x : Cycle A) : x.Iso x := ⟨EvenUnitary.refl A x.E, fun _ _ => rfl⟩

/-- The inverse isomorphism. -/
def symm (i : x.Iso y) : y.Iso x where
  U := i.U.symm
  conj f e := i.U.injective (by rw [EvenUnitary.apply_symm_apply, ← i.conj,
    EvenUnitary.apply_symm_apply])

/-- The composition of isomorphisms. -/
def trans (i : x.Iso y) (j : y.Iso z) : x.Iso z where
  U := i.U.trans j.U
  conj f e := by simp only [EvenUnitary.trans_apply, j.conj, i.conj]

/-- `x ≅ x'` and `y ≅ y'` give `x ⊕ y ≅ x' ⊕ y'`. -/
def sumCongr (i : x.Iso z) (j : y.Iso w) : (x.sum y).Iso (z.sum w) where
  U := i.U.sumMap j.U
  conj f e := by
    change HilbertModules.DirectSum.mk (A := A) (z.op f (i.U e.1)) (w.op f (j.U e.2)) =
      HilbertModules.DirectSum.mk (A := A) (i.U (x.op f e.1)) (j.U (y.op f e.2))
    rw [i.conj, j.conj]

/-- The flip `x ⊕ y ≅ y ⊕ x`. -/
def sumComm (x y : Cycle A) : (x.sum y).Iso (y.sum x) where
  U := EvenUnitary.sumComm A x.E y.E
  conj _ _ := rfl

/-- The reassociation `(x ⊕ y) ⊕ z ≅ x ⊕ (y ⊕ z)`. -/
def sumAssoc (x y z : Cycle A) : ((x.sum y).sum z).Iso (x.sum (y.sum z)) where
  U := EvenUnitary.sumAssoc A x.E y.E z.E
  conj _ _ := rfl

/-- `x ⊕ (0, 0) ≅ x`. -/
def sumZero (x : Cycle A) : (x.sum (zero A)).Iso x where
  U := EvenUnitary.sumZero A x.E
  conj _ _ := rfl

end Iso

end Cycle

/-! ### Pushforward -/

variable {A} {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- The **pushforward** `ψ_*(E, φ) = (E ⊗_ψ B, φ ⊗ 1)` of a cycle along a graded
⋆-homomorphism `ψ : A → B` (vault `pushforward_of_cycles`; that this is a cycle, i.e. lands in
compact operators, is `pushforward_lands_in_compacts`). -/
def Cycle.pushforward (ψ : A →⋆ᵍ B) (x : Cycle A) : Cycle B where
  E := GHilb.of (x.E ⊗_[leftMulHom.comp ψ] B)
  φ := pushforwardHom ψ x.φ

@[simp] lemma Cycle.pushforward_op (ψ : A →⋆ᵍ B) (x : Cycle A) (f : 𝒮) :
    (x.pushforward ψ).op f = InteriorTensor.tensorOne (leftMulHom.comp ψ) (x.op f) := rfl

/-- Vault `pushforward_respects_equivalence` ("moreover"): `ψ_*(x ⊕ y) ≅ ψ_* x ⊕ ψ_* y`, by the
unitary `(E ⊕ F) ⊗_ψ B ≅ (E ⊗_ψ B) ⊕ (F ⊗_ψ B)` of `InteriorTensor.sumUnitary`. -/
def Cycle.Iso.pushforwardSum (ψ : A →⋆ᵍ B) (x y : Cycle A) :
    ((x.sum y).pushforward ψ).Iso ((x.pushforward ψ).sum (y.pushforward ψ)) where
  U := InteriorTensor.sumUnitary (leftMulHom.comp ψ)
  conj f u := (InteriorTensor.sumUnitary_tensorOne (leftMulHom.comp ψ) (x.op f) (y.op f) u).symm

end IndexTheory.KTheory

end
