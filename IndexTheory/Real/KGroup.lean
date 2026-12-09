/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Inverse

@[expose] public section

/-!
# The Real K-group `KR(A)`

Vault: `definitions/spectral_k_group.md`, `statements/k_group_is_abelian_group.md` (Real versions).

`KR(A)` (`Real/Cycles.lean`) is an abelian group with `[x] + [y] = [x ⊕ y]`, zero `[0, 0]` and
`-[E, φ] = [Eᵒᵖ, φ ∘ ε_𝒮]`, by the same argument as for `K(A)` (`KTheory/KGroup.lean`), from the
Real cycle-level statements of `Real/Concordances.lean` and `Real/Inverse.lean`. The forgetful map
`KR(A) → K(A)` is a group homomorphism (`KR.forgetHom`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

namespace KR

lemma mk_eq_mk {x y : RCycle A} : mk x = mk y ↔ RCycle.Equiv x y :=
  Quotient.eq (r := RCycle.setoid A)

@[elab_as_elim]
lemma ind {p : KR A → Prop} (h : ∀ x, p (mk x)) (a : KR A) : p a := Quotient.ind h a

/-- `[x] + [y] = [x ⊕ y]`. -/
instance : Add (KR A) :=
  ⟨Quotient.map₂ RCycle.sum fun _ _ hx _ _ hy => RCycle.Equiv.sum hx hy⟩

@[simp] lemma mk_add_mk (x y : RCycle A) : mk x + mk y = mk (x.sum y) := rfl

/-- The zero of `KR(A)` is the class of the zero cycle. -/
instance : Zero (KR A) := ⟨mk (RCycle.zero A)⟩

lemma mk_zero : mk (RCycle.zero A) = 0 := rfl

protected lemma add_assoc (a b c : KR A) : a + b + c = a + (b + c) := by
  induction a using KR.ind with | h x => ?_
  induction b using KR.ind with | h y => ?_
  induction c using KR.ind with | h z => ?_
  exact mk_eq_mk.2 (.of_iso (RCycle.RIso.sumAssoc x y z))

protected lemma add_comm (a b : KR A) : a + b = b + a := by
  induction a using KR.ind with | h x => ?_
  induction b using KR.ind with | h y => ?_
  exact mk_eq_mk.2 (.of_iso (RCycle.RIso.sumComm x y))

protected lemma add_zero (a : KR A) : a + 0 = a := by
  induction a using KR.ind with | h x => ?_
  exact mk_eq_mk.2 (.of_iso (RCycle.RIso.sumZero x))

protected lemma zero_add (a : KR A) : 0 + a = a := by
  rw [KR.add_comm, KR.add_zero]

lemma mk_add_mk_neg (x : RCycle A) : mk x + mk x.neg = 0 :=
  mk_eq_mk.2 x.sum_neg_equiv_zero

/-- Negation respects `∼`, since `[x.neg]` is the inverse of `[x]` in the commutative monoid. -/
lemma mk_neg_eq_mk_neg {x y : RCycle A} (h : RCycle.Equiv x y) : mk x.neg = mk y.neg :=
  calc mk x.neg = mk x.neg + (mk y + mk y.neg) := by rw [mk_add_mk_neg, KR.add_zero]
    _ = (mk x + mk x.neg) + mk y.neg := by
      rw [← mk_eq_mk.2 h, ← KR.add_assoc, KR.add_comm (mk x.neg)]
    _ = mk y.neg := by rw [mk_add_mk_neg, KR.zero_add]

/-- `-[E, φ] = [Eᵒᵖ, φ ∘ ε_𝒮]`. -/
instance : Neg (KR A) := ⟨Quotient.lift (fun x => mk x.neg) fun _ _ h => mk_neg_eq_mk_neg h⟩

@[simp] lemma neg_mk (x : RCycle A) : -mk x = mk x.neg := rfl

/-- Vault `k_group_is_abelian_group` (Real version): `KR(A)` is an abelian group. -/
instance : AddCommGroup (KR A) where
  add_assoc := KR.add_assoc
  zero_add := KR.zero_add
  add_zero := KR.add_zero
  add_comm := KR.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using KR.ind with | h x => ?_
    rw [neg_mk, KR.add_comm]
    exact mk_add_mk_neg x

/-- The forgetful map `KR(A) → K(A)` is a group homomorphism. -/
def forgetHom : KR A →+ K A where
  toFun := forget
  map_zero' := rfl
  map_add' a b := by
    induction a using KR.ind with | h x => ?_
    induction b using KR.ind with | h y => ?_
    rfl

@[simp] lemma forgetHom_mk (x : RCycle A) : forgetHom (mk x) = K.mk x.toCycle := rfl

end KR

end IndexTheory.Real
