/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Concordances
public import IndexTheory.KTheory.Inverse

@[expose] public section

/-!
# The spectral K-group

Vault: `definitions/spectral_k_group.md`, `statements/k_group_is_abelian_group.md`.

* `K(A)` is the quotient of the type of cycles by `∼` (`KTheory/Equivalence.lean`), with
  `[x] + [y] = [x ⊕ y]`, well defined by `direct_sum_respects_equivalence`
  (`Cycle.Equiv.sum`, `KTheory/Concordances.lean`).
* `K(A)` is an abelian group (vault `k_group_is_abelian_group`) with zero `[0, 0]` and
  `-[E, φ] = [Eᵒᵖ, φ ∘ ε_𝒮]`. The group laws are derived from the cycle-level statements
  `Cycle.sum_comm_iso`, `Cycle.sum_assoc_iso`, `Cycle.sum_zero_iso` (`KTheory/Equivalence.lean`),
  `Cycle.Equiv.zeroSummand` (`KTheory/Concordances.lean`) and `Cycle.sum_neg_equiv_zero`
  (`KTheory/Inverse.lean`); that negation respects `∼` is then automatic.

Plain version only. `K(A)` lives in `Type (u + 1)` for `A : Type u`, since it is a quotient of the
type of all cycles with carriers in `Type u`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules Relation

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

variable (A) in
/-- The **spectral K-group** `K(A)`: equivalence classes `[E, φ]` of cycles over `A`. -/
def K : Type (u + 1) := Quotient (Cycle.setoid A)

namespace K

/-- The class `[E, φ] ∈ K(A)` of a cycle. -/
def mk (x : Cycle A) : K A := Quotient.mk (Cycle.setoid A) x

lemma mk_eq_mk {x y : Cycle A} : mk x = mk y ↔ Cycle.Equiv x y := Quotient.eq (r := Cycle.setoid A)

lemma mk_surjective : Function.Surjective (mk : Cycle A → K A) := Quotient.mk_surjective

@[elab_as_elim]
lemma ind {p : K A → Prop} (h : ∀ x, p (mk x)) (a : K A) : p a := Quotient.ind h a

/-- `[E, φ] + [E', φ'] = [E ⊕ E', φ ⊕ φ']`. -/
instance : Add (K A) :=
  ⟨Quotient.map₂ Cycle.sum fun _ _ hx _ _ hy => Cycle.Equiv.sum hx hy⟩

@[simp] lemma mk_add_mk (x y : Cycle A) : mk x + mk y = mk (x.sum y) := rfl

/-- The zero of `K(A)` is the class `[0, 0]` of the zero cycle. -/
instance : Zero (K A) := ⟨mk (Cycle.zero A)⟩

lemma mk_zero : mk (Cycle.zero A) = 0 := rfl

/-! #### The monoid laws (vault `k_group_is_abelian_group`, items 1 and 2) -/

protected lemma add_assoc (a b c : K A) : a + b + c = a + (b + c) := by
  induction a using K.ind with | h x => ?_
  induction b using K.ind with | h y => ?_
  induction c using K.ind with | h z => ?_
  exact mk_eq_mk.2 (.of_iso (Cycle.sum_assoc_iso x y z))

protected lemma add_comm (a b : K A) : a + b = b + a := by
  induction a using K.ind with | h x => ?_
  induction b using K.ind with | h y => ?_
  exact mk_eq_mk.2 (.of_iso (Cycle.sum_comm_iso x y))

protected lemma add_zero (a : K A) : a + 0 = a := by
  induction a using K.ind with | h x => ?_
  exact mk_eq_mk.2 (.of_iso (Cycle.sum_zero_iso x))

protected lemma zero_add (a : K A) : 0 + a = a := by
  rw [K.add_comm, K.add_zero]

/-- Vault `k_group_is_abelian_group`, item 2: `[E, 0] = [0, 0]`, since
`(0, 0) ∼ (0, 0) ⊕ (E, 0) ≅ (E, 0) ⊕ (0, 0) ≅ (E, 0)`. -/
@[simp] lemma mk_zeroOn (E : GHilb A) : mk (Cycle.zeroOn E) = 0 := by
  have h : mk (Cycle.zero A) = mk ((Cycle.zero A).sum (Cycle.zeroOn E)) :=
    mk_eq_mk.2 (.zeroSummand _ _)
  rw [← mk_add_mk, K.add_comm, mk_add_mk, mk_eq_mk.2 (.of_iso (Cycle.sum_zero_iso _))] at h
  exact h.symm

/-! #### Inverses (vault `k_group_is_abelian_group`, item 3) -/

lemma mk_add_mk_neg (x : Cycle A) : mk x + mk x.neg = 0 :=
  mk_eq_mk.2 (Cycle.sum_neg_equiv_zero x)

/-- Negation of cycles respects `∼`. This needs no separate argument: `[x.neg]` is an inverse of
`[x]` in the commutative monoid `K(A)`, and inverses are unique. -/
lemma mk_neg_eq_mk_neg {x y : Cycle A} (h : Cycle.Equiv x y) : mk x.neg = mk y.neg :=
  calc mk x.neg = mk x.neg + (mk y + mk y.neg) := by rw [mk_add_mk_neg, K.add_zero]
    _ = (mk x + mk x.neg) + mk y.neg := by
      rw [← mk_eq_mk.2 h, ← K.add_assoc, K.add_comm (mk x.neg)]
    _ = mk y.neg := by rw [mk_add_mk_neg, K.zero_add]

/-- `-[E, φ] = [Eᵒᵖ, φ ∘ ε_𝒮]`. -/
instance : Neg (K A) := ⟨Quotient.lift (fun x => mk x.neg) fun _ _ h => mk_neg_eq_mk_neg h⟩

@[simp] lemma neg_mk (x : Cycle A) : -mk x = mk x.neg := rfl

/-- Vault `k_group_is_abelian_group`: `K(A)` is an abelian group with zero `[0, 0]` and
`-[E, φ] = [Eᵒᵖ, φ ∘ ε_𝒮]`. -/
instance : AddCommGroup (K A) where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K.add_zero
  add_comm := K.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using K.ind with | h x => ?_
    rw [neg_mk, K.add_comm]
    exact mk_add_mk_neg x

end K

end IndexTheory.KTheory

end
