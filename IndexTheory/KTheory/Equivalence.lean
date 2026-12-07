/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Cycles

@[expose] public section

/-!
# Concordance and equivalence of cycles

Vault: `definitions/concordance_of_cycles.md`, `definitions/cycle_equivalence.md`,
`statements/direct_sum_respects_equivalence.md` (the isomorphisms).

* A **concordance** over `A` is a cycle `x̃` over `A[0,1]`; its **endpoints** are the actual
  pushforwards `(ev_t)_* x̃`, `t = 0, 1`. No endpoint isomorphisms are part of it.
* **Equivalence** `∼` is the smallest equivalence relation containing isomorphism and relating
  the two endpoints of every concordance: `EqvGen` of these two moves. Replacing an endpoint by an
  isomorphic cycle is a separate isomorphism move (`Cycle.Equiv.of_concordance`).
* The direct-sum isomorphisms `x ⊕ y ≅ y ⊕ x`, `(x ⊕ y) ⊕ z ≅ x ⊕ (y ⊕ z)`, `x ⊕ (0, 0) ≅ x`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules Relation

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

variable (A) in
/-- A **concordance** over `A` (vault `concordance_of_cycles`): a cycle `x̃` over
`A[0,1] = C([0,1], A)`. -/
abbrev Concordance : Type (u + 1) := Cycle (IntervalAlgebra A)

/-- The **endpoint** `(ev_t)_* x̃` of a concordance: the actual pushforward cycle, not a cycle
isomorphic to it. -/
abbrev Concordance.endpoint (c : Concordance A) (t : unitInterval) : Cycle A :=
  c.pushforward (ev t)

/-- The generating moves of equivalence of cycles (vault `cycle_equivalence`). -/
inductive Cycle.Move : Cycle A → Cycle A → Prop
  /-- Isomorphic cycles are equivalent. -/
  | iso {x y : Cycle A} : Nonempty (x.Iso y) → Move x y
  /-- The two endpoints of a concordance are equivalent. -/
  | concordance (c : Concordance A) : Move (c.endpoint 0) (c.endpoint 1)

/-- **Equivalence of cycles** `x ∼ y`: the smallest equivalence relation containing the moves. -/
def Cycle.Equiv (x y : Cycle A) : Prop := EqvGen Cycle.Move x y

/-- `∼` is the *smallest* equivalence relation containing the two moves. -/
lemma Cycle.Equiv.le_of_equivalence {r : Cycle A → Cycle A → Prop} (hr : Equivalence r)
    (hmove : ∀ x y, Cycle.Move x y → r x y) {x y : Cycle A} (h : Cycle.Equiv x y) : r x y := by
  induction h with
  | rel x y h => exact hmove x y h
  | refl x => exact hr.refl x
  | symm x y _ ih => exact hr.symm ih
  | trans x y z _ _ ih₁ ih₂ => exact hr.trans ih₁ ih₂

variable (A) in
/-- The setoid of cycles under `∼`. -/
def Cycle.setoid : Setoid (Cycle A) := EqvGen.setoid Cycle.Move

namespace Cycle

lemma Equiv.refl (x : Cycle A) : Cycle.Equiv x x := EqvGen.refl x

lemma Equiv.symm {x y : Cycle A} (h : Cycle.Equiv x y) : Cycle.Equiv y x := EqvGen.symm _ _ h

lemma Equiv.trans {x y z : Cycle A} (h : Cycle.Equiv x y) (h' : Cycle.Equiv y z) :
    Cycle.Equiv x z :=
  EqvGen.trans _ _ _ h h'

/-- Isomorphic cycles are equivalent. -/
lemma Equiv.of_iso {x y : Cycle A} (h : Nonempty (x.Iso y)) : Cycle.Equiv x y :=
  EqvGen.rel _ _ (.iso h)

/-- The two endpoints of a concordance are equivalent. -/
lemma Equiv.endpoints (c : Concordance A) : Cycle.Equiv (c.endpoint 0) (c.endpoint 1) :=
  EqvGen.rel _ _ (.concordance c)

/-- A concordance whose endpoints are isomorphic to `x` and `y` gives `x ∼ y`: the chain
`x ≅ (ev₀)_* x̃ ∼ (ev₁)_* x̃ ≅ y` of an isomorphism move, a concordance move and an
isomorphism move. -/
lemma Equiv.of_concordance {x y : Cycle A} (c : Concordance A)
    (i₀ : Nonempty ((c.endpoint 0).Iso x)) (i₁ : Nonempty ((c.endpoint 1).Iso y)) :
    Cycle.Equiv x y :=
  ((Equiv.of_iso i₀).symm.trans (Equiv.endpoints c)).trans (Equiv.of_iso i₁)

/-- Vault `direct_sum_respects_equivalence` ("moreover"): `x ⊕ y ≅ y ⊕ x`. -/
lemma sum_comm_iso (x y : Cycle A) : Nonempty ((x.sum y).Iso (y.sum x)) :=
  ⟨Iso.sumComm x y⟩

/-- Vault `direct_sum_respects_equivalence` ("moreover"): `(x ⊕ y) ⊕ z ≅ x ⊕ (y ⊕ z)`. -/
lemma sum_assoc_iso (x y z : Cycle A) : Nonempty (((x.sum y).sum z).Iso (x.sum (y.sum z))) :=
  ⟨Iso.sumAssoc x y z⟩

/-- Vault `direct_sum_respects_equivalence` ("moreover"): `x ⊕ (0, 0) ≅ x`. -/
lemma sum_zero_iso (x : Cycle A) : Nonempty ((x.sum (zero A)).Iso x) :=
  ⟨Iso.sumZero x⟩

end Cycle

end IndexTheory.KTheory

end
