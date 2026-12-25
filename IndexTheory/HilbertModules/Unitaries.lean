/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Basic

@[expose] public section

/-!
# Even unitaries: identity, inverse, composition, and the direct-sum isomorphisms

Vault: `proofs/direct_sum_respects_equivalence_proof.md` ("Isomorphisms").

For graded Hilbert `A`-modules:

* `EvenUnitary.refl`, `EvenUnitary.symm`, `EvenUnitary.trans`: identity, inverse, composition;
* `EvenUnitary.sumMap U V : E ⊕ F → E' ⊕ F'`, `(e, f) ↦ (U e, V f)`;
* `EvenUnitary.sumComm : E ⊕ F → F ⊕ E`, the flip `(e, f) ↦ (f, e)`;
* `EvenUnitary.sumAssoc : (E ⊕ F) ⊕ G → E ⊕ (F ⊕ G)`, the reassociation;
* `EvenUnitary.sumZero : E ⊕ 0 → E`, `(e, 0) ↦ e`.

All of these are pure bookkeeping: inner products and gradings on `E ⊕ F` are componentwise.
-/

open scoped RightActions

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

variable {E F G E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [GradedHilbertModule A G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [GradedHilbertModule A E']
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Aᵐᵒᵖ F'] [CStarModule Aᵐᵒᵖ F']
  [GradedHilbertModule A F']

/-! ### Componentwise description of `E ⊕ F` -/

namespace DirectSum

/-- The element `(e, f)` of `E ⊕ F`. -/
abbrev mk (e : E) (f : F) : E ⊕[A] F := (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (e, f)

@[simp] lemma mk_fst (e : E) (f : F) : (mk (A := A) e f).1 = e := rfl
@[simp] lemma mk_snd (e : E) (f : F) : (mk (A := A) e f).2 = f := rfl

@[ext] lemma ext {x y : E ⊕[A] F} (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) : x = y :=
  (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext h₁ h₂)

lemma hinner_def (x y : E ⊕[A] F) : ⟪x, y⟫_[A] = ⟪x.1, y.1⟫_[A] + ⟪x.2, y.2⟫_[A] := by
  change unop (inner Aᵐᵒᵖ x.1 y.1 + inner Aᵐᵒᵖ x.2 y.2) = _
  rw [unop_add]; rfl

@[simp] lemma smul_op_fst (x : E ⊕[A] F) (a : A) : (x <• a).1 = x.1 <• a := rfl
@[simp] lemma smul_op_snd (x : E ⊕[A] F) (a : A) : (x <• a).2 = x.2 <• a := rfl

@[simp] lemma gradingOp_fst (x : E ⊕[A] F) :
    (gradingOp (A := A) x).1 = gradingOp (A := A) x.1 := rfl
@[simp] lemma gradingOp_snd (x : E ⊕[A] F) :
    (gradingOp (A := A) x).2 = gradingOp (A := A) x.2 := rfl

@[simp] lemma add_fst' (x y : E ⊕[A] F) : (x + y).1 = x.1 + y.1 := rfl
@[simp] lemma add_snd' (x y : E ⊕[A] F) : (x + y).2 = x.2 + y.2 := rfl
@[simp] lemma smul_fst' (c : ℂ) (x : E ⊕[A] F) : (c • x).1 = c • x.1 := rfl
@[simp] lemma smul_snd' (c : ℂ) (x : E ⊕[A] F) : (c • x).2 = c • x.2 := rfl
@[simp] lemma zero_fst' : (0 : E ⊕[A] F).1 = 0 := rfl
@[simp] lemma zero_snd' : (0 : E ⊕[A] F).2 = 0 := rfl

end DirectSum

namespace EvenUnitary

@[simp] lemma coe_toLinearMap (U : EvenUnitary A E F) : ⇑U.toLinearMap = U := rfl

lemma map_smul_op (U : EvenUnitary A E F) (e : E) (a : A) : U (e <• a) = U e <• a :=
  U.map_smul_op' e a

lemma map_gradingOp (U : EvenUnitary A E F) (e : E) :
    U (gradingOp (A := A) e) = gradingOp (A := A) (U e) :=
  U.map_gradingOp' e

lemma surjective (U : EvenUnitary A E F) : Function.Surjective U := U.surjective'

lemma bijective (U : EvenUnitary A E F) : Function.Bijective U := ⟨U.injective, U.surjective⟩

@[simp] lemma map_add (U : EvenUnitary A E F) (e e' : E) : U (e + e') = U e + U e' :=
  U.toLinearMap.map_add e e'

@[simp] lemma map_smul (U : EvenUnitary A E F) (c : ℂ) (e : E) : U (c • e) = c • U e :=
  U.toLinearMap.map_smul c e

/-- Even unitaries are complex-linear, so Mathlib's `map_add`, `map_sum`, … apply. -/
instance : LinearMapClass (EvenUnitary A E F) ℂ E F where
  map_add U := U.map_add
  map_smulₛₗ U := U.map_smul

@[ext] lemma ext {U V : EvenUnitary A E F} (h : ∀ e, U e = V e) : U = V := DFunLike.ext _ _ h

@[simp] lemma map_zero (U : EvenUnitary A E F) : U 0 = 0 := U.toLinearMap.map_zero

variable (A E) in
/-- The identity even unitary. -/
def refl : EvenUnitary A E E where
  toLinearMap := LinearMap.id
  map_smul_op' _ _ := rfl
  hinner_map' _ _ := rfl
  surjective' := Function.surjective_id
  map_gradingOp' _ := rfl

@[simp] lemma refl_apply (e : E) : refl A E e = e := rfl

/-- The composition of even unitaries. -/
def trans (U : EvenUnitary A E F) (V : EvenUnitary A F G) : EvenUnitary A E G where
  toLinearMap := V.toLinearMap ∘ₗ U.toLinearMap
  map_smul_op' e a := by
    change V (U (e <• a)) = V (U e) <• a
    rw [map_smul_op, map_smul_op]
  hinner_map' e e' := by
    change ⟪V (U e), V (U e')⟫_[A] = _
    rw [hinner_map, hinner_map]
  surjective' := V.surjective.comp U.surjective
  map_gradingOp' e := by
    change V (U _) = gradingOp (A := A) (V (U e))
    rw [map_gradingOp, map_gradingOp]

@[simp] lemma trans_apply (U : EvenUnitary A E F) (V : EvenUnitary A F G) (e : E) :
    U.trans V e = V (U e) := rfl

/-- The inverse function of an even unitary. -/
def invFun (U : EvenUnitary A E F) : F → E := (Equiv.ofBijective U U.bijective).symm

@[simp] lemma apply_invFun (U : EvenUnitary A E F) (f : F) : U (U.invFun f) = f :=
  Equiv.ofBijective_apply_symm_apply U U.bijective f

@[simp] lemma invFun_apply (U : EvenUnitary A E F) (e : E) : U.invFun (U e) = e :=
  Equiv.ofBijective_symm_apply_apply U U.bijective e

/-- The inverse of an even unitary. -/
def symm (U : EvenUnitary A E F) : EvenUnitary A F E where
  toLinearMap :=
    { toFun := U.invFun
      map_add' f f' := U.injective (by simp)
      map_smul' c f := U.injective (by simp) }
  map_smul_op' f a := U.injective (by simp [map_smul_op])
  hinner_map' f f' := by
    obtain ⟨e, rfl⟩ := U.surjective f
    obtain ⟨e', rfl⟩ := U.surjective f'
    simp
  surjective' e := ⟨U e, by simp⟩
  map_gradingOp' f := U.injective (by simp [map_gradingOp])

@[simp] lemma symm_apply (U : EvenUnitary A E F) (f : F) : U.symm f = U.invFun f := rfl

lemma apply_symm_apply (U : EvenUnitary A E F) (f : F) : U (U.symm f) = f := by simp

lemma symm_apply_apply (U : EvenUnitary A E F) (e : E) : U.symm (U e) = e := by simp

/-! ### Direct-sum unitaries -/

/-- `U ⊕ V : E ⊕ F → E' ⊕ F'`, `(e, f) ↦ (U e, V f)`. -/
def sumMap (U : EvenUnitary A E E') (V : EvenUnitary A F F') :
    EvenUnitary A (E ⊕[A] F) (E' ⊕[A] F') where
  toLinearMap :=
    { toFun := fun x => DirectSum.mk (U x.1) (V x.2)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  map_smul_op' x a := by ext <;> simp [map_smul_op]
  hinner_map' x y := by simp [DirectSum.hinner_def]
  surjective' y := by
    obtain ⟨e, he⟩ := U.surjective y.1
    obtain ⟨f, hf⟩ := V.surjective y.2
    exact ⟨DirectSum.mk e f, by ext <;> simp [he, hf]⟩
  map_gradingOp' x := by ext <;> simp [map_gradingOp]

@[simp] lemma sumMap_apply (U : EvenUnitary A E E') (V : EvenUnitary A F F') (x : E ⊕[A] F) :
    U.sumMap V x = DirectSum.mk (U x.1) (V x.2) := rfl

variable (A E F) in
/-- The flip `E ⊕ F → F ⊕ E`, `(e, f) ↦ (f, e)`. -/
def sumComm : EvenUnitary A (E ⊕[A] F) (F ⊕[A] E) where
  toLinearMap :=
    { toFun := fun x => DirectSum.mk x.2 x.1
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  map_smul_op' x a := by ext <;> simp
  hinner_map' x y := by simp [DirectSum.hinner_def, add_comm]
  surjective' y := ⟨DirectSum.mk y.2 y.1, by ext <;> simp⟩
  map_gradingOp' x := by ext <;> simp

@[simp] lemma sumComm_apply (x : E ⊕[A] F) : sumComm A E F x = DirectSum.mk x.2 x.1 := rfl

variable (A E F G) in
/-- The reassociation `(E ⊕ F) ⊕ G → E ⊕ (F ⊕ G)`, `((e, f), g) ↦ (e, (f, g))`. -/
def sumAssoc : EvenUnitary A ((E ⊕[A] F) ⊕[A] G) (E ⊕[A] (F ⊕[A] G)) where
  toLinearMap :=
    { toFun := fun x => DirectSum.mk x.1.1 (DirectSum.mk x.1.2 x.2)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  map_smul_op' x a := by ext <;> simp
  hinner_map' x y := by simp [DirectSum.hinner_def, add_assoc]
  surjective' y := ⟨DirectSum.mk (DirectSum.mk y.1 y.2.1) y.2.2, by ext <;> simp⟩
  map_gradingOp' x := by ext <;> simp

@[simp] lemma sumAssoc_apply (x : (E ⊕[A] F) ⊕[A] G) :
    sumAssoc A E F G x = DirectSum.mk x.1.1 (DirectSum.mk x.1.2 x.2) := rfl

variable (A E) in
/-- `E ⊕ 0 → E`, `(e, 0) ↦ e`. -/
def sumZero : EvenUnitary A (E ⊕[A] PUnit) E where
  toLinearMap :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_smul_op' _ _ := rfl
  hinner_map' x y := by
    change ⟪x.1, y.1⟫_[A] = _
    rw [DirectSum.hinner_def]
    change _ = _ + unop (0 : Aᵐᵒᵖ)
    simp
  surjective' e := ⟨DirectSum.mk e PUnit.unit, rfl⟩
  map_gradingOp' _ := rfl

@[simp] lemma sumZero_apply (x : E ⊕[A] PUnit) : sumZero A E x = x.1 := rfl

end EvenUnitary

end IndexTheory.HilbertModules

end
