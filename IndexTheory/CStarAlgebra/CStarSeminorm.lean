/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.UniformRing

@[expose] public section

/-!
# C⋆-seminorms and their completions

A **C⋆-seminorm** on a unital complex ⋆-algebra `E` is a seminorm `p` with `p(xy) ≤ p(x) p(y)`
and `p(x⋆x) = p(x)²`. No topology on `E` is involved.

* `CStarSeminorm.comap F` is the C⋆-seminorm `x ↦ ‖F x‖` of a unital ⋆-homomorphism `F` into a
  C⋆-algebra; `CStarSeminorm.comp` is the pullback along a unital ⋆-homomorphism.
* `CStarSeminorm.sSup S` is the pointwise supremum of a pointwise bounded nonempty set of
  C⋆-seminorms.
* `p.Completion` is the Hausdorff completion of `(E, p)`, a unital C⋆-algebra, with the canonical
  unital ⋆-homomorphism `p.toCompl : E → p.Completion` of dense range and `‖p.toCompl x‖ = p x`.
* `p.lift F hF : p.Completion → D` extends a unital ⋆-homomorphism `F : E → D` into a C⋆-algebra
  with `‖F x‖ ≤ p x`.

Everything lives in the universe of `E`; the target `D` of `lift` is arbitrary.
-/

noncomputable section

namespace IndexTheory

open UniformSpace

/-- A **C⋆-seminorm** on a unital complex ⋆-algebra. -/
structure CStarSeminorm (E : Type*) [Ring E] [Algebra ℂ E] [StarRing E] where
  /-- The underlying function. -/
  toFun : E → ℝ
  add_le' : ∀ x y, toFun (x + y) ≤ toFun x + toFun y
  smul' : ∀ (c : ℂ) x, toFun (c • x) = ‖c‖ * toFun x
  mul_le' : ∀ x y, toFun (x * y) ≤ toFun x * toFun y
  star_mul_self' : ∀ x, toFun (star x * x) = toFun x * toFun x

namespace CStarSeminorm

variable {E : Type*} [Ring E] [Algebra ℂ E] [StarRing E]

instance : CoeFun (CStarSeminorm E) fun _ => E → ℝ := ⟨toFun⟩

@[ext] lemma ext {p q : CStarSeminorm E} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q; congr; exact funext h

variable (p : CStarSeminorm E)

lemma add_le (x y : E) : p (x + y) ≤ p x + p y := p.add_le' x y

lemma map_smul (c : ℂ) (x : E) : p (c • x) = ‖c‖ * p x := p.smul' c x

lemma mul_le (x y : E) : p (x * y) ≤ p x * p y := p.mul_le' x y

lemma map_star_mul_self (x : E) : p (star x * x) = p x * p x := p.star_mul_self' x

@[simp] lemma map_zero : p 0 = 0 := by simpa using p.map_smul 0 0

@[simp] lemma map_neg (x : E) : p (-x) = p x := by simpa using p.map_smul (-1) x

lemma nonneg (x : E) : 0 ≤ p x := by
  have h := p.add_le x (-x)
  rw [add_neg_cancel, map_zero, map_neg] at h
  linarith

private lemma le_map_star (x : E) : p x ≤ p (star x) := by
  rcases (p.nonneg x).eq_or_lt with h | h
  · rw [← h]; exact p.nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    rw [← p.map_star_mul_self]
    exact p.mul_le _ _

@[simp] lemma map_star (x : E) : p (star x) = p x :=
  le_antisymm (by simpa using p.le_map_star (star x)) (p.le_map_star x)

lemma map_sub_le (x y : E) : p (x - y) ≤ p x + p y := by
  rw [sub_eq_add_neg]
  exact (p.add_le _ _).trans_eq (by rw [map_neg])

/-! ### Constructions -/

/-- The zero C⋆-seminorm. -/
instance : Zero (CStarSeminorm E) where
  zero :=
    { toFun := fun _ => 0
      add_le' := fun _ _ => by simp
      smul' := fun _ _ => by simp
      mul_le' := fun _ _ => by simp
      star_mul_self' := fun _ => by simp }

@[simp] lemma zero_apply (x : E) : (0 : CStarSeminorm E) x = 0 := rfl

/-- The C⋆-seminorm `x ↦ ‖F x‖` of a unital ⋆-homomorphism into a C⋆-algebra. -/
def comap {D : Type*} [CStarAlgebra D] (F : E →⋆ₐ[ℂ] D) : CStarSeminorm E where
  toFun x := ‖F x‖
  add_le' x y := by rw [_root_.map_add]; exact norm_add_le _ _
  smul' c x := by rw [_root_.map_smul, norm_smul]
  mul_le' x y := by rw [_root_.map_mul]; exact norm_mul_le _ _
  star_mul_self' x := by rw [_root_.map_mul, StarHomClass.map_star, CStarRing.norm_star_mul_self]

@[simp] lemma comap_apply {D : Type*} [CStarAlgebra D] (F : E →⋆ₐ[ℂ] D) (x : E) :
    comap F x = ‖F x‖ := rfl

/-- The pullback of a C⋆-seminorm along a unital ⋆-homomorphism. -/
def comp {E' : Type*} [Ring E'] [Algebra ℂ E'] [StarRing E'] (G : E' →⋆ₐ[ℂ] E) :
    CStarSeminorm E' where
  toFun x := p (G x)
  add_le' x y := by rw [_root_.map_add]; exact p.add_le _ _
  smul' c x := by rw [_root_.map_smul]; exact p.map_smul _ _
  mul_le' x y := by rw [_root_.map_mul]; exact p.mul_le _ _
  star_mul_self' x := by rw [_root_.map_mul, StarHomClass.map_star]; exact p.map_star_mul_self _

@[simp] lemma comp_apply {E' : Type*} [Ring E'] [Algebra ℂ E'] [StarRing E'] (G : E' →⋆ₐ[ℂ] E)
    (x : E') : p.comp G x = p (G x) := rfl

/-- The pointwise supremum of a nonempty, pointwise bounded set of C⋆-seminorms. -/
def sSup (S : Set (CStarSeminorm E)) (hne : S.Nonempty)
    (hbdd : ∀ x, BddAbove (Set.range fun q : S => (q : CStarSeminorm E) x)) :
    CStarSeminorm E :=
  haveI : Nonempty S := hne.to_subtype
  { toFun := fun x => ⨆ q : S, (q : CStarSeminorm E) x
    add_le' := fun x y => ciSup_le fun q =>
      ((q : CStarSeminorm E).add_le x y).trans
        (add_le_add (le_ciSup (hbdd x) q) (le_ciSup (hbdd y) q))
    smul' := fun c x => by
      simp only [map_smul]
      exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
    mul_le' := fun x y => ciSup_le fun q =>
      ((q : CStarSeminorm E).mul_le x y).trans
        (mul_le_mul (le_ciSup (hbdd x) q) (le_ciSup (hbdd y) q) (nonneg _ _)
          ((nonneg _ _).trans (le_ciSup (hbdd x) q)))
    star_mul_self' := fun x => by
      simp only [map_star_mul_self]
      have hs : 0 ≤ ⨆ q : S, (q : CStarSeminorm E) x :=
        (nonneg _ _).trans (le_ciSup (hbdd x) (Classical.arbitrary S))
      have hb : BddAbove
          (Set.range fun q : S => (q : CStarSeminorm E) x * (q : CStarSeminorm E) x) := by
        obtain ⟨M, hM⟩ := hbdd x
        refine ⟨M * M, ?_⟩
        rintro _ ⟨q, rfl⟩
        have hq := hM ⟨q, rfl⟩
        exact mul_le_mul hq hq (nonneg _ _) ((nonneg _ _).trans hq)
      refine le_antisymm (ciSup_le fun q => ?_) ?_
      · exact mul_le_mul (le_ciSup (hbdd x) q) (le_ciSup (hbdd x) q) (nonneg _ _) hs
      · have h1 : (⨆ q : S, (q : CStarSeminorm E) x) ≤
            Real.sqrt (⨆ q : S, (q : CStarSeminorm E) x * (q : CStarSeminorm E) x) :=
          ciSup_le fun q => by
            rw [← Real.sqrt_mul_self (nonneg (q : CStarSeminorm E) x)]
            exact Real.sqrt_le_sqrt (le_ciSup hb q)
        have h2 := mul_le_mul h1 h1 hs (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt ((mul_self_nonneg _).trans
          (le_ciSup hb (Classical.arbitrary S)))] at h2 }

lemma le_sSup {S : Set (CStarSeminorm E)} (hne : S.Nonempty)
    (hbdd : ∀ x, BddAbove (Set.range fun q : S => (q : CStarSeminorm E) x)) {q : CStarSeminorm E}
    (hq : q ∈ S) (x : E) : q x ≤ sSup S hne hbdd x :=
  le_ciSup (hbdd x) (⟨q, hq⟩ : S)

lemma sSup_le {S : Set (CStarSeminorm E)} (hne : S.Nonempty)
    (hbdd : ∀ x, BddAbove (Set.range fun q : S => (q : CStarSeminorm E) x)) {x : E} {M : ℝ}
    (h : ∀ q ∈ S, q x ≤ M) : sSup S hne hbdd x ≤ M :=
  haveI : Nonempty S := hne.to_subtype
  ciSup_le fun q => h q q.2

/-! ### The completion -/

variable [StarModule ℂ E]

/-- The algebra `E` with the seminorm `p`. -/
def Carrier (_p : CStarSeminorm E) : Type _ := E

instance : Ring p.Carrier := inferInstanceAs (Ring E)

instance : Algebra ℂ p.Carrier := inferInstanceAs (Algebra ℂ E)

instance : StarRing p.Carrier := inferInstanceAs (StarRing E)

instance : StarModule ℂ p.Carrier := inferInstanceAs (StarModule ℂ E)

instance : SeminormedRing p.Carrier :=
  letI g : SeminormedAddCommGroup p.Carrier := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := p, map_zero' := p.map_zero, add_le' := p.add_le, neg' := p.map_neg }
  { g, (inferInstance : Ring p.Carrier) with
    dist_eq := g.dist_eq
    norm_mul_le := p.mul_le }

omit [StarModule ℂ E] in
lemma norm_carrier (x : p.Carrier) : ‖x‖ = p x := rfl

instance : NormedAlgebra ℂ p.Carrier where
  norm_smul_le c x := (p.map_smul c x).le

/-- The **C⋆-completion** of `E` in the C⋆-seminorm `p`: the Hausdorff completion of `(E, p)`. -/
abbrev Completion : Type _ := UniformSpace.Completion p.Carrier

omit [StarModule ℂ E] in
lemma uniformContinuous_star_carrier : UniformContinuous (star : p.Carrier → p.Carrier) :=
  (AddMonoidHomClass.isometry_of_norm (starAddEquiv : p.Carrier ≃+ p.Carrier)
    p.map_star).uniformContinuous

instance : Star p.Completion := ⟨UniformSpace.Completion.map star⟩

omit [StarModule ℂ E] in
lemma coe_star (x : p.Carrier) :
    ((star x : p.Carrier) : p.Completion) = star (x : p.Completion) :=
  (UniformSpace.Completion.map_coe p.uniformContinuous_star_carrier x).symm

omit [StarModule ℂ E] in
lemma continuous_star_completion : Continuous (star : p.Completion → p.Completion) :=
  UniformSpace.Completion.continuous_map

instance : StarRing p.Completion where
  star_involutive x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (p.continuous_star_completion.comp p.continuous_star_completion)
        continuous_id) fun a => ?_
    rw [← coe_star, ← coe_star, star_star]
  star_mul x y := by
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq (p.continuous_star_completion.comp continuous_mul)
        ((p.continuous_star_completion.comp continuous_snd).mul
          (p.continuous_star_completion.comp continuous_fst))) fun a b => ?_
    rw [← UniformSpace.Completion.coe_mul, ← coe_star, star_mul, UniformSpace.Completion.coe_mul,
      coe_star, coe_star]
  star_add x y := by
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq (p.continuous_star_completion.comp continuous_add)
        ((p.continuous_star_completion.comp continuous_fst).add
          (p.continuous_star_completion.comp continuous_snd))) fun a b => ?_
    rw [← UniformSpace.Completion.coe_add, ← coe_star, star_add, UniformSpace.Completion.coe_add,
      coe_star, coe_star]

instance : NormedAlgebra ℂ p.Completion where
  norm_smul_le := norm_smul_le

instance : StarModule ℂ p.Completion where
  star_smul c x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (p.continuous_star_completion.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp p.continuous_star_completion)) fun a => ?_
    rw [← UniformSpace.Completion.coe_smul, ← coe_star, star_smul,
      UniformSpace.Completion.coe_smul, coe_star]

instance : CStarRing p.Completion where
  norm_mul_self_le x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_le (continuous_norm.mul continuous_norm)
        (continuous_norm.comp (p.continuous_star_completion.mul continuous_id))) fun a => ?_
    rw [← coe_star, ← UniformSpace.Completion.coe_mul, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact (p.map_star_mul_self a).ge

instance : CStarAlgebra p.Completion where

/-- The identity map `E → p.Carrier`. -/
def toCarrier (x : E) : p.Carrier := x

/-- The canonical unital ⋆-homomorphism `E → p.Completion`. -/
def toCompl : E →⋆ₐ[ℂ] p.Completion where
  toFun x := (p.toCarrier x : p.Completion)
  map_one' := rfl
  map_mul' x y := UniformSpace.Completion.coe_mul (p.toCarrier x) (p.toCarrier y)
  map_zero' := rfl
  map_add' x y := UniformSpace.Completion.coe_add (p.toCarrier x) (p.toCarrier y)
  commutes' _ := rfl
  map_star' x := p.coe_star (p.toCarrier x)

omit [StarModule ℂ E] in
lemma toCompl_apply (x : E) : p.toCompl x = (p.toCarrier x : p.Completion) := rfl

omit [StarModule ℂ E] in
@[simp] lemma norm_toCompl (x : E) : ‖p.toCompl x‖ = p x :=
  UniformSpace.Completion.norm_coe (p.toCarrier x)

omit [StarModule ℂ E] in
lemma denseRange_toCompl : DenseRange p.toCompl :=
  (UniformSpace.Completion.denseRange_coe : DenseRange ((↑) : p.Carrier → p.Completion))

omit [StarModule ℂ E] in
/-- A closed property that holds on the image of `E` holds on the completion. -/
theorem induction_on {P : p.Completion → Prop} (hP : IsClosed {z | P z})
    (h : ∀ x, P (p.toCompl x)) (z : p.Completion) : P z :=
  UniformSpace.Completion.induction_on z hP fun a => h (show E from a)

section Lift

variable {D : Type*} [CStarAlgebra D] (F : E →⋆ₐ[ℂ] D) (hF : ∀ x, ‖F x‖ ≤ p x)

omit [StarModule ℂ E] in
include hF in
lemma continuous_of_le : Continuous (show p.Carrier →+* D from (F : E →+* D)) :=
  AddMonoidHomClass.continuous_of_bound (show p.Carrier →+* D from (F : E →+* D)) 1 fun x => by
    rw [one_mul]; exact hF x

/-- The extension of a unital ⋆-homomorphism `F : E → D` into a C⋆-algebra with `‖F x‖ ≤ p x`
to the completion. -/
def lift : p.Completion →⋆ₐ[ℂ] D where
  toRingHom := UniformSpace.Completion.extensionHom (show p.Carrier →+* D from (F : E →+* D))
    (p.continuous_of_le F hF)
  commutes' c := by
    change UniformSpace.Completion.extensionHom _ _
      (((algebraMap ℂ p.Carrier c : p.Carrier) : p.Completion)) = _
    rw [UniformSpace.Completion.extensionHom_coe]
    exact F.commutes c
  map_star' x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (UniformSpace.Completion.continuous_extension.comp
        p.continuous_star_completion)
        (continuous_star.comp UniformSpace.Completion.continuous_extension)) fun a => ?_
    change UniformSpace.Completion.extensionHom _ _ (star (a : p.Completion)) =
      star (UniformSpace.Completion.extensionHom _ _ (a : p.Completion))
    rw [← coe_star, UniformSpace.Completion.extensionHom_coe,
      UniformSpace.Completion.extensionHom_coe]
    exact StarHomClass.map_star F a

omit [StarModule ℂ E] in
@[simp] lemma lift_toCompl (x : E) : p.lift F hF (p.toCompl x) = F x :=
  UniformSpace.Completion.extensionHom_coe (show p.Carrier →+* D from (F : E →+* D))
    (p.continuous_of_le F hF) (p.toCarrier x)

end Lift

/-- Two unital ⋆-homomorphisms on the completion that agree on `E` are equal. -/
theorem hom_ext {D : Type*} [CStarAlgebra D] {F G : p.Completion →⋆ₐ[ℂ] D}
    (h : ∀ x, F (p.toCompl x) = G (p.toCompl x)) : F = G := by
  have hF : Continuous F := AddMonoidHomClass.continuous_of_bound F 1 fun z => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le F z
  have hG : Continuous G := AddMonoidHomClass.continuous_of_bound G 1 fun z => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le G z
  ext z
  exact p.induction_on (isClosed_eq hF hG) h z

end CStarSeminorm

end IndexTheory

end
