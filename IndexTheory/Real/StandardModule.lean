/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Operators
public import IndexTheory.HilbertModules.StandardModule

@[expose] public section

/-!
# The Real standard module

Vault: `definitions/standard_hilbert_module.md` (Real version: complex conjugation on `ℓ̂²`,
i.e. `τ_A` in every coordinate of `ℓ̂²(A)`), `statements/graded_kasparov_stabilization.md`.

* `Adjointable.IsReal t`: an adjointable map between Real modules commuting with `τ`; closed
  under composition and adjoints, with `inl`, `inr` Real.
* `instRealHilbertModuleCompletion`: the completion of a Real inner-product module is Real, with
  `τ` extended by continuity (`UniformSpace.Completion.map`).
* `PreStandardModule A` with `(τ x)_p = τ_A(x_p)`, hence the Real standard module `Ĥ_A` (both by
  instance), and `StandardCoordinates.IsReal`: the coordinates `i_p(a) = a δ_p` of `Ĥ_A` are Real.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj MulOpposite UniformSpace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-! ### Real adjointable maps -/

section Adjointable

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F] [RealHilbertModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [GradedHilbertModule A G] [RealHilbertModule A G]

/-- An adjointable map between Real modules is **Real** if it commutes with `τ`. -/
def _root_.IndexTheory.HilbertModules.Adjointable.IsReal (t : 𝓛[A](E, F)) : Prop :=
  ∀ x, t (realOp (A := A) x) = realOp (A := A) (t x)

variable {s : 𝓛[A](F, G)} {t t' : 𝓛[A](E, F)}

lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.comp (hs : s.IsReal) (ht : t.IsReal) :
    (s.comp t).IsReal := fun x => by
  rw [Adjointable.comp_apply, Adjointable.comp_apply, ht, hs]

/-- The adjoint of a Real map is Real. -/
lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.adj (ht : t.IsReal) :
    t.adj.IsReal := fun y => hinner_ext (A := A) fun x => by
  rw [Adjointable.adj_apply, Adjointable.adj_apply, ← Adjointable.hinner_adjoint,
    hinner_realOp_right, ← ht, Adjointable.hinner_adjoint, hinner_realOp_right]

lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.add (ht : t.IsReal) (ht' : t'.IsReal) :
    (t + t').IsReal := fun x => by
  change t _ + t' _ = realOp (A := A) (t x + t' x)
  rw [ht, ht', map_add]

lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.smul_real (ht : t.IsReal) (c : ℝ) :
    ((c : ℂ) • t).IsReal := fun x => by
  change (c : ℂ) • t _ = realOp (A := A) ((c : ℂ) • t x)
  rw [ht, (realOp (A := A)).map_smulₛₗ, Complex.conj_ofReal]

lemma isReal_inl : (Adjointable.inl A E F).IsReal := fun _ =>
  (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext rfl (map_zero _).symm)

lemma isReal_inr : (Adjointable.inr A E F).IsReal := fun _ =>
  (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext (map_zero _).symm rfl)

end Adjointable

/-! ### Completions -/

section Completion

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
  [GradedHilbertModule A M] [RealHilbertModule A M]

open HilbertCompletion

lemma uniformContinuous_realOp : UniformContinuous (realOp (A := A) : M → M) :=
  AddMonoidHomClass.uniformContinuous_of_bound (realOp (A := A) : M →ₗ⋆[ℂ] M) 1 fun x => by
    rw [one_mul, norm_realOp]

/-- `τ` on the completion: the continuous extension of `τ_M`. -/
def completionRealFun (u : HilbertCompletion A M) : HilbertCompletion A M :=
  Completion.map (realOp (A := A) : M → M) u

lemma continuous_completionRealFun : Continuous (completionRealFun (A := A) (M := M)) :=
  Completion.continuous_map

@[simp] lemma completionRealFun_toCompl (x : M) :
    completionRealFun (toCompl A x) = toCompl A (realOp (A := A) x) :=
  Completion.map_coe uniformContinuous_realOp x

/-- `τ` on the completion, as a conjugate-linear map. -/
def completionRealOp : HilbertCompletion A M →ₗ⋆[ℂ] HilbertCompletion A M where
  toFun := completionRealFun
  map_add' u v := by
    induction u, v using induction_on₂ with
    | hP =>
      exact isClosed_eq (continuous_completionRealFun.comp (continuous_fst.add continuous_snd))
        ((continuous_completionRealFun.comp continuous_fst).add
          (continuous_completionRealFun.comp continuous_snd))
    | h x y => rw [← map_add, completionRealFun_toCompl, completionRealFun_toCompl,
        completionRealFun_toCompl, map_add, map_add]
  map_smul' c u := by
    induction u using induction_on with
    | hP =>
      exact isClosed_eq (continuous_completionRealFun.comp (continuous_const_smul c))
        ((continuous_const_smul _).comp continuous_completionRealFun)
    | h x => rw [← map_smul, completionRealFun_toCompl, completionRealFun_toCompl,
        (realOp (A := A)).map_smulₛₗ, map_smul]

/-- The completion of a Real inner-product module is a Real Hilbert module. -/
instance instRealHilbertModuleCompletion : RealHilbertModule A (HilbertCompletion A M) :=
  RealHilbertModule.ofRealOp completionRealOp
    (fun u => by
      change completionRealFun (completionRealFun u) = u
      induction u using induction_on with
      | hP =>
        exact isClosed_eq (continuous_completionRealFun.comp continuous_completionRealFun)
          continuous_id
      | h x => rw [completionRealFun_toCompl, completionRealFun_toCompl,
          RealHilbertModule.realOp_realOp])
    (fun u a => by
      change completionRealFun (u <• a) = completionRealFun u <• realConj a
      induction u using induction_on with
      | hP =>
        exact isClosed_eq (continuous_completionRealFun.comp (continuous_smul_op' a))
          ((continuous_smul_op' _).comp continuous_completionRealFun)
      | h x => rw [← toCompl_smul_op, completionRealFun_toCompl, completionRealFun_toCompl,
          RealHilbertModule.realOp_smul_op, toCompl_smul_op])
    (fun u v => by
      change ⟪completionRealFun u, completionRealFun v⟫_[A] = realConj ⟪u, v⟫_[A]
      induction u, v using induction_on₂ with
      | hP =>
        exact isClosed_eq
          ((continuous_completionRealFun.comp continuous_fst).hinner
            (continuous_completionRealFun.comp continuous_snd))
          (continuous_realConj.comp (continuous_fst.hinner continuous_snd))
      | h x y => rw [completionRealFun_toCompl, completionRealFun_toCompl, hinner_toCompl,
          hinner_toCompl, RealHilbertModule.hinner_realOp])
    (fun u => by
      change completionRealFun (gradingOp A u) = gradingOp A (completionRealFun u)
      induction u using induction_on with
      | hP =>
        exact isClosed_eq (continuous_completionRealFun.comp continuous_gradingOp)
          (continuous_gradingOp.comp continuous_completionRealFun)
      | h x => rw [gradingOp_toCompl, completionRealFun_toCompl, completionRealFun_toCompl,
          gradingOp_toCompl, RealHilbertModule.realOp_gradingOp])

@[simp] lemma realOp_toCompl (x : M) :
    realOp (A := A) (toCompl A x) = toCompl A (realOp (A := A) x) :=
  completionRealFun_toCompl x

end Completion

/-! ### The standard module -/

namespace PreStandardModule

open HilbertModules.PreStandardModule

/-- `(τ x)_p = τ_A(x_p)`. -/
def realOpFun (x : PreStandardModule A) : PreStandardModule A :=
  Finsupp.mapRange realConj realConj_zero x

@[simp] lemma realOpFun_apply (x : PreStandardModule A) (p : Bool × ℕ) :
    realOpFun x p = realConj (x p) := rfl

/-- Coordinatewise `τ_A`, as a conjugate-linear map. -/
def realOpₛₗ : PreStandardModule A →ₗ⋆[ℂ] PreStandardModule A where
  toFun := realOpFun
  map_add' x y := ext fun p => realConj_add (x p) (y p)
  map_smul' c x := ext fun p => realConj_smul c (x p)

instance instRealHilbertModule : RealHilbertModule A (PreStandardModule A) :=
  RealHilbertModule.ofRealOp realOpₛₗ
    (fun x => ext fun p => realConj_realConj (x p))
    (fun x a => ext fun p => realConj_mul (x p) a)
    (fun x y => by
      change innerA (realOpFun x) (realOpFun y) = realConj (innerA x y)
      rw [innerA_eq_sum (s := support x) (fun p hp => by
          by_contra hn
          exact (notMem_support.2 (by rw [realOpFun_apply, notMem_support.1 hn,
            realConj_zero])) hp), innerA, realConj_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [realOpFun_apply, realOpFun_apply, realConj_mul, realConj_star])
    (fun x => ext fun p => by
      change realConj (degreeSign p.1 • grading (x p)) = degreeSign p.1 • grading (realConj (x p))
      rw [realConj_smul, realConj_grading]
      cases p.1 <;> simp [degreeSign])

@[simp] lemma realOp_apply (x : PreStandardModule A) (p : Bool × ℕ) :
    realOp (A := A) x p = realConj (x p) := rfl

lemma realOp_single (p : Bool × ℕ) (a : A) :
    realOp (A := A) (single p a) = single p (realConj a) := ext fun i => by
  rw [realOp_apply]
  by_cases h : i = p
  · subst h; rw [single_apply_self, single_apply_self]
  · rw [single_apply_of_ne h, single_apply_of_ne h, realConj_zero]

end PreStandardModule

/-- A standard coordinate system is **Real** if its coordinates are Real. -/
def _root_.IndexTheory.HilbertModules.StandardCoordinates.IsReal
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]
    [CompleteSpace H] [GradedHilbertModule A H] [RealHilbertModule A H]
    (c : StandardCoordinates A H) : Prop :=
  ∀ p, (c.coord p).IsReal

/-- The coordinates `i_p(a) = a δ_p` of the standard module are Real. -/
lemma StandardModule.isReal_coordinates : (StandardModule.coordinates A).IsReal := fun p a => by
  change HilbertCompletion.toCompl A (PreStandardModule.single p (realConj a)) =
    realOp (A := A) (HilbertCompletion.toCompl A (PreStandardModule.single p a))
  rw [realOp_toCompl, PreStandardModule.realOp_single]

end IndexTheory.Real
