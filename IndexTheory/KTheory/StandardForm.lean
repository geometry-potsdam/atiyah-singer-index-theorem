/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.KGroup
public import IndexTheory.KTheory.Concordances
public import IndexTheory.KTheory.EssentialEmbedding
public import IndexTheory.KTheory.HomFamilyOps
public import IndexTheory.KTheory.StandardPath
public import IndexTheory.HilbertModules.StandardModule

@[expose] public section

/-!
# The standard form theorem

Vault: `definitions/standard_equivalence.md`, `statements/standard_form_theorem.md`,
`statements/arbitrary_unitary_conjugation.md`.

The ingredients are proved elsewhere in the project (`Cycle.red_essEmb`,
`Cycle.countablyGenerated_red`, `StandardModule.stabilization`, `EssEmb.equiv`,
`EssEmb.exists_homFamily`, `Concordance.exists_standard_path`); this file packages them in the
form used to define maps out of `K(A)`.

**Route.** The vault derives the conjugation lemmas from `scalar_isometry_absorption` and
`standard_module_unitary_path_connectedness`. Here both are replaced by one application of
Kasparov stabilization over `A[0,1]` (`exists_absorbing_isometries`): an even unitary
`C₀((0,1], Ĥ_A) ⊕ C(I, Ĥ_A) ≅ C(I, Ĥ_A)` gives a strongly continuous path of even isometries of
`Ĥ_A` from a unitary to an isometry `s` whose range is orthogonal to that of a second isometry
`s'`. Hence `φ ≈ s_* ∘ φ` for all `φ`, and the rotation homotopy of `EssEmb.exists_homFamily`,
compressed to `Ĥ_A` by `(x, y) ↦ s x + s' y`, shows that standard homomorphisms with a common
essentially embedded cycle are standard equivalent (`StandardEquiv.of_essEmb`). The conjugation
lemmas and item 2 follow.

* A **standard homomorphism** is a graded ⋆-homomorphism `φ : 𝒮 → 𝒦_A(Ĥ_A)` (`StandardHom A`),
  with `Ĥ_A = StandardModule A`; its cycle is `Cycle.standard φ`.
* `StandardEquiv φ φ'` (vault `φ ≈ φ'`): `φ` and `φ'` are joined by a fixed-carrier homotopy.
* Item 1: `Cycle.exists_standard`. Item 2: `standardEquiv_iff`. Item 3: `K.liftStandard`,
  a map `K(A) → Z` from a map on standard homomorphisms that is constant on `≈`-classes, and its
  additive version `K.liftStandardHom`.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

variable (A) in
/-- A **standard homomorphism**: a graded ⋆-homomorphism `𝒮 → 𝒦_A(Ĥ_A)`. -/
abbrev StandardHom : Type u := 𝒮 →⋆ᵍ 𝒦[A](StandardModule A)

/-- The **standard cycle** `(Ĥ_A, φ)` of a standard homomorphism. -/
def Cycle.standard (φ : StandardHom A) : Cycle A := ⟨GHilb.of (StandardModule A), φ⟩

/-- **Standard equivalence** `φ ≈ φ'` (vault `standard_equivalence`): there is a fixed-carrier
homotopy `(φ_s)_{s ∈ [0,1]}` of standard homomorphisms from `φ` to `φ'`. -/
def StandardEquiv (φ φ' : StandardHom A) : Prop :=
  ∃ χ : HomFamily 𝒮 A (StandardModule A), χ.toFun 0 = φ ∧ χ.toFun 1 = φ'

namespace StandardEquiv

lemma refl (φ : StandardHom A) : StandardEquiv φ φ := ⟨HomFamily.const φ, rfl, rfl⟩

lemma symm {φ φ' : StandardHom A} (h : StandardEquiv φ φ') : StandardEquiv φ' φ := by
  obtain ⟨χ, h0, h1⟩ := h
  exact ⟨χ.symm, χ.symm_zero.trans h1, χ.symm_one.trans h0⟩

lemma trans {φ φ' φ'' : StandardHom A} (h : StandardEquiv φ φ') (h' : StandardEquiv φ' φ'') :
    StandardEquiv φ φ'' := by
  obtain ⟨χ, h0, h1⟩ := h
  obtain ⟨χ', h0', h1'⟩ := h'
  exact ⟨χ.trans χ' (h1.trans h0'.symm), (χ.trans_zero χ' _).trans h0,
    (χ.trans_one χ' _).trans h1'⟩

end StandardEquiv

theorem standardEquiv_equivalence : Equivalence (StandardEquiv (A := A)) :=
  ⟨StandardEquiv.refl, StandardEquiv.symm, StandardEquiv.trans⟩

/-- Standard equivalent homomorphisms have equivalent cycles (vault
`homotopy_gives_concordance`). -/
theorem StandardEquiv.cycle_equiv {φ φ' : StandardHom A} (h : StandardEquiv φ φ') :
    Cycle.Equiv (Cycle.standard φ) (Cycle.standard φ') := by
  obtain ⟨χ, rfl, rfl⟩ := h
  exact Cycle.Equiv.of_homFamily (H := GHilb.of (StandardModule A)) χ

/-! ### Transport of homotopies along isometries -/

section Transport

variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G] [CompleteSpace G]
  [GradedHilbertModule A G]

/-- The family `s ↦ j_* ∘ φ_s` on `F`, for an even isometry `j : E → F`. -/
def HomFamily.embed (j : EvenIsometry A E F) (χ : HomFamily C A E) : HomFamily C A F where
  toFun s := j.embCompacts.comp (χ.toFun s)
  continuous_apply f := by
    have h1 : Continuous fun s => χ.toFun s f := continuous_induced_rng.2 (χ.continuous_apply f)
    exact continuous_subtype_val.comp ((EvenIsometry.embCLM j).continuous.comp h1)

@[simp] lemma HomFamily.embed_apply (j : EvenIsometry A E F) (χ : HomFamily C A E)
    (s : unitInterval) : (χ.embed j).toFun s = j.embCompacts.comp (χ.toFun s) := rfl

/-- `V_* ∘ (φ ⊕ 0) = (V ∘ ι₁)_* ∘ φ`. -/
lemma embCompacts_comp_directSum_zero (V : EvenIsometry A (E ⊕[A] F) G) (φ : C →⋆ᵍ 𝒦[A](E)) :
    V.embCompacts.comp (φ.directSum (0 : C →⋆ᵍ 𝒦[A](F))) =
      (V.comp (EvenIsometry.inl A E F)).embCompacts.comp φ := by
  refine GradedHom.ext fun f => ?_
  rw [EvenIsometry.embCompacts_comp]
  change V.embCompacts _ = V.embCompacts ((EvenIsometry.inl A E F).embCompacts (φ f))
  exact congrArg V.embCompacts (Subtype.ext
    (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inl (φ f : 𝓛[A](E)))).symm)

/-- `V_* ∘ (0 ⊕ φ) = (V ∘ ι₂)_* ∘ φ`. -/
lemma embCompacts_comp_zero_directSum (V : EvenIsometry A (E ⊕[A] F) G) (φ : C →⋆ᵍ 𝒦[A](F)) :
    V.embCompacts.comp ((0 : C →⋆ᵍ 𝒦[A](E)).directSum φ) =
      (V.comp (EvenIsometry.inr A E F)).embCompacts.comp φ := by
  refine GradedHom.ext fun f => ?_
  rw [EvenIsometry.embCompacts_comp]
  change V.embCompacts _ = V.embCompacts ((EvenIsometry.inr A E F).embCompacts (φ f))
  exact congrArg V.embCompacts (Subtype.ext
    (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inr (φ f : 𝓛[A](F)))).symm)

/-- The even isometry `(x, y) ↦ s(x) + s'(y)` of `E ⊕ E` into `F`, for even isometries
`s, s' : E → F` with orthogonal ranges. -/
def _root_.IndexTheory.HilbertModules.EvenIsometry.sumOrth (s s' : EvenIsometry A E F)
    (h : ∀ x y, ⟪s x, s' y⟫_[A] = 0) : EvenIsometry A (E ⊕[A] E) F where
  toLinearMap :=
    { toFun := fun v => s v.1 + s' v.2
      map_add' := fun v w => by
        change s (v.1 + w.1) + s' (v.2 + w.2) = _
        rw [s.map_add, s'.map_add]; abel
      map_smul' := fun c v => by
        change s (c • v.1) + s' (c • v.2) = c • (s v.1 + s' v.2)
        rw [s.map_smul, s'.map_smul, smul_add] }
  map_smul_op' v a := by
    change s (v.1 <• a) + s' (v.2 <• a) = (s v.1 + s' v.2) <• a
    rw [s.map_smul_op, s'.map_smul_op, smul_op_add]
  hinner_map' v w := by
    have h' : ∀ x y, ⟪s' y, s x⟫_[A] = 0 := fun x y => by rw [← star_hinner, h, star_zero]
    change ⟪s v.1 + s' v.2, s w.1 + s' w.2⟫_[A] = ⟪v, w⟫_[A]
    rw [HilbertModules.DirectSum.hinner_def v w, hinner_add_left, hinner_add_right,
      hinner_add_right, s.hinner_map, s'.hinner_map, h, h', add_zero, zero_add]
  map_gradingOp' v := by
    change s (gradingOp (A := A) v.1) + s' (gradingOp (A := A) v.2) =
      gradingOp (A := A) (s v.1 + s' v.2)
    rw [s.map_gradingOp, s'.map_gradingOp, map_add]

lemma _root_.IndexTheory.HilbertModules.EvenIsometry.sumOrth_comp_inl (s s' : EvenIsometry A E F)
    (h : ∀ x y, ⟪s x, s' y⟫_[A] = 0) :
    (EvenIsometry.sumOrth s s' h).comp (EvenIsometry.inl A E E) = s :=
  EvenIsometry.ext fun x => by
    change s x + s' 0 = s x
    rw [s'.map_zero, add_zero]

lemma _root_.IndexTheory.HilbertModules.EvenIsometry.sumOrth_comp_inr (s s' : EvenIsometry A E F)
    (h : ∀ x y, ⟪s x, s' y⟫_[A] = 0) :
    (EvenIsometry.sumOrth s s' h).comp (EvenIsometry.inr A E E) = s' :=
  EvenIsometry.ext fun x => by
    change s 0 + s' x = s' x
    rw [s.map_zero, zero_add]

end Transport

/-! ### Absorption of an isometry

The standard module carries even isometries `s`, `s'` with orthogonal ranges such that
`s_* ∘ φ ≈ φ` for every standard homomorphism `φ` (in the vault: `scalar_isometry_absorption`).
Here `s` is obtained from Kasparov stabilization over `A[0,1]`: an even unitary
`C₀((0,1], Ĥ_A) ⊕ C(I, Ĥ_A) ≅ C(I, Ĥ_A)` restricts on the constant sections of the second
summand to a strongly continuous path of even isometries of `Ĥ_A`, unitary at `0` and with range
orthogonal to a copy of `Ĥ_A` at `1`. -/

section Absorption

local notation "I" => unitInterval

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule A H]

variable (A H) in
/-- Multiplication by the coordinate, `ξ ↦ (s ↦ s ξ(s))`, as an adjointable map from `C(I, H)` to
the cone `C₀((0,1], H)`; its adjoint is `η ↦ (s ↦ s η(s))`. -/
def coneMul : 𝓛[C(I, A)](C(I, H), (cone A H).toSubmodule) :=
  ⟨fun ξ => ⟨⟨fun s => ((s : ℝ) : ℂ) • ξ s,
      (Complex.continuous_ofReal.comp continuous_subtype_val).smul ξ.continuous⟩, by
      change ((0 : ℝ) : ℂ) • ξ 0 = 0; simp⟩,
    fun η => ⟨fun s => ((s : ℝ) : ℂ) • (η : C(I, H)) s,
      (Complex.continuous_ofReal.comp continuous_subtype_val).smul (η : C(I, H)).continuous⟩,
    fun ξ η => ContinuousMap.ext fun s => by
      change ⟪((s : ℝ) : ℂ) • ξ s, (η : C(I, H)) s⟫_[A] =
        ⟪ξ s, ((s : ℝ) : ℂ) • (η : C(I, H)) s⟫_[A]
      rw [hinner_smul_left, hinner_smul_right, Complex.star_def, Complex.conj_ofReal]⟩

/-- Every section vanishing at `0` is a uniform limit of sections `s ↦ s ξ(s)`. -/
lemma denseRange_coneMul : DenseRange (coneMul A H) := by
  intro η
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hη0 : (η : C(I, H)) 0 = 0 := cone_apply_zero η
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ > 0, ∀ s : I, (s : ℝ) < δ → ‖(η : C(I, H)) s‖ < ε / 2 := by
    have hc : ContinuousAt (fun s : I => ‖(η : C(I, H)) s‖) 0 :=
      ((η : C(I, H)).continuous.norm).continuousAt
    have h0 : ‖(η : C(I, H)) 0‖ < ε / 2 := by rw [hη0, norm_zero]; positivity
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt continuousAt_const h0)
    refine ⟨δ, hδ, fun s hs => h ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa [abs_of_nonneg s.2.1] using hs
  let ξ : C(I, H) := ⟨fun s => (((max (s : ℝ) δ)⁻¹ : ℝ) : ℂ) • (η : C(I, H)) s,
    (Complex.continuous_ofReal.comp ((continuous_subtype_val.max continuous_const).inv₀
      fun s => (lt_max_of_lt_right hδ).ne')).smul (η : C(I, H)).continuous⟩
  refine ⟨coneMul A H ξ, ⟨ξ, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖((η - coneMul A H ξ : (cone A H).toSubmodule) : C(I, H))‖ ≤ ε / 2
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
  change ‖(η : C(I, H)) s -
    ((s : ℝ) : ℂ) • ((((max (s : ℝ) δ)⁻¹ : ℝ) : ℂ) • (η : C(I, H)) s)‖ ≤ ε / 2
  have key : ∀ (a c : ℝ) (v : H),
      v - (a : ℂ) • ((c : ℂ) • v) = ((1 - a * c : ℝ) : ℂ) • v := fun a c v => by
    rw [smul_smul]; push_cast; rw [sub_smul, one_smul]
  rw [key, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hs : (s : ℝ) < δ
  · rw [max_eq_right hs.le]
    have h0 : 0 ≤ (s : ℝ) * δ⁻¹ := mul_nonneg s.2.1 (inv_nonneg.2 hδ.le)
    have h1 : (s : ℝ) * δ⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact (div_le_one hδ).2 hs.le
    have h2 : |1 - (s : ℝ) * δ⁻¹| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |1 - (s : ℝ) * δ⁻¹| * ‖(η : C(I, H)) s‖ ≤ 1 * (ε / 2) :=
          mul_le_mul h2 (hδη s hs).le (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  · have hs' : δ ≤ (s : ℝ) := not_lt.1 hs
    rw [max_eq_left hs', mul_inv_cancel₀ (hδ.trans_le hs').ne', sub_self, abs_zero, zero_mul]
    positivity

/-- The cone `C₀((0,1], H)` is countably generated in the multiplier module if `C(I, H)` is. -/
lemma countablyGeneratedInMultiplier_cone
    (h : CountablyGeneratedInMultiplier (C(I, A)) C(I, H)) :
    CountablyGeneratedInMultiplier (C(I, A)) (cone A H).toSubmodule := by
  obtain ⟨m, hm⟩ := h
  -- `coneMul ∘ m k`, written out (the two Hilbert module structures of `C(I, A)` over itself,
  -- as an algebra and as an interval module, are not syntactically equal)
  refine ⟨fun k => ⟨fun b => coneMul A H ((m k).toFun b),
    fun η => (m k).adjoint ((coneMul A H).adjoint η),
    fun b η => ((coneMul A H).hinner_adjoint _ _).trans ((m k).hinner_adjoint' b _)⟩, ?_⟩
  have h1 := (denseRange_coneMul (A := A) (H := H)).dense_image (coneMul A H).continuous hm
  have h2 := Submodule.map_coe (coneMul A H).toLinearMap
    (Submodule.span ℂ (Set.range fun q : ℕ × C(I, A) => (m q.1).toFun q.2))
  rw [Submodule.map_span, ← Set.range_comp] at h2
  have h3 : Dense (Submodule.span ℂ (Set.range (⇑(coneMul A H).toLinearMap ∘
      fun q : ℕ × C(I, A) => (m q.1).toFun q.2)) : Set (cone A H).toSubmodule) := by
    rw [h2]; exact h1
  exact h3

/-- The fibre at `t` of an even isometry `J` into `C(I, H')` along a family `ℓ` of elements of
its source: `x ↦ J(ℓ x)(t)`. -/
def fiberIsometry {H' M : Type*}
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] [SMul Aᵐᵒᵖ H'] [CStarModule Aᵐᵒᵖ H']
    [GradedHilbertModule A H']
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul (C(I, A))ᵐᵒᵖ M] [CStarModule (C(I, A))ᵐᵒᵖ M]
    [GradedHilbertModule (C(I, A)) M]
    (J : EvenIsometry (C(I, A)) M C(I, H')) (ℓ : H →ₗ[ℂ] M) (t : I)
    (hsmul : ∀ (x : H) (a : A), ℓ (x <• a) = ℓ x <• ContinuousMap.const I a)
    (hinner : ∀ x y : H, ⟪ℓ x, ℓ y⟫_[C(I, A)] t = ⟪x, y⟫_[A])
    (hgrad : ∀ x : H, ℓ (gradingOp (A := A) x) = gradingOp (A := C(I, A)) (ℓ x)) :
    EvenIsometry A H H' where
  toLinearMap := (evalₗ H' t) ∘ₗ J.toLinearMap ∘ₗ ℓ
  map_smul_op' x a := by
    change J (ℓ (x <• a)) t = J (ℓ x) t <• a
    rw [hsmul, J.map_smul_op]; rfl
  hinner_map' x y := by
    change ⟪J (ℓ x) t, J (ℓ y) t⟫_[A] = ⟪x, y⟫_[A]
    rw [← IntervalModule.hinner_apply, J.hinner_map, hinner]
  map_gradingOp' x := by
    change J (ℓ (gradingOp (A := A) x)) t = gradingOp (A := A) (J (ℓ x) t)
    rw [hgrad, J.map_gradingOp]; rfl

variable (A) in
/-- The constant sections in the second summand of `C₀((0,1], H) ⊕ C(I, H)`. -/
def constSummand : H →ₗ[ℂ] ((cone A H).toSubmodule ⊕[C(I, A)] C(I, H)) :=
  (Adjointable.inr (C(I, A)) (cone A H).toSubmodule C(I, H)).toLinearMap ∘ₗ
    { toFun := ContinuousMap.const I, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

variable (A) in
/-- The sections `s ↦ s x` in the first summand of `C₀((0,1], H) ⊕ C(I, H)`. -/
def coneSummand : H →ₗ[ℂ] ((cone A H).toSubmodule ⊕[C(I, A)] C(I, H)) :=
  (Adjointable.inl (C(I, A)) (cone A H).toSubmodule C(I, H)).toLinearMap ∘ₗ
    { toFun := coneLine (A := A)
      map_add' := fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => smul_comm _ _ _) }

variable (U : EvenUnitary (C(I, A)) ((cone A H).toSubmodule ⊕[C(I, A)] C(I, H)) C(I, H))

/-- The path of even isometries `x ↦ U(0, const x)(t)` of `H`. -/
def pathIso (t : I) : EvenIsometry A H H :=
  fiberIsometry U.toIsometry (constSummand A) t
    (fun x a => HilbertModules.DirectSum.ext (zero_smul_op _).symm rfl)
    (fun x y => by
      change ⟪Adjointable.inr (C(I, A)) (cone A H).toSubmodule C(I, H) (ContinuousMap.const I x),
        Adjointable.inr (C(I, A)) (cone A H).toSubmodule C(I, H)
          (ContinuousMap.const I y)⟫_[C(I, A)] t = ⟪x, y⟫_[A]
      rw [Adjointable.hinner_adjoint]; rfl)
    (fun x => HilbertModules.DirectSum.ext
      (show (0 : (cone A H).toSubmodule) = gradingOp (A := C(I, A)) (0 : (cone A H).toSubmodule)
        from (map_zero _).symm) rfl)

/-- The even isometry `x ↦ U(s ↦ s x, 0)(1)` of `H`. -/
def sideIso : EvenIsometry A H H :=
  fiberIsometry U.toIsometry (coneSummand A) 1
    (fun x a => HilbertModules.DirectSum.ext
      (Subtype.ext (ContinuousMap.ext fun _ => (smul_op_smul_complex _ _ _).symm))
      (zero_smul_op _).symm)
    (fun x y => by
      change ⟪Adjointable.inl (C(I, A)) (cone A H).toSubmodule C(I, H) (coneLine (A := A) x),
        Adjointable.inl (C(I, A)) (cone A H).toSubmodule C(I, H) (coneLine (A := A) y)⟫_[C(I, A)]
          1 = ⟪x, y⟫_[A]
      rw [Adjointable.hinner_adjoint]
      change ⟪(coneLine (A := A) x : C(I, H)) 1, (coneLine (A := A) y : C(I, H)) 1⟫_[A] = _
      rw [coneLine_apply_one, coneLine_apply_one])
    (fun x => HilbertModules.DirectSum.ext
      (Subtype.ext (ContinuousMap.ext fun _ => (map_smul _ _ _).symm))
      (show (0 : C(I, H)) = gradingOp (A := C(I, A)) (0 : C(I, H)) from (map_zero _).symm))

lemma pathIso_apply (t : I) (x : H) : pathIso U t x = U (constSummand A x) t := rfl

lemma sideIso_apply (x : H) : sideIso U x = U (coneSummand A x) 1 := rfl

lemma continuous_pathIso (x : H) : Continuous fun t => pathIso U t x :=
  (U (constSummand A x)).continuous

lemma hinner_pathIso_one_sideIso (x y : H) : ⟪pathIso U 1 x, sideIso U y⟫_[A] = 0 := by
  rw [pathIso_apply, sideIso_apply, ← IntervalModule.hinner_apply, U.hinner_map]
  have h : ⟪constSummand A x, coneSummand A y⟫_[C(I, A)] = 0 := EvenIsometry.hinner_inr_inl _ _
  rw [h]; rfl

lemma surjective_pathIso_zero : Function.Surjective (pathIso U 0) := by
  intro y
  obtain ⟨m, hm⟩ := U.surjective (ContinuousMap.const I y)
  refine ⟨m.2 0, ?_⟩
  have hd0 : ⟪m - constSummand A (m.2 0), m - constSummand A (m.2 0)⟫_[C(I, A)] 0 = 0 := by
    rw [HilbertModules.DirectSum.hinner_def, ContinuousMap.add_apply]
    have e1 : ((m - constSummand A (m.2 0)).1 : C(I, H)) 0 = 0 :=
      cone_apply_zero (m - constSummand A (m.2 0)).1
    have e2 : (m - constSummand A (m.2 0)).2 0 = 0 := by
      change m.2 0 - m.2 0 = 0; exact sub_self _
    change ⟪((m - constSummand A (m.2 0)).1 : C(I, H)) 0,
      ((m - constSummand A (m.2 0)).1 : C(I, H)) 0⟫_[A] +
        ⟪(m - constSummand A (m.2 0)).2 0, (m - constSummand A (m.2 0)).2 0⟫_[A] = 0
    rw [e1, e2, hinner_zero_left, add_zero]
  have hUd : U (m - constSummand A (m.2 0)) 0 = 0 := by
    have h : ⟪U (m - constSummand A (m.2 0)) 0, U (m - constSummand A (m.2 0)) 0⟫_[A] = 0 := by
      rw [← IntervalModule.hinner_apply, U.hinner_map, hd0]
    exact (CStarModule.inner_self (A := Aᵐᵒᵖ)).mp (by rw [← op_hinner, h, op_zero])
  have h3 : U (m - constSummand A (m.2 0)) 0 = U m 0 - U (constSummand A (m.2 0)) 0 :=
    congrArg (fun ξ : C(I, H) => ξ 0) (U.toLinearMap.map_sub m (constSummand A (m.2 0)))
  rw [hUd, hm] at h3
  exact (sub_eq_zero.1 h3.symm).symm

/-- `W = U(0, const ·)(0)`, an even unitary of `H`. -/
def absorbW : EvenUnitary A H H :=
  ⟨(pathIso U 0).toLinearMap, (pathIso U 0).map_smul_op', (pathIso U 0).hinner_map',
    surjective_pathIso_zero U, (pathIso U 0).map_gradingOp'⟩

lemma absorbW_apply (x : H) : absorbW U x = pathIso U 0 x := rfl

/-- The absorbing isometry `s = W⁻¹ ∘ U(0, const ·)(1)`. -/
def absorbS : EvenIsometry A H H := (absorbW U).symm.toIsometry.comp (pathIso U 1)

/-- The complementary isometry `s' = W⁻¹ ∘ U(s ↦ s ·, 0)(1)`. -/
def absorbS' : EvenIsometry A H H := (absorbW U).symm.toIsometry.comp (sideIso U)

lemma hinner_absorbS_absorbS' (x y : H) : ⟪absorbS U x, absorbS' U y⟫_[A] = 0 := by
  rw [absorbS, absorbS', EvenIsometry.comp_apply, EvenIsometry.comp_apply,
    EvenIsometry.hinner_map]
  exact hinner_pathIso_one_sideIso U x y

/-- The homotopy `t ↦ (W⁻¹ U(0, const ·)(t))_* ∘ φ` from `φ` to `s_* ∘ φ`. -/
def absorbFamily (φ : 𝒮 →⋆ᵍ 𝒦[A](H)) : HomFamily 𝒮 A H :=
  ⟨fun t => ((absorbW U).symm.toIsometry.comp (pathIso U t)).embCompacts.comp φ, fun f =>
    continuous_subtype_val.comp (EvenIsometry.continuous_embCompacts
      (fun t => (absorbW U).symm.toIsometry.comp (pathIso U t))
      (fun e => (absorbW U).symm.toIsometry.continuous.comp (continuous_pathIso U e)) (φ f))⟩

lemma absorbFamily_zero (φ : 𝒮 →⋆ᵍ 𝒦[A](H)) : (absorbFamily U φ).toFun 0 = φ := by
  have h0 : (absorbW U).symm.toIsometry.comp (pathIso U 0) = EvenIsometry.refl A H :=
    EvenIsometry.ext fun x => (absorbW U).symm_apply_apply x
  change ((absorbW U).symm.toIsometry.comp (pathIso U 0)).embCompacts.comp φ = φ
  rw [h0]
  exact GradedHom.ext fun f => EvenIsometry.embCompacts_refl (φ f)

lemma absorbFamily_one (φ : 𝒮 →⋆ᵍ 𝒦[A](H)) :
    (absorbFamily U φ).toFun 1 = (absorbS U).embCompacts.comp φ := rfl

/-- An even unitary `C₀((0,1], H) ⊕ C(I, H) ≅ C(I, H)` gives even isometries `s`, `s'` of `H`
with orthogonal ranges and, for every `φ`, a fixed-carrier homotopy from `φ` to `s_* ∘ φ`
(`absorbS`, `absorbS'`, `absorbFamily`). -/
theorem exists_absorbing_of_unitary
    (U : EvenUnitary (C(I, A)) ((cone A H).toSubmodule ⊕[C(I, A)] C(I, H)) C(I, H)) :
    ∃ s s' : EvenIsometry A H H, (∀ x y, ⟪s x, s' y⟫_[A] = 0) ∧
      ∀ φ : 𝒮 →⋆ᵍ 𝒦[A](H), ∃ χ : HomFamily 𝒮 A H,
        χ.toFun 0 = φ ∧ χ.toFun 1 = s.embCompacts.comp φ :=
  ⟨absorbS U, absorbS' U, hinner_absorbS_absorbS' U, fun φ =>
    ⟨absorbFamily U φ, absorbFamily_zero U φ, absorbFamily_one U φ⟩⟩

end Absorption

/-- The standard module carries even isometries `s`, `s'` with orthogonal ranges such that
`φ ≈ s_* ∘ φ` for every standard homomorphism `φ`. -/
theorem exists_absorbing_isometries :
    ∃ s s' : EvenIsometry A (StandardModule A) (StandardModule A),
      (∀ x y, ⟪s x, s' y⟫_[A] = 0) ∧
      ∀ φ : StandardHom A, StandardEquiv φ (s.embCompacts.comp φ) := by
  obtain ⟨U⟩ := kasparov_stabilization (E := (cone A (StandardModule A)).toSubmodule)
    (StandardModule.coordinates A).interval
    (countablyGeneratedInMultiplier_cone
      (StandardModule.coordinates A).interval.countablyGeneratedInMultiplier)
  exact exists_absorbing_of_unitary U

/-! ### Standard homomorphisms with a common core -/

/-- If a cycle is essentially embedded in two standard cycles, conjugating `ψ ⊕ 0` and `0 ⊕ ψ'`
by an even isometry `Ĥ_A ⊕ Ĥ_A → Ĥ_A` gives standard equivalent homomorphisms (rotation). -/
lemma StandardEquiv.of_essEmb_aux (V : EvenIsometry A (StandardModule A ⊕[A] StandardModule A)
    (StandardModule A)) {r : Cycle A} {ψ ψ' : StandardHom A}
    (h : r.EssEmb (Cycle.standard ψ)) (h' : r.EssEmb (Cycle.standard ψ')) :
    StandardEquiv (V.embCompacts.comp (ψ.directSum (0 : StandardHom A)))
      (V.embCompacts.comp ((0 : StandardHom A).directSum ψ')) := by
  obtain ⟨χ, h0, h1⟩ := h.exists_homFamily h'
  refine ⟨HomFamily.embed (E := StandardModule A ⊕[A] StandardModule A) V χ, ?_, ?_⟩
  · exact congrArg (fun θ => V.embCompacts.comp θ) h0
  · exact congrArg (fun θ => V.embCompacts.comp θ) h1

/-- Two standard homomorphisms whose cycles have a common essentially embedded cycle are standard
equivalent. -/
theorem StandardEquiv.of_essEmb {r : Cycle A} {ψ ψ' : StandardHom A}
    (h : r.EssEmb (Cycle.standard ψ)) (h' : r.EssEmb (Cycle.standard ψ')) :
    StandardEquiv ψ ψ' := by
  obtain ⟨s, s', hss, habs⟩ := exists_absorbing_isometries (A := A)
  have e : ∀ φ : StandardHom A,
      StandardEquiv φ ((EvenIsometry.sumOrth s s' hss).embCompacts.comp
        (φ.directSum (0 : StandardHom A))) := fun φ => by
    rw [embCompacts_comp_directSum_zero, EvenIsometry.sumOrth_comp_inl]
    exact habs φ
  exact ((e ψ).trans (of_essEmb_aux _ h h')).trans
    ((of_essEmb_aux _ (Cycle.EssEmb.refl _) (Cycle.EssEmb.refl _)).symm.trans (e ψ').symm)

/-! ### Conjugation by unitaries -/

/-- Vault `arbitrary_unitary_conjugation`, item 2: conjugation by an arbitrary even unitary of
`Ĥ_A` does not change the `≈`-class. -/
theorem StandardEquiv.conj_unitary (W : EvenUnitary A (StandardModule A) (StandardModule A))
    (φ : StandardHom A) : StandardEquiv (W.toIsometry.embCompacts.comp φ) φ :=
  .of_essEmb (r := Cycle.standard φ) ⟨W.toIsometry, fun _ => rfl⟩ (Cycle.EssEmb.refl _)

/-- Vault `arbitrary_unitary_conjugation`, item 1: `V (φ ⊕ 0) V⁻¹ ≈ φ` for an even unitary
`V : Ĥ_A ⊕ Ĥ_A → Ĥ_A`. -/
theorem StandardEquiv.conj_directSum_zero
    (V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A))
    (φ : StandardHom A) :
    StandardEquiv (V.toIsometry.embCompacts.comp (φ.directSum (0 : StandardHom A))) φ := by
  rw [embCompacts_comp_directSum_zero]
  exact .of_essEmb (r := Cycle.standard φ) ⟨_, fun _ => rfl⟩ (Cycle.EssEmb.refl _)

/-- Vault `arbitrary_unitary_conjugation`, item 1: `V (0 ⊕ φ) V⁻¹ ≈ φ`. -/
theorem StandardEquiv.conj_zero_directSum
    (V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A))
    (φ : StandardHom A) :
    StandardEquiv (V.toIsometry.embCompacts.comp ((0 : StandardHom A).directSum φ)) φ := by
  rw [embCompacts_comp_zero_directSum]
  exact .of_essEmb (r := Cycle.standard φ) ⟨_, fun _ => rfl⟩ (Cycle.EssEmb.refl _)

/-! ### The standard form theorem -/

/-- Vault `standard_form_theorem`, item 1: every cycle is equivalent to a standard cycle. -/
theorem Cycle.exists_standard (z : Cycle A) :
    ∃ φ : StandardHom A, Cycle.Equiv z (Cycle.standard φ) := by
  obtain ⟨U⟩ := StandardModule.stabilization_of_countablyGenerated (Cycle.countablyGenerated_red z)
  exact ⟨(U.toIsometry.comp (EvenIsometry.inl A z.red.E (StandardModule A))).embCompacts.comp
    z.red.φ, (Cycle.red_essEmb z).equiv ⟨_, fun _ => rfl⟩⟩

/-- The invariant of the vault proof of `standard_form_theorem`, item 2: the cycle `y` and some
standard cycle `(Ĥ_A, ψ)` with `ψ ≈ φ` have a common essentially embedded nondegenerate cycle. -/
def StdCore (φ : StandardHom A) (y : Cycle A) : Prop :=
  ∃ (ψ : StandardHom A) (r : Cycle A), StandardEquiv φ ψ ∧ r.Nondegenerate ∧ r.EssEmb y ∧
    r.EssEmb (Cycle.standard ψ)

lemma StdCore.of_cores {φ ψ₀ ψ₁ : StandardHom A} {y y' r₀ r₁ : Cycle A}
    (hψ : StandardEquiv ψ₀ ψ₁) (hr₀ : r₀.Nondegenerate) (hr₁ : r₁.Nondegenerate)
    (h₀ : r₀.EssEmb y) (h₀' : r₀.EssEmb (Cycle.standard ψ₀)) (h₁ : r₁.EssEmb y')
    (h₁' : r₁.EssEmb (Cycle.standard ψ₁)) (h : StdCore φ y) : StdCore φ y' := by
  obtain ⟨ψ, r, hφψ, hr, h1, h2⟩ := h
  obtain ⟨i⟩ := Cycle.EssEmb.iso_of_nondegenerate hr₀ hr h₀ h1
  exact ⟨ψ₁, r₁, (hφψ.trans (StandardEquiv.of_essEmb (i.essEmb.trans h2) h₀')).trans hψ, hr₁, h₁,
    h₁'⟩

lemma stdCore_iff_of_move {φ : StandardHom A} {y y' : Cycle A} (h : Cycle.Move y y') :
    StdCore φ y ↔ StdCore φ y' := by
  cases h with
  | iso i =>
    obtain ⟨i⟩ := i
    exact ⟨fun ⟨ψ, r, h, hr, h1, h2⟩ => ⟨ψ, r, h, hr, h1.trans i.essEmb, h2⟩,
      fun ⟨ψ, r, h, hr, h1, h2⟩ => ⟨ψ, r, h, hr, h1.trans i.symm.essEmb, h2⟩⟩
  | concordance c =>
    obtain ⟨χ, r₀, r₁, hr₀, hr₁, h₀, h₀', h₁, h₁'⟩ := c.exists_standard_path
    have hχ : StandardEquiv (χ.toFun 0) (χ.toFun 1) := ⟨χ, rfl, rfl⟩
    exact ⟨StdCore.of_cores hχ hr₀ hr₁ h₀ h₀' h₁ h₁',
      StdCore.of_cores hχ.symm hr₁ hr₀ h₁ h₁' h₀ h₀'⟩

lemma stdCore_iff_of_equiv {φ : StandardHom A} {y y' : Cycle A} (h : Cycle.Equiv y y') :
    StdCore φ y ↔ StdCore φ y' :=
  Cycle.Equiv.le_of_equivalence (r := fun y y' => StdCore φ y ↔ StdCore φ y')
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    (fun _ _ h => stdCore_iff_of_move h) h

/-- Vault `standard_form_theorem`, item 2: two standard cycles are equivalent if and only if their
homomorphisms are standard equivalent. -/
theorem standardEquiv_iff {φ φ' : StandardHom A} :
    Cycle.Equiv (Cycle.standard φ) (Cycle.standard φ') ↔ StandardEquiv φ φ' := by
  refine ⟨fun h => ?_, StandardEquiv.cycle_equiv⟩
  have h0 : StdCore φ (Cycle.standard φ) :=
    ⟨φ, (Cycle.standard φ).red, .refl φ, Cycle.red_nondegenerate _, Cycle.red_essEmb _,
      Cycle.red_essEmb _⟩
  obtain ⟨ψ, r, hφψ, -, h1, h2⟩ := (stdCore_iff_of_equiv h).1 h0
  exact hφψ.trans (StandardEquiv.of_essEmb h2 h1)

/-- Every class in `K(A)` is the class of a standard cycle. -/
theorem K.exists_mk_standard (x : K A) : ∃ φ : StandardHom A, x = K.mk (Cycle.standard φ) := by
  induction x using K.ind with | h z => ?_
  obtain ⟨φ, h⟩ := z.exists_standard
  exact ⟨φ, K.mk_eq_mk.2 h⟩

/-- Vault `standard_form_theorem`, item 3: a map `R` on standard homomorphisms that is constant on
`≈`-classes descends to `K(A)`. -/
def K.liftStandard {Z : Type*} (R : StandardHom A → Z)
    (hR : ∀ φ φ', StandardEquiv φ φ' → R φ = R φ') : K A → Z :=
  Quotient.lift (s := Cycle.setoid A) (fun z => R (Cycle.exists_standard z).choose)
    fun z z' (h : Cycle.Equiv z z') => hR _ _ (standardEquiv_iff.1
      (((Cycle.exists_standard z).choose_spec.symm.trans h).trans
        (Cycle.exists_standard z').choose_spec))

@[simp] theorem K.liftStandard_mk_standard {Z : Type*} (R : StandardHom A → Z)
    (hR : ∀ φ φ', StandardEquiv φ φ' → R φ = R φ') (φ : StandardHom A) :
    K.liftStandard R hR (K.mk (Cycle.standard φ)) = R φ :=
  hR _ _ (standardEquiv_iff.1 (Cycle.exists_standard (Cycle.standard φ)).choose_spec.symm)

/-- Uniqueness in item 3: maps out of `K(A)` agreeing on standard cycles are equal. -/
theorem K.funext_standard {Z : Type*} {f g : K A → Z}
    (h : ∀ φ : StandardHom A, f (K.mk (Cycle.standard φ)) = g (K.mk (Cycle.standard φ))) :
    f = g := by
  funext x
  obtain ⟨φ, rfl⟩ := K.exists_mk_standard x
  exact h φ

/-- The sum of two standard cycles is isomorphic, by an even unitary `V : Ĥ_A ⊕ Ĥ_A → Ĥ_A`, to
the standard cycle of `V (φ ⊕ φ') V⁻¹`. -/
def Cycle.standardSumIso
    (V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A))
    (φ φ' : StandardHom A) :
    ((Cycle.standard φ).sum (Cycle.standard φ')).Iso
      (Cycle.standard (V.toIsometry.embCompacts.comp (φ.directSum φ'))) where
  U := V
  conj f e := EvenIsometry.embCompacts_apply V.toIsometry ((φ.directSum φ') f) e

/-- The additive version of item 3: if moreover `R(V (φ ⊕ φ') V⁻¹) = R(φ) + R(φ')` for one even
unitary `V : Ĥ_A ⊕ Ĥ_A → Ĥ_A` (such a `V` exists by `StandardModule.stabilization_standard`),
then the descended map is a group homomorphism. -/
def K.liftStandardHom {G : Type*} [AddCommGroup G] (R : StandardHom A → G)
    (hR : ∀ φ φ', StandardEquiv φ φ' → R φ = R φ')
    (V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A))
    (hadd : ∀ φ φ' : StandardHom A,
      R (V.toIsometry.embCompacts.comp (φ.directSum φ')) = R φ + R φ') : K A →+ G where
  toFun := K.liftStandard R hR
  map_zero' := by
    have h0 : V.toIsometry.embCompacts.comp
        ((0 : StandardHom A).directSum (0 : StandardHom A)) = 0 := by
      rw [embCompacts_comp_zero_directSum]
      exact GradedHom.ext fun _ => map_zero (EvenIsometry.embCompacts
        (V.toIsometry.comp (EvenIsometry.inr A (StandardModule A) (StandardModule A))))
    have h1 := hadd 0 0
    rw [h0] at h1
    have h2 : K.liftStandard R hR (K.mk (Cycle.standard 0)) = 0 :=
      (K.liftStandard_mk_standard R hR 0).trans
        (add_left_cancel (a := R 0) (h1.symm.trans (add_zero _).symm))
    exact (congrArg (K.liftStandard R hR) (K.mk_zeroOn (GHilb.of (StandardModule A))).symm).trans
      h2
  map_add' x y := by
    obtain ⟨φ, rfl⟩ := K.exists_mk_standard x
    obtain ⟨φ', rfl⟩ := K.exists_mk_standard y
    have h : K.mk (Cycle.standard φ) + K.mk (Cycle.standard φ') =
        K.mk (Cycle.standard (V.toIsometry.embCompacts.comp (φ.directSum φ'))) :=
      K.mk_eq_mk.2 (.of_iso ⟨Cycle.standardSumIso V φ φ'⟩)
    change K.liftStandard R hR (K.mk (Cycle.standard φ) + K.mk (Cycle.standard φ')) =
      K.liftStandard R hR (K.mk (Cycle.standard φ)) +
        K.liftStandard R hR (K.mk (Cycle.standard φ'))
    rw [h, K.liftStandard_mk_standard, K.liftStandard_mk_standard, K.liftStandard_mk_standard,
      hadd]

@[simp] theorem K.liftStandardHom_mk_standard {G : Type*} [AddCommGroup G] (R : StandardHom A → G)
    (hR : ∀ φ φ', StandardEquiv φ φ' → R φ = R φ')
    (V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A))
    (hadd : ∀ φ φ' : StandardHom A,
      R (V.toIsometry.embCompacts.comp (φ.directSum φ')) = R φ + R φ') (φ : StandardHom A) :
    K.liftStandardHom R hR V hadd (K.mk (Cycle.standard φ)) = R φ :=
  K.liftStandard_mk_standard R hR φ

end IndexTheory.KTheory

end
