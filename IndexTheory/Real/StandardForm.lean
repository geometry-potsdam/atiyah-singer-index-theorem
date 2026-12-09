/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.KernelLifting
public import IndexTheory.KTheory.StandardForm

@[expose] public section

/-!
# The Real standard form theorem

Vault: `definitions/standard_equivalence.md`, `statements/standard_form_theorem.md`,
`statements/arbitrary_unitary_conjugation.md` (Real versions).

* Real standard homomorphisms `φ : 𝒮 → 𝒦_A(Ĥ_A)` (with `Ĥ_A` the Real standard module) and Real
  standard equivalence `RStandardEquiv` (a fixed-carrier homotopy of Real homomorphisms).
* The absorbing isometries `s`, `s'` of the plain proof (`absorbS`, `absorbS'`, `absorbFamily`)
  are Real when the stabilization unitary is (`exists_isReal_stabilization`).
* `RCycle.exists_standard`, `rstandardEquiv_iff` and `KR.liftStandardHom`: maps out of `KR(A)`
  defined on Real standard homomorphisms. The induction over moves (`RStdCore`) is replayed for
  Real cycles.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

universe u

local notation "I" => unitInterval

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-! ### Real standard homomorphisms -/

/-- The Real standard cycle `(Ĥ_A, φ)`. -/
def RCycle.standard {φ : StandardHom A} (hφ : φ.IsReal) : RCycle A :=
  ⟨RGHilb.standard A, φ, hφ⟩

@[simp] lemma RCycle.toCycle_standard {φ : StandardHom A} (hφ : φ.IsReal) :
    (RCycle.standard hφ).toCycle = Cycle.standard φ := rfl

/-- **Real standard equivalence**: a fixed-carrier homotopy of Real standard homomorphisms. -/
def RStandardEquiv (φ φ' : StandardHom A) : Prop :=
  ∃ χ : HomFamily 𝒮 A (StandardModule A), (∀ s, (χ.toFun s).IsReal) ∧ χ.toFun 0 = φ ∧
    χ.toFun 1 = φ'

namespace RStandardEquiv

lemma refl {φ : StandardHom A} (hφ : φ.IsReal) : RStandardEquiv φ φ :=
  ⟨HomFamily.const φ, fun _ => hφ, rfl, rfl⟩

lemma symm {φ φ' : StandardHom A} (h : RStandardEquiv φ φ') : RStandardEquiv φ' φ := by
  obtain ⟨χ, hr, h0, h1⟩ := h
  exact ⟨χ.symm, fun _ => hr _, χ.symm_zero.trans h1, χ.symm_one.trans h0⟩

lemma trans {φ φ' φ'' : StandardHom A} (h : RStandardEquiv φ φ') (h' : RStandardEquiv φ' φ'') :
    RStandardEquiv φ φ'' := by
  obtain ⟨χ, hr, h0, h1⟩ := h
  obtain ⟨χ', hr', h0', h1'⟩ := h'
  exact ⟨χ.trans χ' (h1.trans h0'.symm),
    isReal_homFamily_trans (H := RGHilb.standard A) χ χ' _ hr hr',
    (χ.trans_zero χ' _).trans h0, (χ.trans_one χ' _).trans h1'⟩

lemma isReal_left {φ φ' : StandardHom A} (h : RStandardEquiv φ φ') : φ.IsReal := by
  obtain ⟨χ, hr, h0, -⟩ := h
  exact h0 ▸ hr 0

lemma isReal_right {φ φ' : StandardHom A} (h : RStandardEquiv φ φ') : φ'.IsReal := by
  obtain ⟨χ, hr, -, h1⟩ := h
  exact h1 ▸ hr 1

lemma toStandardEquiv {φ φ' : StandardHom A} (h : RStandardEquiv φ φ') : StandardEquiv φ φ' :=
  let ⟨χ, _, h0, h1⟩ := h; ⟨χ, h0, h1⟩

/-- Real standard equivalent homomorphisms have equivalent Real cycles. -/
theorem cycle_equiv {φ φ' : StandardHom A} (h : RStandardEquiv φ φ') (hφ : φ.IsReal)
    (hφ' : φ'.IsReal) : RCycle.Equiv (RCycle.standard hφ) (RCycle.standard hφ') := by
  obtain ⟨χ, hr, h0, h1⟩ := h
  exact RCycle.Equiv.of_homFamily (H := RGHilb.standard A) χ hr h0 h1 hφ hφ'

end RStandardEquiv

/-! ### Real absorption -/

section Absorption

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule A H] [RealHilbertModule A H]

/-- The Real structure of the cone `C₀((0,1], H)` (pointwise; as in `RGHilb.cone`). -/
instance instRealHilbertModuleCone : RealHilbertModule (C(I, A)) (cone A H).toSubmodule :=
  RealHilbertModule.submodule (cone A H) (realOp_mem_cone (A := A))

lemma realOp_constSummand (x : H) :
    realOp (A := C(I, A)) (constSummand A x) = constSummand A (realOp (A := A) x) :=
  HilbertModules.DirectSum.ext (Subtype.ext (map_zero (realOp (A := C(I, A))))) rfl

lemma realOp_coneSummand (x : H) :
    realOp (A := C(I, A)) (coneSummand A x) = coneSummand A (realOp (A := A) x) :=
  HilbertModules.DirectSum.ext
    (Subtype.ext (ContinuousMap.ext fun s => by
      change realOp (A := A) (((s : ℝ) : ℂ) • x) = ((s : ℝ) : ℂ) • realOp (A := A) x
      rw [(realOp (A := A)).map_smulₛₗ, Complex.conj_ofReal]))
    (map_zero (realOp (A := C(I, A))))

variable {U : EvenUnitary (C(I, A)) ((cone A H).toSubmodule ⊕[C(I, A)] C(I, H)) C(I, H)}

lemma isReal_pathIso (hU : U.IsReal) (t : I) : (pathIso U t).IsReal := fun x => by
  rw [pathIso_apply, pathIso_apply, ← realOp_constSummand, hU]; rfl

lemma isReal_sideIso (hU : U.IsReal) : (sideIso U).IsReal := fun x => by
  rw [sideIso_apply, sideIso_apply, ← realOp_coneSummand, hU]; rfl

lemma isReal_absorbW (hU : U.IsReal) : (absorbW U).IsReal := isReal_pathIso hU 0

lemma isReal_absorbS (hU : U.IsReal) : (absorbS U).IsReal :=
  (isReal_absorbW hU).symm.toIsometry.comp (isReal_pathIso hU 1)

lemma isReal_absorbS' (hU : U.IsReal) : (absorbS' U).IsReal :=
  (isReal_absorbW hU).symm.toIsometry.comp (isReal_sideIso hU)

lemma isReal_absorbFamily (hU : U.IsReal) {φ : 𝒮 →⋆ᵍ 𝒦[A](H)} (hφ : φ.IsReal) (t : I) :
    ((absorbFamily U φ).toFun t).IsReal :=
  (isReal_embCompacts ((isReal_absorbW hU).symm.toIsometry.comp (isReal_pathIso hU t))).comp hφ

end Absorption

/-- The Real standard module carries Real even isometries `s`, `s'` with orthogonal ranges such
that `φ ≈ s_* ∘ φ` (Real standard equivalence) for every Real standard homomorphism `φ`. -/
theorem exists_isReal_absorbing_isometries :
    ∃ s s' : EvenIsometry A (StandardModule A) (StandardModule A), s.IsReal ∧ s'.IsReal ∧
      (∀ x y, ⟪s x, s' y⟫_[A] = 0) ∧
      ∀ φ : StandardHom A, φ.IsReal → RStandardEquiv φ (s.embCompacts.comp φ) := by
  obtain ⟨U, hU⟩ := exists_isReal_stabilization (E := (cone A (StandardModule A)).toSubmodule)
    (StandardModule.coordinates A).interval StandardModule.isReal_coordinates.interval
    (countablyGeneratedInMultiplier_cone
      (StandardModule.coordinates A).interval.countablyGeneratedInMultiplier)
  exact ⟨absorbS U, absorbS' U, isReal_absorbS hU, isReal_absorbS' hU,
    hinner_absorbS_absorbS' U, fun φ hφ =>
      ⟨absorbFamily U φ, isReal_absorbFamily hU hφ, absorbFamily_zero U φ, absorbFamily_one U φ⟩⟩

/-! ### Standard homomorphisms with a common core -/

lemma _root_.IndexTheory.HilbertModules.EvenIsometry.IsReal.sumOrth
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
    [CompleteSpace E] [GradedHilbertModule A E] [RealHilbertModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
    [CompleteSpace F] [GradedHilbertModule A F] [RealHilbertModule A F]
    {s s' : EvenIsometry A E F} (hs : s.IsReal) (hs' : s'.IsReal)
    (h : ∀ x y, ⟪s x, s' y⟫_[A] = 0) : (EvenIsometry.sumOrth s s' h).IsReal := fun v => by
  change s (realOp (A := A) v.1) + s' (realOp (A := A) v.2) = realOp (A := A) (s v.1 + s' v.2)
  rw [hs, hs', map_add]

/-- Real version of `StandardEquiv.of_essEmb_aux` (rotation). -/
lemma RStandardEquiv.of_essEmb_aux
    {V : EvenIsometry A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)}
    (hV : V.IsReal) {r : RCycle A} {ψ ψ' : StandardHom A} {hψ : ψ.IsReal} {hψ' : ψ'.IsReal}
    (h : r.EssEmb (RCycle.standard hψ)) (h' : r.EssEmb (RCycle.standard hψ')) :
    RStandardEquiv (V.embCompacts.comp (ψ.directSum (0 : StandardHom A)))
      (V.embCompacts.comp ((0 : StandardHom A).directSum ψ')) := by
  obtain ⟨j₁, hj₁r, hj₁⟩ := h
  obtain ⟨j₂, hj₂r, hj₂⟩ := h'
  refine ⟨HomFamily.embed (E := StandardModule A ⊕[A] StandardModule A) V
      (Cycle.rotHomFamily r.toCycle (E₁ := GHilb.of (StandardModule A))
        (E₂ := GHilb.of (StandardModule A)) j₁ j₂),
    fun t => (isReal_embCompacts hV).comp
      (RCycle.isReal_rotHomFamily (r := r) (E₁ := RGHilb.standard A) (E₂ := RGHilb.standard A)
        hj₁r hj₂r t), ?_, ?_⟩
  · exact congrArg (fun θ => V.embCompacts.comp θ)
      (Cycle.rotHomFamily_zero (r := r.toCycle) (z₁ := Cycle.standard ψ)
        (z₂ := Cycle.standard ψ') hj₁ j₂)
  · exact congrArg (fun θ => V.embCompacts.comp θ)
      (Cycle.rotHomFamily_one (r := r.toCycle) (z₁ := Cycle.standard ψ)
        (z₂ := Cycle.standard ψ') j₁ hj₂)

/-- Two Real standard homomorphisms whose Real cycles have a common Real-essentially embedded
cycle are Real standard equivalent. -/
theorem RStandardEquiv.of_essEmb {r : RCycle A} {ψ ψ' : StandardHom A} {hψ : ψ.IsReal}
    {hψ' : ψ'.IsReal} (h : r.EssEmb (RCycle.standard hψ)) (h' : r.EssEmb (RCycle.standard hψ')) :
    RStandardEquiv ψ ψ' := by
  obtain ⟨s, s', hs, hs', hss, habs⟩ := exists_isReal_absorbing_isometries (A := A)
  have hV := hs.sumOrth hs' hss
  have e : ∀ φ : StandardHom A, φ.IsReal →
      RStandardEquiv φ ((EvenIsometry.sumOrth s s' hss).embCompacts.comp
        (φ.directSum (0 : StandardHom A))) := fun φ hφ => by
    rw [embCompacts_comp_directSum_zero, EvenIsometry.sumOrth_comp_inl]
    exact habs φ hφ
  exact ((e ψ hψ).trans (of_essEmb_aux hV h h')).trans
    ((of_essEmb_aux hV (RCycle.EssEmb.refl (RCycle.standard hψ'))
      (RCycle.EssEmb.refl _)).symm.trans (e ψ' hψ').symm)

/-! ### Conjugation by Real unitaries -/

theorem RStandardEquiv.conj_unitary {W : EvenUnitary A (StandardModule A) (StandardModule A)}
    (hW : W.IsReal) {φ : StandardHom A} (hφ : φ.IsReal) :
    RStandardEquiv (W.toIsometry.embCompacts.comp φ) φ :=
  .of_essEmb (r := RCycle.standard hφ) (hψ := (isReal_embCompacts hW.toIsometry).comp hφ)
    ⟨W.toIsometry, hW.toIsometry, fun _ => rfl⟩ (RCycle.EssEmb.refl _)

theorem RStandardEquiv.conj_directSum_zero
    {V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)}
    (hV : V.IsReal) {φ : StandardHom A} (hφ : φ.IsReal) :
    RStandardEquiv (V.toIsometry.embCompacts.comp (φ.directSum (0 : StandardHom A))) φ := by
  rw [embCompacts_comp_directSum_zero]
  have hj := hV.toIsometry.comp (isReal_isometry_inl (A := A) (E := StandardModule A)
    (F := StandardModule A))
  exact .of_essEmb (r := RCycle.standard hφ) (hψ := (isReal_embCompacts hj).comp hφ)
    ⟨_, hj, fun _ => rfl⟩ (RCycle.EssEmb.refl _)

theorem RStandardEquiv.conj_zero_directSum
    {V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)}
    (hV : V.IsReal) {φ : StandardHom A} (hφ : φ.IsReal) :
    RStandardEquiv (V.toIsometry.embCompacts.comp ((0 : StandardHom A).directSum φ)) φ := by
  rw [embCompacts_comp_zero_directSum]
  have hj := hV.toIsometry.comp (isReal_isometry_inr (A := A) (E := StandardModule A)
    (F := StandardModule A))
  exact .of_essEmb (r := RCycle.standard hφ) (hψ := (isReal_embCompacts hj).comp hφ)
    ⟨_, hj, fun _ => rfl⟩ (RCycle.EssEmb.refl _)

/-! ### The Real standard form theorem -/

/-- Real `standard_form_theorem`, item 1: every Real cycle is equivalent to a Real standard
cycle. -/
theorem RCycle.exists_standard (z : RCycle A) :
    ∃ (φ : StandardHom A) (hφ : φ.IsReal), RCycle.Equiv z (RCycle.standard hφ) := by
  let : RealHilbertModule A (Cycle.red z.toCycle).E := z.red.E.instReal
  obtain ⟨U, hU⟩ := exists_isReal_stabilization (E := (Cycle.red z.toCycle).E)
    (StandardModule.coordinates A) StandardModule.isReal_coordinates
    (Cycle.countablyGenerated_red z.toCycle).inMultiplier
  have hj : (U.toIsometry.comp
      (EvenIsometry.inl A (Cycle.red z.toCycle).E (StandardModule A))).IsReal :=
    hU.toIsometry.comp isReal_isometry_inl
  exact ⟨_, (isReal_embCompacts hj).comp z.red.isReal,
    (RCycle.red_essEmb z).equiv ⟨_, hj, fun _ => rfl⟩⟩

/-- The invariant of the Real standard form theorem, item 2 (Real version of `StdCore`). -/
def RStdCore (φ : StandardHom A) (y : RCycle A) : Prop :=
  ∃ (ψ : StandardHom A) (hψ : ψ.IsReal) (r : RCycle A), RStandardEquiv φ ψ ∧
    r.toCycle.Nondegenerate ∧ r.EssEmb y ∧ r.EssEmb (RCycle.standard hψ)

lemma RStdCore.of_cores {φ ψ₀ ψ₁ : StandardHom A} {hψ₀ : ψ₀.IsReal} {hψ₁ : ψ₁.IsReal}
    {y y' r₀ r₁ : RCycle A} (hψ : RStandardEquiv ψ₀ ψ₁) (hr₀ : r₀.toCycle.Nondegenerate)
    (hr₁ : r₁.toCycle.Nondegenerate) (h₀ : r₀.EssEmb y) (h₀' : r₀.EssEmb (RCycle.standard hψ₀))
    (h₁ : r₁.EssEmb y') (h₁' : r₁.EssEmb (RCycle.standard hψ₁)) (h : RStdCore φ y) :
    RStdCore φ y' := by
  obtain ⟨ψ, hψr, r, hφψ, hr, h1, h2⟩ := h
  obtain ⟨i⟩ := RCycle.EssEmb.iso_of_nondegenerate hr₀ hr h₀ h1
  exact ⟨ψ₁, hψ₁, r₁,
    (hφψ.trans (RStandardEquiv.of_essEmb ((RCycle.RIso.essEmb i).trans h2) h₀')).trans hψ, hr₁,
    h₁, h₁'⟩

lemma rstdCore_iff_of_move {φ : StandardHom A} {y y' : RCycle A} (h : RCycle.Move y y') :
    RStdCore φ y ↔ RStdCore φ y' := by
  cases h with
  | iso i =>
    obtain ⟨i⟩ := i
    exact ⟨fun ⟨ψ, hψ, r, h, hr, h1, h2⟩ => ⟨ψ, hψ, r, h, hr, h1.trans i.essEmb, h2⟩,
      fun ⟨ψ, hψ, r, h, hr, h1, h2⟩ => ⟨ψ, hψ, r, h, hr, h1.trans i.symm.essEmb, h2⟩⟩
  | concordance c =>
    obtain ⟨χ, hχ, r₀, r₁, hr₀, hr₁, h₀, h₀', h₁, h₁'⟩ := c.exists_standard_path
    have hχ' : RStandardEquiv (χ.toFun 0) (χ.toFun 1) := ⟨χ, hχ, rfl, rfl⟩
    exact ⟨RStdCore.of_cores (hψ₀ := hχ 0) (hψ₁ := hχ 1) hχ' hr₀ hr₁ h₀ h₀' h₁ h₁',
      RStdCore.of_cores (hψ₀ := hχ 1) (hψ₁ := hχ 0) hχ'.symm hr₁ hr₀ h₁ h₁' h₀ h₀'⟩

lemma rstdCore_iff_of_equiv {φ : StandardHom A} {y y' : RCycle A} (h : RCycle.Equiv y y') :
    RStdCore φ y ↔ RStdCore φ y' := by
  induction h with
  | rel y y' h => exact rstdCore_iff_of_move h
  | refl y => exact Iff.rfl
  | symm y y' _ ih => exact ih.symm
  | trans y y' y'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Real `standard_form_theorem`, item 2: two Real standard cycles are equivalent if and only if
their homomorphisms are Real standard equivalent. -/
theorem rstandardEquiv_iff {φ φ' : StandardHom A} (hφ : φ.IsReal) (hφ' : φ'.IsReal) :
    RCycle.Equiv (RCycle.standard hφ) (RCycle.standard hφ') ↔ RStandardEquiv φ φ' := by
  refine ⟨fun h => ?_, fun h => h.cycle_equiv hφ hφ'⟩
  have h0 : RStdCore φ (RCycle.standard hφ) :=
    ⟨φ, hφ, (RCycle.standard hφ).red, .refl hφ, RCycle.red_nondegenerate _,
      RCycle.red_essEmb _, RCycle.red_essEmb _⟩
  obtain ⟨ψ, hψ, r, hφψ, -, h1, h2⟩ := (rstdCore_iff_of_equiv h).1 h0
  exact hφψ.trans (RStandardEquiv.of_essEmb h2 h1)

/-- Every class in `KR(A)` is the class of a Real standard cycle. -/
theorem KR.exists_mk_standard (x : KR A) :
    ∃ (φ : StandardHom A) (hφ : φ.IsReal), x = KR.mk (RCycle.standard hφ) := by
  induction x using KR.ind with | h z => ?_
  obtain ⟨φ, hφ, h⟩ := z.exists_standard
  exact ⟨φ, hφ, KR.mk_eq_mk.2 h⟩

/-- Real `standard_form_theorem`, item 3: a map `R` on Real standard homomorphisms that is
constant on Real standard equivalence classes descends to `KR(A)`. -/
def KR.liftStandard {Z : Type*} (R : (φ : StandardHom A) → φ.IsReal → Z)
    (hR : ∀ φ φ' hφ hφ', RStandardEquiv φ φ' → R φ hφ = R φ' hφ') : KR A → Z :=
  Quotient.lift (s := RCycle.setoid A)
    (fun z => R z.exists_standard.choose z.exists_standard.choose_spec.choose)
    fun z z' (h : RCycle.Equiv z z') => hR _ _ _ _ ((rstandardEquiv_iff _ _).1
      ((z.exists_standard.choose_spec.choose_spec.symm.trans h).trans
        z'.exists_standard.choose_spec.choose_spec))

@[simp] theorem KR.liftStandard_mk_standard {Z : Type*} (R : (φ : StandardHom A) → φ.IsReal → Z)
    (hR : ∀ φ φ' hφ hφ', RStandardEquiv φ φ' → R φ hφ = R φ' hφ') {φ : StandardHom A}
    (hφ : φ.IsReal) : KR.liftStandard R hR (KR.mk (RCycle.standard hφ)) = R φ hφ :=
  hR _ _ _ _ ((rstandardEquiv_iff _ _).1
    (RCycle.standard hφ).exists_standard.choose_spec.choose_spec.symm)

/-- Uniqueness in item 3: maps out of `KR(A)` agreeing on Real standard cycles are equal. -/
theorem KR.funext_standard {Z : Type*} {f g : KR A → Z}
    (h : ∀ (φ : StandardHom A) (hφ : φ.IsReal),
      f (KR.mk (RCycle.standard hφ)) = g (KR.mk (RCycle.standard hφ))) : f = g := by
  funext x
  obtain ⟨φ, hφ, rfl⟩ := KR.exists_mk_standard x
  exact h φ hφ

lemma isReal_conjSum
    {V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)}
    (hV : V.IsReal) {φ φ' : StandardHom A} (hφ : φ.IsReal) (hφ' : φ'.IsReal) :
    (V.toIsometry.embCompacts.comp (φ.directSum φ')).IsReal :=
  (isReal_embCompacts hV.toIsometry).comp (isReal_directSum hφ hφ')

/-- The sum of two Real standard cycles is Real isomorphic, by a Real even unitary
`V : Ĥ_A ⊕ Ĥ_A → Ĥ_A`, to the Real standard cycle of `V (φ ⊕ φ') V⁻¹`. -/
def RCycle.standardSumIso
    {V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)}
    (hV : V.IsReal) {φ φ' : StandardHom A} (hφ : φ.IsReal) (hφ' : φ'.IsReal) :
    ((RCycle.standard hφ).sum (RCycle.standard hφ')).RIso
      (RCycle.standard (isReal_conjSum hV hφ hφ')) :=
  ⟨Cycle.standardSumIso V φ φ', hV⟩

/-- The additive version of item 3, for a Real even unitary `V : Ĥ_A ⊕ Ĥ_A → Ĥ_A`. -/
def KR.liftStandardHom {G : Type*} [AddCommGroup G] (R : (φ : StandardHom A) → φ.IsReal → G)
    (hR : ∀ φ φ' hφ hφ', RStandardEquiv φ φ' → R φ hφ = R φ' hφ')
    {V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)}
    (hV : V.IsReal)
    (hadd : ∀ (φ φ' : StandardHom A) (hφ : φ.IsReal) (hφ' : φ'.IsReal),
      R _ (isReal_conjSum hV hφ hφ') = R φ hφ + R φ' hφ') : KR A →+ G :=
  AddMonoidHom.mk' (KR.liftStandard R hR) fun x y => by
    obtain ⟨φ, hφ, rfl⟩ := KR.exists_mk_standard x
    obtain ⟨φ', hφ', rfl⟩ := KR.exists_mk_standard y
    have h : KR.mk (RCycle.standard hφ) + KR.mk (RCycle.standard hφ') =
        KR.mk (RCycle.standard (isReal_conjSum hV hφ hφ')) :=
      KR.mk_eq_mk.2 (.of_iso (RCycle.standardSumIso hV hφ hφ'))
    rw [h, KR.liftStandard_mk_standard, KR.liftStandard_mk_standard,
      KR.liftStandard_mk_standard, hadd]

@[simp] theorem KR.liftStandardHom_mk_standard {G : Type*} [AddCommGroup G]
    (R : (φ : StandardHom A) → φ.IsReal → G)
    (hR : ∀ φ φ' hφ hφ', RStandardEquiv φ φ' → R φ hφ = R φ' hφ')
    {V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A)}
    (hV : V.IsReal)
    (hadd : ∀ (φ φ' : StandardHom A) (hφ : φ.IsReal) (hφ' : φ'.IsReal),
      R _ (isReal_conjSum hV hφ hφ') = R φ hφ + R φ' hφ') {φ : StandardHom A} (hφ : φ.IsReal) :
    KR.liftStandardHom R hR hV hadd (KR.mk (RCycle.standard hφ)) = R φ hφ :=
  KR.liftStandard_mk_standard R hR hφ

/-- `Ĥ_A ⊕ Ĥ_A ≅ Ĥ_A` by a Real even unitary. -/
theorem exists_isReal_stabilization_standard :
    ∃ V : EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A), V.IsReal :=
  exists_isReal_stabilization (StandardModule.coordinates A) StandardModule.isReal_coordinates
    (StandardModule.countablyGeneratedInMultiplier A)

end IndexTheory.Real
