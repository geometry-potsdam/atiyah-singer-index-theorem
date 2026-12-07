/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Inverse
public import IndexTheory.Real.Stabilization
public import IndexTheory.KTheory.EssentialEmbedding

@[expose] public section

/-!
# Real essential embeddings, supports and reductions

Vault: `definitions/support_of_a_cycle.md`, `statements/support_restriction.md`,
`statements/support_reduction_theorem.md` (Real versions).

* `EvenIsometry.IsReal j`: `j ∘ τ = τ ∘ j`. Then the transport `K ↦ j_* K` of compact operators
  commutes with `τ` (`realConj_embCompacts`), since `τ S τ` is the transport of `τ K τ` whenever
  `S` is that of `K` (`IsEmb.realConj`).
* `RCycle.EssEmb r z`: `r ≼ z` through a Real isometry. If `r ≼ z₁` and `r ≼ z₂`, the plain
  rotation homotopy `Cycle.rotHomFamily` is Real, hence `z₁ ∼ z₂`; two nondegenerate Real
  cycles essentially embedded in the same Real cycle are Real-isomorphic (`Cycle.isoOfEmb`).
* The support of a Real cycle is `τ`-invariant; restrictions to `τ`-invariant submodules and the
  reduction are Real cycles, Real-essentially embedded in the cycle.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

universe u

/-! ### Real isometries -/

section Isometry

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {E F G R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule A F] [RealHilbertModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G] [CompleteSpace G]
  [GradedHilbertModule A G] [RealHilbertModule A G]
  [NormedAddCommGroup R] [NormedSpace ℂ R] [SMul Aᵐᵒᵖ R] [CStarModule Aᵐᵒᵖ R] [CompleteSpace R]
  [GradedHilbertModule A R] [RealHilbertModule A R]

/-- An even isometry between Real modules is **Real** if it commutes with `τ`. -/
def _root_.IndexTheory.HilbertModules.EvenIsometry.IsReal (j : EvenIsometry A E F) : Prop :=
  ∀ e, j (realOp (A := A) e) = realOp (A := A) (j e)

lemma isReal_isometry_refl : (EvenIsometry.refl A E).IsReal := fun _ => rfl

lemma _root_.IndexTheory.HilbertModules.EvenIsometry.IsReal.comp {k : EvenIsometry A F G}
    {j : EvenIsometry A E F} (hk : k.IsReal) (hj : j.IsReal) : (k.comp j).IsReal := fun e => by
  rw [EvenIsometry.comp_apply, EvenIsometry.comp_apply, hj, hk]

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.IsReal.toIsometry {U : EvenUnitary A E F}
    (hU : U.IsReal) : U.toIsometry.IsReal := hU

lemma isReal_isometry_inl : (EvenIsometry.inl A E F).IsReal := isReal_inl

lemma isReal_isometry_inr : (EvenIsometry.inr A E F).IsReal := isReal_inr

lemma isReal_rot {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {j₁ : EvenIsometry A R E}
    {j₂ : EvenIsometry A R F} (hj₁ : j₁.IsReal) (hj₂ : j₂.IsReal) :
    (EvenIsometry.rot c s h j₁ j₂).IsReal := fun e => by
  rw [EvenIsometry.rot_apply, EvenIsometry.rot_apply, map_add, (realOp (A := A)).map_smulₛₗ,
    (realOp (A := A)).map_smulₛₗ, Complex.conj_ofReal, Complex.conj_ofReal, hj₁, hj₂,
    ← isReal_inl, ← isReal_inr]

lemma isReal_rotFamily {j₁ : EvenIsometry A R E} {j₂ : EvenIsometry A R F} (hj₁ : j₁.IsReal)
    (hj₂ : j₂.IsReal) (t : unitInterval) : (EvenIsometry.rotFamily j₁ j₂ t).IsReal :=
  isReal_rot _ hj₁ hj₂

lemma isReal_factorUnitary {j : EvenIsometry A E R} {j' : EvenIsometry A F R}
    (hj : j.IsReal) (hj' : j'.IsReal) (h : Set.range j = Set.range j') :
    (EvenIsometry.factorUnitary j j' h).IsReal := fun e => j'.injective <| by
  rw [EvenIsometry.apply_factorUnitary, hj', EvenIsometry.apply_factorUnitary, hj]

lemma isReal_incl (N : HilbertSubmodule A E)
    (hN : ∀ x ∈ N.toSubmodule, realOp (A := A) x ∈ N.toSubmodule) :
    letI := RealHilbertModule.submodule N hN
    N.incl.IsReal :=
  fun _ => rfl

/-- `τ S τ` is the transport of `τ K τ` along a Real isometry `j` if `S` is that of `K`. -/
lemma isEmb_realConj {j : EvenIsometry A E F} (hj : j.IsReal) {K : 𝓛[A](E)} {S : 𝓛[A](F)}
    (h : EvenIsometry.IsEmb j K S) : EvenIsometry.IsEmb j (realConj K) (realConj S) where
  comm e := by
    rw [realConj_adjointable_apply, realConj_adjointable_apply, ← hj, h.comm, hj]
  comm_adj e := by
    change realOp (A := A) (S.adjoint (realOp (A := A) (j e))) =
      j (realOp (A := A) (K.adjoint (realOp (A := A) e)))
    rw [← hj, h.comm_adj, hj]
  range y := by
    obtain ⟨u, hu⟩ := h.range (realOp (A := A) y)
    exact ⟨realOp (A := A) u, by rw [hj, hu]; rfl⟩
  range_adj y := by
    obtain ⟨u, hu⟩ := h.range_adj (realOp (A := A) y)
    exact ⟨realOp (A := A) u, by rw [hj, hu]; rfl⟩

/-- The transport along a Real isometry commutes with `τ`. -/
lemma realConj_embCompacts {j : EvenIsometry A E F} (hj : j.IsReal) (K : 𝒦[A](E)) :
    realConj (j.embCompacts K) = j.embCompacts (realConj K) :=
  Subtype.ext <| by
    rw [coe_realConj_compacts]
    exact ((EvenIsometry.isEmb_embCompacts j (realConj K)).unique
      (by rw [coe_realConj_compacts]
          exact isEmb_realConj hj (EvenIsometry.isEmb_embCompacts j K))).symm

lemma isReal_embCompacts {j : EvenIsometry A E F} (hj : j.IsReal) : j.embCompacts.IsReal :=
  fun K => (realConj_embCompacts hj K).symm

end Isometry

/-! ### Closed spans -/

section Span

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E] [RealHilbertModule A E]

/-- `τ` preserves the closed span of a set `S` with `τ(S) ⊆ span S`. -/
lemma realOp_mem_closure_span {S : Set E}
    (hS : ∀ x ∈ S, realOp (A := A) x ∈ Submodule.span ℂ S) {x : E}
    (hx : x ∈ (Submodule.span ℂ S).topologicalClosure) :
    realOp (A := A) x ∈ (Submodule.span ℂ S).topologicalClosure := by
  let T := (Submodule.span ℂ S).topologicalClosure
  let P : Submodule ℂ E :=
    { carrier := {x | realOp (A := A) x ∈ T}
      add_mem' := fun {x y} (hx : realOp (A := A) x ∈ T) (hy : realOp (A := A) y ∈ T) =>
        show realOp (A := A) (x + y) ∈ T by rw [map_add]; exact T.add_mem hx hy
      zero_mem' := show realOp (A := A) (0 : E) ∈ T by rw [map_zero]; exact T.zero_mem
      smul_mem' := fun c x (hx : realOp (A := A) x ∈ T) =>
        show realOp (A := A) (c • x) ∈ T by
          rw [(realOp (A := A)).map_smulₛₗ]; exact T.smul_mem _ hx }
  have hP : IsClosed (P : Set E) :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_realOp
  exact Submodule.topologicalClosure_minimal (Submodule.span ℂ S) (t := P)
    (Submodule.span_le.2 fun y hy =>
      show realOp (A := A) y ∈ T from Submodule.le_topologicalClosure _ (hS y hy)) hP hx

end Span

/-! ### Real essential embeddings -/

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

namespace RCycle

variable {r r' z z₁ z₂ : RCycle A}

/-- `r ≼ z` through a Real isometry: a Real even isometry `j : r.E → z.E` with
`z.φ = j_* ∘ r.φ`. -/
def EssEmb (r z : RCycle A) : Prop :=
  ∃ j : EvenIsometry A r.E z.E, j.IsReal ∧ ∀ f, z.φ f = j.embCompacts (r.φ f)

lemma EssEmb.toCycle (h : r.EssEmb z) : r.toCycle.EssEmb z.toCycle :=
  let ⟨j, _, hj⟩ := h; ⟨j, hj⟩

lemma EssEmb.refl (z : RCycle A) : z.EssEmb z :=
  ⟨EvenIsometry.refl A z.E, isReal_isometry_refl, fun _ =>
    Subtype.ext (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.IsEmb.refl _)).symm⟩

lemma EssEmb.trans {z' : RCycle A} (h : r.EssEmb z) (h' : z.EssEmb z') : r.EssEmb z' := by
  obtain ⟨j, hjr, hj⟩ := h
  obtain ⟨j', hj'r, hj'⟩ := h'
  exact ⟨j'.comp j, hj'r.comp hjr, fun f => by rw [hj', hj, EvenIsometry.embCompacts_comp]; rfl⟩

/-- Real-isomorphic cycles are Real-essentially embedded in each other. -/
lemma RIso.essEmb {x y : RCycle A} (i : x.RIso y) : x.EssEmb y :=
  ⟨i.U.toIsometry, i.isReal.toIsometry, i.toIso.φ_eq⟩

/-- `z ≼ (M ⊕ z.E, 0 ⊕ z.φ)`. -/
lemma essEmb_zero_directSum (z : RCycle A) (M : RGHilb A) :
    z.EssEmb ⟨M.sum z.E, (0 : 𝒮 →⋆ᵍ 𝒦[A](M)).directSum z.φ,
      isReal_directSum (fun _ => realConj_zero.symm) z.isReal⟩ :=
  ⟨EvenIsometry.inr A M z.E, isReal_isometry_inr, fun f =>
    Subtype.ext
      (EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inr (z.toCycle.op f))).symm⟩

/-- The plain rotation homotopy of Real isometries is a homotopy of Real homomorphisms. -/
lemma isReal_rotHomFamily {E₁ E₂ : RGHilb A} {j₁ : EvenIsometry A r.E E₁}
    {j₂ : EvenIsometry A r.E E₂} (hj₁ : j₁.IsReal) (hj₂ : j₂.IsReal) (t : unitInterval) :
    ((Cycle.rotHomFamily r.toCycle (E₁ := E₁.toGHilb) (E₂ := E₂.toGHilb) j₁ j₂).toFun t).IsReal :=
  (isReal_embCompacts (isReal_rotFamily hj₁ hj₂ t)).comp r.isReal

/-- Real cycles with a common Real-essentially embedded cycle are equivalent. -/
theorem EssEmb.equiv (h₁ : r.EssEmb z₁) (h₂ : r.EssEmb z₂) : RCycle.Equiv z₁ z₂ := by
  obtain ⟨j₁, hj₁r, hj₁⟩ := h₁
  obtain ⟨j₂, hj₂r, hj₂⟩ := h₂
  have hχr := isReal_rotHomFamily (r := r) (E₁ := z₁.E) (E₂ := z₂.E) hj₁r hj₂r
  have h0 := Cycle.rotHomFamily_zero (r := r.toCycle) (z₁ := z₁.toCycle) (z₂ := z₂.toCycle)
    hj₁ j₂
  have h1 := Cycle.rotHomFamily_one (r := r.toCycle) (z₁ := z₁.toCycle) (z₂ := z₂.toCycle)
    j₁ hj₂
  have hχ := Equiv.of_homFamily (H := z₁.E.sum z₂.E) _ hχr h0 h1
    (isReal_directSum z₁.isReal fun _ => realConj_zero.symm)
    (isReal_directSum (fun _ => realConj_zero.symm) z₂.isReal)
  have e₁ : RCycle.Equiv z₁ (z₁.sum (zeroOn z₂.E)) := .zeroSummand z₁ z₂.E
  have e₂ : RCycle.Equiv z₂ (z₂.sum (zeroOn z₁.E)) := .zeroSummand z₂ z₁.E
  have e₃ : RCycle.Equiv ((zeroOn z₁.E).sum z₂) (z₂.sum (zeroOn z₁.E)) :=
    .of_iso (RIso.sumComm _ _)
  exact (e₁.trans hχ).trans (e₃.trans e₂.symm)

/-- The Real isomorphism of two nondegenerate Real cycles Real-essentially embedded in the same
Real cycle. -/
def isoOfEmb (hr : r.toCycle.Nondegenerate) (hr' : r'.toCycle.Nondegenerate)
    {j : EvenIsometry A r.E z.E} (hjr : j.IsReal) (hj : ∀ f, z.φ f = j.embCompacts (r.φ f))
    {j' : EvenIsometry A r'.E z.E} (hj'r : j'.IsReal)
    (hj' : ∀ f, z.φ f = j'.embCompacts (r'.φ f)) : r.RIso r' :=
  ⟨Cycle.isoOfEmb (z := z.toCycle) hr hr' hj hj', isReal_factorUnitary hjr hj'r
    ((Cycle.range_eq_support (z := z.toCycle) hr j hj).trans
      (Cycle.range_eq_support (z := z.toCycle) hr' j' hj').symm)⟩

theorem EssEmb.iso_of_nondegenerate (hr : r.toCycle.Nondegenerate)
    (hr' : r'.toCycle.Nondegenerate) (h : r.EssEmb z) (h' : r'.EssEmb z) : Nonempty (r.RIso r') :=
  let ⟨_, hjr, hj⟩ := h; let ⟨_, hj'r, hj'⟩ := h'; ⟨isoOfEmb hr hr' hjr hj hj'r hj'⟩

/-! ### Supports, restrictions and reductions -/

lemma realOp_op (z : RCycle A) (f : 𝒮) (e : z.E) :
    realOp (A := A) (z.toCycle.op f e) = z.toCycle.op (realConj f) (realOp (A := A) e) := by
  change _ = ((z.φ (realConj f) : 𝒦[A](z.E)) : 𝓛[A](z.E)) _
  rw [z.isReal f, coe_realConj_compacts, realConj_adjointable_apply,
    RealHilbertModule.realOp_realOp]

/-- The support of a Real cycle is `τ`-invariant. -/
lemma realOp_mem_support (z : RCycle A) (x : z.E) (hx : x ∈ z.toCycle.support.toSubmodule) :
    realOp (A := A) x ∈ z.toCycle.support.toSubmodule :=
  realOp_mem_closure_span (S := Set.range fun p : 𝒮 × z.E => z.toCycle.op p.1 p.2)
    (fun _ ⟨⟨f, e⟩, he⟩ => by
    rw [← he, realOp_op]
    exact Submodule.subset_span ⟨(realConj f, realOp (A := A) e), rfl⟩) hx

section Restrict

variable (z : RCycle A) (N : HilbertSubmodule A z.E)
  (hN : ∀ f e, z.toCycle.op f e ∈ N.toSubmodule)
  (hNτ : ∀ x ∈ N.toSubmodule, realOp (A := A) x ∈ N.toSubmodule)

/-- The submodule `N` as a bundled Real module. -/
def submoduleRGHilb : RGHilb A where
  toGHilb := GHilb.of N.toSubmodule
  instReal := RealHilbertModule.submodule N hNτ

lemma isReal_restrictHom :
    letI := RealHilbertModule.submodule N hNτ
    (z.toCycle.restrictHom N hN).IsReal := by
  let := RealHilbertModule.submodule N hNτ
  intro f
  apply N.incl.embCompacts_injective
  change N.incl.embCompacts (z.toCycle.restrictFun N hN (realConj f)) = _
  rw [z.toCycle.embCompacts_restrictFun, ← realConj_embCompacts (isReal_incl N hNτ),
    z.isReal f]
  exact congrArg realConj (z.toCycle.embCompacts_restrictFun N hN f).symm

/-- The **restriction** of a Real cycle to a `τ`-invariant closed graded submodule containing
the ranges of all `φ(f)`. -/
def restrict : RCycle A :=
  ⟨submoduleRGHilb z N hNτ, z.toCycle.restrictHom N hN, isReal_restrictHom z N hN hNτ⟩

@[simp] lemma toCycle_restrict : (z.restrict N hN hNτ).toCycle = z.toCycle.restrict N hN := rfl

lemma restrict_essEmb : (z.restrict N hN hNτ).EssEmb z :=
  ⟨N.incl, isReal_incl N hNτ, fun f => (z.toCycle.embCompacts_restrictFun N hN f).symm⟩

theorem restrict_equiv : RCycle.Equiv (z.restrict N hN hNτ) z :=
  (EssEmb.refl _).equiv (z.restrict_essEmb N hN hNτ)

end Restrict

/-- The **reduction** of a Real cycle: its restriction to the (`τ`-invariant) support. -/
def red (z : RCycle A) : RCycle A :=
  z.restrict z.toCycle.support z.toCycle.op_mem_support z.realOp_mem_support

@[simp] lemma toCycle_red (z : RCycle A) : z.red.toCycle = z.toCycle.red := rfl

lemma red_essEmb (z : RCycle A) : z.red.EssEmb z := z.restrict_essEmb _ _ _

theorem red_equiv (z : RCycle A) : RCycle.Equiv z.red z := z.restrict_equiv _ _ _

lemma red_nondegenerate (z : RCycle A) : z.red.toCycle.Nondegenerate :=
  z.toCycle.red_nondegenerate

end RCycle

end IndexTheory.Real
