/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.StandardModule
public import IndexTheory.KTheory.EssentialEmbedding
public import IndexTheory.KTheory.Functoriality
public import IndexTheory.KTheory.HomFamilyOps
public import IndexTheory.KTheory.IdealModules
public import IndexTheory.KTheory.LiftFamily
public import IndexTheory.KTheory.ShortExact
public import IndexTheory.KTheory.StandardPath

@[expose] public section

/-!
# Classes killed by a surjection come from its kernel

Vault: `statements/half_exactness_of_spectral_k_theory.md` (Steps 2–4 of its proof).

For a surjective graded ⋆-homomorphism `π : A → B`, every class `x ∈ K(A)` with `π_* x = 0`
lies in the image of `K(ker π) → K(A)` (`K.exists_kernel_of_map_eq_zero`).

The proof does not pass through the standard form theorem. The hypothesis `π_* x = 0` is a
finite chain of isomorphism and concordance moves from `π_*(E, φ)` to `(0, 0)`, and the chain
is lifted one move at a time. Say that a cycle `y` over `B` is *liftable* if there are a cycle
`x' ∼ x` over `A` and a nondegenerate cycle `r` over `B` essentially embedded both in `π_* x'`
and in `y` (`Liftable`). Then:

* `π_* x` is liftable (take the reduction of `π_* x`);
* liftability is invariant under isomorphism moves, trivially;
* liftability is invariant under concordance moves (`liftable_of_standard_path`): a concordance
  is replaced by a path of homomorphisms on the standard module `Ĥ_B`
  (`Concordance.exists_standard_path`, by Kasparov stabilization of its support), the given
  lift is rotated into `(E' ⊗ B) ⊕ Ĥ_B`, and the resulting path is lifted to
  `E' ⊕ Ĥ_A` (`exists_lift_homFamily`, by path lifting of homomorphisms out of `𝒮`);
* if `(0, 0)` is liftable, then `x' ∼ x` satisfies `φ' ⊗ 1 = 0`, and such a cycle comes from
  the ideal `ker π` (`exists_kernel_of_pushforward_op_eq_zero`).

Plain version only.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {A B : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-! ### Liftable cycles -/

/-- A cycle `y` over `B` is **liftable** (relative to `π` and the cycle `x` over `A`) if there
are a cycle `x' ∼ x` over `A` and a nondegenerate cycle `r` over `B` which is essentially
embedded both in `π_* x'` and in `y`. -/
def Liftable (π : A →⋆ᵍ B) (x : Cycle A) (y : Cycle B) : Prop :=
  ∃ (x' : Cycle A) (r : Cycle B), Cycle.Equiv x' x ∧ r.Nondegenerate ∧
    r.EssEmb (x'.pushforward π) ∧ r.EssEmb y

variable {π : A →⋆ᵍ B} {x : Cycle A} {y y' : Cycle B}

lemma liftable_pushforward (π : A →⋆ᵍ B) (x : Cycle A) : Liftable π x (x.pushforward π) :=
  ⟨x, (x.pushforward π).red, .refl x, Cycle.red_nondegenerate _, Cycle.red_essEmb _,
    Cycle.red_essEmb _⟩

lemma Liftable.of_iso (h : Liftable π x y) (i : y.Iso y') : Liftable π x y' := by
  obtain ⟨x', r, hx', hr, h1, h2⟩ := h
  exact ⟨x', r, hx', hr, h1, h2.trans i.essEmb⟩

/-- Liftability is transported along a path of homomorphisms on the standard module. -/
lemma liftable_of_standard_path (hπ : Function.Surjective π)
    (χ : HomFamily 𝒮 B (StandardModule B)) (r₀ r₁ : Cycle B) (hr₀ : r₀.Nondegenerate)
    (hr₁ : r₁.Nondegenerate) (h₀ : r₀.EssEmb y)
    (h₀' : r₀.EssEmb ⟨GHilb.of (StandardModule B), χ.toFun 0⟩) (h₁ : r₁.EssEmb y')
    (h₁' : r₁.EssEmb ⟨GHilb.of (StandardModule B), χ.toFun 1⟩) (h : Liftable π x y) :
    Liftable π x y' := by
  obtain ⟨x', r, hx', hr, h1, h2⟩ := h
  -- the given core `r` is isomorphic to `r₀`, hence essentially embedded in `(Ĥ_B, χ₀)`
  obtain ⟨i⟩ := Cycle.EssEmb.iso_of_nondegenerate hr hr₀ h2 h₀
  have h3 : r.EssEmb ⟨GHilb.of (StandardModule B), χ.toFun 0⟩ := i.essEmb.trans h₀'
  -- rotate `(φ' ⊗ 1) ⊕ 0` to `0 ⊕ χ₀`, then follow `0 ⊕ χ_s`
  obtain ⟨χ₁, h10, h11⟩ := h1.exists_homFamily h3
  obtain ⟨x'', hx'', ⟨i''⟩⟩ := exists_lift_homFamily π hπ x'
    (χ₁.trans (χ.zeroDirectSum _) h11) ((HomFamily.trans_zero _ _ _).trans h10)
  have h4 : r₁.EssEmb ⟨(x'.pushforward π).E.sum (GHilb.of (StandardModule B)),
      (χ₁.trans (χ.zeroDirectSum _) h11).toFun 1⟩ :=
    (congrArg (fun φ : 𝒮 →⋆ᵍ 𝒦[B]((x'.pushforward π).E ⊕[B] StandardModule B) =>
      r₁.EssEmb ⟨(x'.pushforward π).E.sum (GHilb.of (StandardModule B)), φ⟩)
      (HomFamily.trans_one χ₁ (χ.zeroDirectSum _) h11)).mpr
      (h₁'.trans (Cycle.essEmb_zero_directSum _ _))
  exact ⟨x'', r₁, hx''.trans hx', hr₁, h4.trans i''.symm.essEmb, h₁⟩

lemma liftable_iff_of_move (hπ : Function.Surjective π) (h : Cycle.Move y y') :
    Liftable π x y ↔ Liftable π x y' := by
  cases h with
  | iso i =>
    obtain ⟨i⟩ := i
    exact ⟨fun h => h.of_iso i, fun h => h.of_iso i.symm⟩
  | concordance c =>
    obtain ⟨χ, r₀, r₁, hr₀, hr₁, h₀, h₀', h₁, h₁'⟩ := c.exists_standard_path
    refine ⟨liftable_of_standard_path hπ χ r₀ r₁ hr₀ hr₁ h₀ h₀' h₁ h₁',
      liftable_of_standard_path hπ χ.symm r₁ r₀ hr₁ hr₀ h₁ ?_ h₀ ?_⟩
    · rw [HomFamily.symm_zero]; exact h₁'
    · rw [HomFamily.symm_one]; exact h₀'

lemma liftable_iff_of_equiv (hπ : Function.Surjective π) (h : Cycle.Equiv y y') :
    Liftable π x y ↔ Liftable π x y' :=
  Cycle.Equiv.le_of_equivalence (r := fun y y' => Liftable π x y ↔ Liftable π x y')
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    (fun _ _ h => liftable_iff_of_move hπ h) h

/-- A cycle essentially embedded in the zero cycle has zero operators. -/
lemma Cycle.op_eq_zero_of_essEmb_zero {r : Cycle B} (h : r.EssEmb (Cycle.zero B)) (f : 𝒮) :
    r.φ f = 0 := by
  obtain ⟨j, -⟩ := h
  have hzero : ∀ e : r.E, e = 0 := fun e => by
    rw [← norm_eq_zero, ← j.norm_map]
    exact norm_eq_zero.2 (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  exact Subtype.ext (Adjointable.ext fun e => (hzero _).trans (hzero _).symm)

/-! ### The theorem -/

namespace K

/-- Vault `half_exactness_of_spectral_k_theory_proof`, Steps 2–4: for a surjective graded
⋆-homomorphism `π : A → B`, every class in `K(A)` killed by `π_*` comes from the ideal
`ker π`. -/
theorem exists_kernel_of_map_eq_zero (π : A →⋆ᵍ B) (hπ : Function.Surjective π) (x : K A)
    (hx : map π x = 0) : ∃ y : K (Kernel π), map (Kernel.incl π) y = x := by
  induction x using K.ind with | h x => ?_
  have hE : Cycle.Equiv (x.pushforward π) (Cycle.zero B) := mk_eq_mk.1 hx
  obtain ⟨x', r, hx', -, h1, h2⟩ :=
    (liftable_iff_of_equiv hπ hE).1 (liftable_pushforward π x)
  obtain ⟨j, hj⟩ := h1
  have h0 : ∀ f, (x'.pushforward π).op f = 0 := fun f => by
    change ((x'.pushforward π).φ f : 𝓛[B]((x'.pushforward π).E)) = 0
    rw [hj, Cycle.op_eq_zero_of_essEmb_zero h2, map_zero]
    rfl
  obtain ⟨w, hw⟩ := exists_kernel_of_pushforward_op_eq_zero π x' h0
  exact ⟨w, hw.trans (mk_eq_mk.2 hx')⟩

end K

end IndexTheory.KTheory

end
