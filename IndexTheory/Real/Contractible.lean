/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Suspension
public import IndexTheory.KTheory.Contractible
public import IndexTheory.KTheory.HalfExactness

@[expose] public section

/-!
# Real homotopies, contractible Real algebras, and `0_* = 0` on `KR`

Vault: `statements/k_theory_of_contractible_algebras.md`,
`statements/functoriality_and_homotopy_invariance.md` (Real versions).

* `GradedHom.Homotopy.IsReal h`: every stage `ψ_r` is Real. `RealHomotopic ψ₀ ψ₁`: there is such a
  homotopy; `KR.map_eq_of_realHomotopic`.
* `RealContractible A`: `id_A` is Real-homotopic to `0`. The cone is Real-contractible (its plain
  contraction `Cone.contraction` is Real), suspensions of Real-contractible algebras are, and
  `KR(A) = 0` for Real-contractible `A`.
* `KR.map_zero`: the zero homomorphism induces `0`, as for `K`.
* `ShortExact.isReal_kernelLift`: for Real `ι`, the inverse `ker π → J` of `ι` is Real.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

universe u

/-! ### Real homotopies -/

section Homotopy

variable {A B : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [Grading B] [RealStructure B]

/-- A homotopy **through Real homomorphisms**. -/
def _root_.IndexTheory.HilbertModules.GradedHom.Homotopy.IsReal {ψ₀ ψ₁ : A →⋆ᵍ B}
    (h : GradedHom.Homotopy ψ₀ ψ₁) : Prop :=
  ∀ r, (h.toFun r).IsReal

/-- `ψ₀` and `ψ₁` are homotopic through Real homomorphisms. -/
def RealHomotopic (ψ₀ ψ₁ : A →⋆ᵍ B) : Prop := ∃ h : GradedHom.Homotopy ψ₀ ψ₁, h.IsReal

end Homotopy

section Suspension

variable {A B : Type u} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [Grading B] [RealStructure B]

lemma _root_.IndexTheory.HilbertModules.GradedHom.Homotopy.IsReal.suspension {ψ₀ ψ₁ : A →⋆ᵍ B}
    {h : GradedHom.Homotopy ψ₀ ψ₁} (hr : h.IsReal) : h.suspension.IsReal := fun r f =>
  Suspension.ext fun t => hr r (f t)

lemma RealHomotopic.suspension {ψ₀ ψ₁ : A →⋆ᵍ B} (h : RealHomotopic ψ₀ ψ₁) :
    RealHomotopic (Suspension.map ψ₀) (Suspension.map ψ₁) :=
  h.elim fun h hr => ⟨h.suspension, hr.suspension⟩

variable (A) in
/-- `A` is **Real-contractible** if `id_A` is homotopic to `0` through Real homomorphisms. -/
def RealContractible : Prop := RealHomotopic (GradedHom.id A) 0

lemma isReal_coneContraction : (Cone.contraction A).IsReal := fun _ _ =>
  Cone.ext fun _ => rfl

/-- The cone is Real-contractible. -/
theorem Cone.realContractible : RealContractible (Cone A) :=
  ⟨Cone.contraction A, isReal_coneContraction⟩

/-- The suspension of a Real-contractible algebra is Real-contractible. -/
theorem RealContractible.suspension (h : RealContractible A) :
    RealContractible (Suspension A) :=
  RealHomotopic.suspension h

end Suspension

/-! ### Consequences for `KR` -/

variable {J A B : Type u}
  [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J] [Grading J] [RealStructure J]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B] [RealStructure B]

/-- A Real cycle with `φ = 0` is the zero cycle on its module. -/
lemma RCycle.eq_zeroOn_of_φ_eq_zero {x : RCycle B} (h : x.φ = 0) : x = RCycle.zeroOn x.E := by
  obtain ⟨E, φ, hr⟩ := x
  change φ = 0 at h
  subst h
  rfl

namespace KR

/-- Real-homotopic Real homomorphisms induce the same map on `KR`. -/
theorem map_eq_of_realHomotopic {ψ₀ ψ₁ : A →⋆ᵍʳ B}
    (h : RealHomotopic ψ₀.toGradedHom ψ₁.toGradedHom) : map ψ₀ = map ψ₁ :=
  h.elim fun h hr => map_eq_of_homotopic h hr

/-- The zero homomorphism induces the zero map: `E ⊗_0 B` is the zero module. -/
@[simp] theorem map_zero : map (0 : A →⋆ᵍʳ B) = 0 := by
  refine AddMonoidHom.ext fun a => ?_
  induction a using KR.ind with | h x => ?_
  have hsub : ∀ u : (x.pushforward (0 : A →⋆ᵍ B)).E, u = 0 :=
    InteriorTensor.eq_zero_of_apply_eq_zero _ (fun a => by
      change leftMulHom ((0 : A →⋆ᵍ B) a) = 0
      rw [GradedHom.zero_apply, _root_.map_zero])
  have hφ : (x.pushforward (0 : A →⋆ᵍ B)).φ = 0 :=
    GradedHom.ext fun f => Subtype.ext (Adjointable.ext fun e => (hsub _).trans (hsub _).symm)
  change mk (x.pushforward (0 : A →⋆ᵍ B)) = 0
  rw [RCycle.eq_zeroOn_of_φ_eq_zero hφ]
  exact mk_eq_mk.2 (RCycle.Equiv.zeroOn_zero _)

/-- `KR(A) = 0` for Real-contractible `A`. -/
theorem eq_zero_of_realContractible (h : RealContractible A) (x : KR A) : x = 0 := by
  have := congrArg (fun f => f x) (map_eq_of_realHomotopic (ψ₀ := RGradedHom.id A) (ψ₁ := 0) h)
  simpa using this

end KR

/-! ### The kernel of a Real surjection -/

lemma ShortExact.isReal_kernelLift {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} [π.IsRealHom] (h : ShortExact ι π)
    (hι : ι.IsReal) : h.kernelLift.IsReal := fun y => h.injective <| by
  rw [hι]
  change ι (h.kernelPreimage (realConj y)) = realConj (ι (h.kernelPreimage y))
  rw [h.apply_kernelPreimage, h.apply_kernelPreimage]
  rfl

/-- The lift `ker π → J` of a short exact sequence with Real `ι`, as a Real homomorphism. -/
def _root_.IndexTheory.KTheory.ShortExact.rkernelLift {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} [π.IsRealHom]
    (h : ShortExact ι π) (hι : ι.IsReal) : Kernel π →⋆ᵍʳ J :=
  ⟨h.kernelLift, ShortExact.isReal_kernelLift h hι⟩

end IndexTheory.Real
