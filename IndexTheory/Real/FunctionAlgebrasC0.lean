/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Suspension
public import IndexTheory.KTheory.FunctionAlgebrasC0

@[expose] public section

/-!
# The Real algebras `C₀(Y, A)`

Vault: `definitions/function_algebras.md` (Real version, item 3): `(τ f)(y) = τ_A (f y)`, with the
identity involution on `Y` (as in `statements/real_bott_periodicity.md`).

* `instRealStructureC0`, `realConj_C0_apply`;
* evaluations, `C0.map ψ` for Real `ψ`, pullbacks, `C0.restrictSub` / `C0.liftSub` are Real.
-/

open scoped ZeroAtInfty

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

variable {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
variable {A B : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [Grading B] [RealStructure B]

/-- The pointwise Real structure `(τ f)(y) = τ_A (f y)`, as a `ℂ`-linear map into the conjugate. -/
def c0ConjHom : C₀(Y, A) →⋆ᵍ Conj C₀(Y, A) where
  toFun f := toConj
    { toFun := fun y => realConj (f y)
      continuous_toFun := continuous_realConj.comp f.continuous
      zero_at_infty' := by
        have h := (continuous_realConj.tendsto (0 : A)).comp
          (ZeroAtInftyContinuousMapClass.zero_at_infty f)
        rwa [realConj_zero] at h }
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun y => realConj_smul c (f y)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => realConj_zero
  map_add' f g := ZeroAtInftyContinuousMap.ext fun y => realConj_add (f y) (g y)
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun y => realConj_mul (f y) (g y)
  map_star' f := ZeroAtInftyContinuousMap.ext fun y => realConj_star (f y)
  map_grading' f := ZeroAtInftyContinuousMap.ext fun y => realConj_grading (f y)

/-- The Real structure of `C₀(Y, A)` (pointwise; identity involution on `Y`). -/
instance instRealStructureC0 : RealStructure C₀(Y, A) where
  conjHom := c0ConjHom
  conjHom_conjHom f := ZeroAtInftyContinuousMap.ext fun y => realConj_realConj (f y)

@[simp] lemma realConj_C0_apply (f : C₀(Y, A)) (y : Y) : realConj f y = realConj (f y) := rfl

lemma isReal_C0ev (y : Y) : (C0.ev A y).IsReal := fun _ => rfl

instance isRealHom_C0ev (y : Y) : (C0.ev A y).IsRealHom := ⟨isReal_C0ev y⟩

lemma isReal_C0map {ψ : A →⋆ᵍ B} (hψ : ψ.IsReal) : (C0.map (Y := Y) ψ).IsReal := fun f =>
  ZeroAtInftyContinuousMap.ext fun y => hψ (f y)

variable (Y) in
/-- `C₀(Y, ψ) : C₀(Y, A) → C₀(Y, B)` for a Real `ψ`, as a Real homomorphism. -/
def RGradedHom.C0map (ψ : A →⋆ᵍʳ B) : C₀(Y, A) →⋆ᵍʳ C₀(Y, B) :=
  ⟨C0.map ψ.toGradedHom, isReal_C0map ψ.isReal⟩

@[simp] lemma RGradedHom.toGradedHom_C0map (ψ : A →⋆ᵍʳ B) :
    (RGradedHom.C0map Y ψ).toGradedHom = C0.map ψ.toGradedHom := rfl

lemma isReal_C0pullback (g : CocompactMap Y' Y) : (C0.pullback A g).IsReal := fun _ => rfl

lemma isReal_C0pullbackHomeomorph (g : Y' ≃ₜ Y) : (C0.pullbackHomeomorph A g).IsReal :=
  fun _ => rfl

/-- A family `Ψ : A' → C₀(Y, X)` with values in a Real-invariant subalgebra `S` gives a Real
`C0.liftSub Ψ` if `Ψ` is Real. -/
lemma isReal_C0liftSub {X A' : Type*} [NonUnitalCStarAlgebra X] [Grading X] [RealStructure X]
    [NonUnitalCStarAlgebra A'] [Grading A'] [RealStructure A'] {S : GradedSubalgebra X}
    [S.RealInvariant] {Ψ : A' →⋆ᵍ C₀(Y, X)} (hΨ : ∀ a y, Ψ a y ∈ S) (hr : Ψ.IsReal) :
    (C0.liftSub S Ψ hΨ).IsReal := fun a =>
  ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.incl_injective <|
    show Ψ (realConj a) y = realConj (Ψ a y) from congrArg (· y) (hr a)

/-- Vault `graded_sum_with_a_projection` (Real version): for an even self-adjoint projection `P`
with `τ(P) = P`, the homomorphism `ε_P(f) = f(0) P` is Real. -/
theorem isReal_projHom {P : A} (hPs : star P = P) (hPP : P * P = P) (hPe : IsEven P)
    (hPr : realConj P = P) : (projHom P hPs hPP hPe).IsReal := fun f => by
  rw [projHom_apply, projHom_apply, realConj_smul, hPr, realConj_spectral,
    SpectralAlgebra.star_apply]
  rfl

end IndexTheory.Real
