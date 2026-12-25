/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.QuasiCayley
public import IndexTheory.CStarAlgebra.AsymptoticAlgebra

@[expose] public section

/-!
# The Real asymptotic algebra

Vault: `definitions/asymptotic_algebra.md` (Real version: pointwise conjugation on bounded
paths, passed to the quotient).

* `C_b(T, D)` with `(τ f)(t) = τ_D(f t)`, and `𝔄 D` with the induced Real structure. Both are
  obtained from the plain constructions: `C_b(T, Conj D)` and `Conj (C_b(T, D))` are the same type
  with the same operations (`conjPathHom`), and likewise `𝔄 (Conj D)` and `Conj (𝔄 D)`
  (`conjAsympHom`); so `τ = (identification) ∘ (pointwise τ_D)`.
* The quotient map, evaluations, `BoundedPath.map ψ`, `AsymptoticAlgebra.map ψ` (for Real `ψ`),
  `BoundedPath.ofHomFamily` and `AsymptoticAlgebra.ofHomFamily` (for Real families) are Real.
-/

open scoped BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj Filter

/-! ### Bounded paths -/

section BoundedPath

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]
  [NonUnitalCStarAlgebra D'] [Grading D'] [RealStructure D']

/-- `C_b(T, Conj D)` is `Conj (C_b(T, D))`. -/
def conjPathHom : (Ray →ᵇ Conj D) →⋆ᵍ Conj (Ray →ᵇ D) where
  toFun f := toConj (show Ray →ᵇ D from f)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

/-- The pointwise Real structure of `C_b(T, D)`. -/
instance instRealStructureBoundedPath : RealStructure (Ray →ᵇ D) :=
  RealStructure.ofHom (conjPathHom.comp (BoundedPath.map RealStructure.conjHom))
    (GradedHom.ext fun f => BoundedContinuousFunction.ext fun t => realConj_realConj (f t))

@[simp] lemma realConj_boundedPath_apply (f : Ray →ᵇ D) (t : Ray) :
    realConj f t = realConj (f t) := rfl

lemma isReal_boundedPathEval (t : Ray) : (BoundedPath.eval (D := D) t).IsReal := fun _ => rfl

instance isRealHom_boundedPathEval (t : Ray) : (BoundedPath.eval (D := D) t).IsRealHom :=
  ⟨isReal_boundedPathEval t⟩

lemma isReal_boundedPathMap {ρ : D →⋆ᵍ D'} (hρ : ρ.IsReal) : (BoundedPath.map ρ).IsReal :=
  fun f => BoundedContinuousFunction.ext fun t => hρ (f t)

end BoundedPath

/-! ### The asymptotic algebra -/

section Asymptotic

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]
  [NonUnitalCStarAlgebra D'] [Grading D'] [RealStructure D']

/-- `𝔄 (Conj D)` is `Conj (𝔄 D)`. -/
def conjAsympHom : 𝔄 (Conj D) →⋆ᵍ Conj (𝔄 D) where
  toFun x := toConj (show 𝔄 D from x)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

/-- The Real structure of `𝔄 D`: `τ[t ↦ d_t] = [t ↦ τ_D d_t]`. -/
instance instRealStructureAsymptotic : RealStructure (𝔄 D) :=
  RealStructure.ofHom (conjAsympHom.comp (AsymptoticAlgebra.map RealStructure.conjHom))
    (GradedHom.ext fun x => by
      obtain ⟨f, rfl⟩ := AsymptoticAlgebra.mk_surjective x
      exact congrArg (AsymptoticAlgebra.mk D)
        (BoundedContinuousFunction.ext fun t => realConj_realConj (f t)))

/-- The quotient map `C_b(T, D) → 𝔄 D` is Real. -/
lemma isReal_asymptoticMk : (AsymptoticAlgebra.mk D).IsReal := fun _ => rfl

instance isRealHom_asymptoticMk : (AsymptoticAlgebra.mk D).IsRealHom :=
  ⟨isReal_asymptoticMk⟩

lemma realConj_asymptoticMk (f : Ray →ᵇ D) :
    realConj (AsymptoticAlgebra.mk D f) = AsymptoticAlgebra.mk D (realConj f) := rfl

lemma isReal_asymptoticMap {ρ : D →⋆ᵍ D'} (hρ : ρ.IsReal) : (AsymptoticAlgebra.map ρ).IsReal :=
  fun x => by
    obtain ⟨f, rfl⟩ := AsymptoticAlgebra.mk_surjective x
    rw [realConj_asymptoticMk, AsymptoticAlgebra.map_mk, AsymptoticAlgebra.map_mk,
      realConj_asymptoticMk, isReal_boundedPathMap hρ]

variable {A : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]

lemma isReal_boundedPathOfHomFamily {χ : Ray → A →⋆ᵍ D} (hχ : ∀ a, Continuous fun t => χ t a)
    (hr : ∀ t, (χ t).IsReal) : (BoundedPath.ofHomFamily χ hχ).IsReal := fun a =>
  BoundedContinuousFunction.ext fun t => hr t a

lemma isReal_asymptoticOfHomFamily {χ : Ray → A →⋆ᵍ D} (hχ : ∀ a, Continuous fun t => χ t a)
    (hr : ∀ t, (χ t).IsReal) : (AsymptoticAlgebra.ofHomFamily χ hχ).IsReal :=
  isReal_asymptoticMk.comp (isReal_boundedPathOfHomFamily hχ hr)

lemma isReal_asymptoticConst : (AsymptoticAlgebra.const D).IsReal :=
  isReal_asymptoticOfHomFamily _ fun _ => GradedHom.isReal_id

end Asymptotic

end IndexTheory.Real
