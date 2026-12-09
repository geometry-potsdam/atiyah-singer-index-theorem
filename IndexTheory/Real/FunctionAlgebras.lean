/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Conj
public import IndexTheory.KTheory.FunctionAlgebras

@[expose] public section

/-!
# Real structures on the function algebras `𝒮` and `A[0,1]`

Vault: `definitions/graded_spectral_algebra.md`, `definitions/function_algebras.md` (Real
versions).

* `𝒮 = C₀(ℝ)` with `τ_𝒮(f) = f̄`. Pointwise conjugation is the involution `star` of `C₀(ℝ, ℂ)`,
  which is multiplicative because `𝒮` is commutative.
* `A[0,1] = C([0,1], A)` with `(τ f)(t) = τ_A (f t)` (the identity involution on `[0,1]`); the
  evaluations `ev_t` are Real (`GradedHom.IsRealHom` instances).
-/

open scoped ZeroAtInfty ComplexConjugate

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

/-! ### `𝒮` -/

/-- `τ_𝒮 f = f̄` as a `ℂ`-linear map `𝒮 → Conj 𝒮`. -/
def spectralConjHom : 𝒮 →⋆ᵍ Conj 𝒮 where
  toFun f := toConj (star f)
  map_smul' c f := ofConj_injective (star_smul c f)
  map_zero' := ofConj_injective (star_zero _)
  map_add' f g := ofConj_injective (star_add f g)
  map_mul' f g := ofConj_injective <| by
    change (star ((show C₀(ℝ, ℂ) from f) * (show C₀(ℝ, ℂ) from g)) : C₀(ℝ, ℂ)) =
      star (show C₀(ℝ, ℂ) from f) * star (show C₀(ℝ, ℂ) from g)
    ext x
    exact map_mul (starRingEnd ℂ) ((show C₀(ℝ, ℂ) from f) x) ((show C₀(ℝ, ℂ) from g) x)
  map_star' _ := rfl
  map_grading' f := ofConj_injective (map_star SpectralAlgebra.reflection f).symm

/-- The Real structure of `𝒮` (vault `graded_spectral_algebra`): `τ_𝒮(f) = f̄`. -/
instance instRealStructureSpectral : RealStructure 𝒮 where
  conjHom := spectralConjHom
  conjHom_conjHom f := star_star f

lemma realConj_spectral (f : 𝒮) : realConj f = star f := rfl

/-! ### `A[0,1]` -/

section Interval

variable {A : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]

/-- The pointwise Real structure `(τ f)(t) = τ_A (f t)` as a `ℂ`-linear map into the conjugate. -/
def intervalConjHom : C(unitInterval, A) →⋆ᵍ Conj C(unitInterval, A) where
  toFun f := toConj ⟨fun t => realConj (f t), continuous_realConj.comp f.continuous⟩
  map_smul' c f := ContinuousMap.ext fun t => realConj_smul c (f t)
  map_zero' := ContinuousMap.ext fun _ => realConj_zero
  map_add' f g := ContinuousMap.ext fun t => realConj_add (f t) (g t)
  map_mul' f g := ContinuousMap.ext fun t => realConj_mul (f t) (g t)
  map_star' f := ContinuousMap.ext fun t => realConj_star (f t)
  map_grading' f := ContinuousMap.ext fun t => realConj_grading (f t)

/-- The Real structure of `A[0,1]` (vault `function_algebras`, item 3, with the identity
involution on `[0,1]`). -/
instance instRealStructureInterval : RealStructure C(unitInterval, A) where
  conjHom := intervalConjHom
  conjHom_conjHom f := ContinuousMap.ext fun t => realConj_realConj (f t)

@[simp] lemma realConj_interval_apply (f : C(unitInterval, A)) (t : unitInterval) :
    realConj f t = realConj (f t) := rfl

/-- The evaluations `ev_t : A[0,1] → A` are Real. -/
lemma isReal_ev (t : unitInterval) : (ev (A := A) t).IsReal := fun _ => rfl

instance isRealHom_ev (t : unitInterval) : (ev (A := A) t).IsRealHom := ⟨isReal_ev t⟩

end Interval

end IndexTheory.Real
