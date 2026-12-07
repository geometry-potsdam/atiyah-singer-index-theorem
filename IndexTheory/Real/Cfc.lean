/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Conj
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

@[expose] public section

/-!
# Real structures and the continuous functional calculus

Vault: `statements/real_structures_are_isometric.md` and the uses of `τ(f(a)) = f̄(τ a)` in the
Real versions of `cayley_correspondence`, `spectral_homomorphism_path_lifting` and
`graded_kasparov_stabilization`.

* `Conj.quasispectrum_eq`: the quasispectrum of `x` in the conjugate `Conj X` is the complex
  conjugate of the quasispectrum of `ofConj x` in `X`.
* `Conj.ofConj_cfcₙ`: `cfcₙ f x` computed in `Conj X` is `cfcₙ (z ↦ conj f(conj z))` computed in
  `X`. The proof is the uniqueness of the functional calculus in `Conj X`, applied to
  `g ↦ cfcₙ (conj ∘ g ∘ conj)`.
* `realConj_cfcₙ`: for a Real structure, `τ(f(a)) = f̄(τ a)` with `f̄(z) = conj f(conj z)`, from
  `ofConj_cfcₙ` and the naturality of `cfcₙ` under the `ℂ`-linear `τ : A → Conj A`.
-/

open scoped ContinuousMapZero NonUnitalContinuousFunctionalCalculus ComplexConjugate

noncomputable section

namespace IndexTheory.Real

namespace Conj

variable {X : Type*} [NonUnitalCStarAlgebra X]

lemma isQuasiregular_iff {x : Conj X} : IsQuasiregular x ↔ IsQuasiregular (ofConj x) := Iff.rfl

lemma quasispectrum_eq (x : Conj X) :
    quasispectrum ℂ x = star ⁻¹' quasispectrum ℂ (ofConj x) := by
  ext r
  simp only [Set.mem_preimage]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [quasispectrum.zero_mem]
  · have hr' : star r ≠ 0 := by simpa using hr
    have h1 := quasispectrum.units_mem_iff (R := ℂ) (Units.mk0 r hr) x
    have h2 := quasispectrum.units_mem_iff (R := ℂ) (Units.mk0 (star r) hr') (ofConj x)
    simp only [Units.val_mk0] at h1 h2
    rw [h1, h2, isQuasiregular_iff]
    have : ofConj (-((Units.mk0 r hr)⁻¹ • x)) = -((Units.mk0 (star r) hr')⁻¹ • ofConj x) := by
      simp [Units.smul_def, ofConj_smul]
    rw [this]

lemma isStarNormal_iff {x : Conj X} : IsStarNormal x ↔ IsStarNormal (ofConj x) := Iff.rfl

lemma star_mem_quasispectrum {x : Conj X} {z : ℂ} (hz : z ∈ quasispectrum ℂ (ofConj x)) :
    star z ∈ quasispectrum ℂ x := by
  rw [quasispectrum_eq]; simpa using hz

/-- `g ↦ star ∘ g ∘ star`, from functions on `σ(x)` to functions on `σ(ofConj x) = star σ(x)`. -/
def conjFun (x : Conj X) (g : C(quasispectrum ℂ x, ℂ)₀) :
    C(quasispectrum ℂ (ofConj x), ℂ)₀ :=
  ⟨⟨fun z => star (g ⟨star z.1, star_mem_quasispectrum z.2⟩), by fun_prop⟩, by
    change star (g ⟨star 0, _⟩) = 0
    have : (⟨star 0, star_mem_quasispectrum (quasispectrum.zero_mem ℂ (ofConj x))⟩ :
      quasispectrum ℂ x) = 0 := Subtype.ext (star_zero _)
    rw [this, map_zero, star_zero]⟩

@[simp] lemma conjFun_apply (x : Conj X) (g : C(quasispectrum ℂ x, ℂ)₀)
    (z : quasispectrum ℂ (ofConj x)) :
    conjFun x g z = star (g ⟨star z.1, star_mem_quasispectrum z.2⟩) := rfl

lemma continuous_conjFun (x : Conj X) : Continuous (conjFun x) := by
  refine ContinuousMapZero.isEmbedding_toContinuousMap.continuous_iff.2 ?_
  let σ : C(quasispectrum ℂ (ofConj x), quasispectrum ℂ x) :=
    ⟨fun z => ⟨star z.1, star_mem_quasispectrum z.2⟩, by fun_prop⟩
  exact (ContinuousMap.continuous_postcomp ⟨star, continuous_star⟩).comp
    ((ContinuousMap.continuous_precomp σ).comp
      ContinuousMapZero.isEmbedding_toContinuousMap.continuous)

def cfcConjHom (x : Conj X) (hx : IsStarNormal x) :
    C(quasispectrum ℂ x, ℂ)₀ →⋆ₙₐ[ℂ] Conj X where
  toFun g := toConj (cfcₙHom (isStarNormal_iff.1 hx) (conjFun x g))
  map_smul' c g := by
    apply ofConj_injective
    have : conjFun x (c • g) = conj c • conjFun x g := by ext z; simp
    simp [this]
  map_zero' := by
    apply ofConj_injective
    have : conjFun x 0 = 0 := by ext z; simp
    simp [this]
  map_add' g h := by
    apply ofConj_injective
    have : conjFun x (g + h) = conjFun x g + conjFun x h := by ext z; simp
    simp [this]
  map_mul' g h := by
    apply ofConj_injective
    have : conjFun x (g * h) = conjFun x g * conjFun x h := by ext z; simp
    simp [this]
  map_star' g := by
    apply ofConj_injective
    have : conjFun x (star g) = star (conjFun x g) := by ext z; simp
    change cfcₙHom _ (conjFun x (star g)) = star (cfcₙHom _ (conjFun x g))
    rw [this, map_star]

theorem ofConj_cfcₙ (f : ℂ → ℂ) (x : Conj X) (hf : ContinuousOn f (quasispectrum ℂ x))
    (hf0 : f 0 = 0) (hx : IsStarNormal x) :
    ofConj (cfcₙ f x) = cfcₙ (fun z => star (f (star z))) (ofConj x) := by
  have hx' : IsStarNormal (ofConj x) := hx
  have key := cfcₙHom_eq_of_continuous_of_map_id hx (cfcConjHom x hx) ?_ ?_
  · rw [cfcₙ_apply f x (ha := hx), key]
    have hf' : ContinuousOn (fun z => star (f (star z))) (quasispectrum ℂ (ofConj x)) :=
      continuous_star.comp_continuousOn (hf.comp continuous_star.continuousOn
        fun z hz => star_mem_quasispectrum hz)
    rw [cfcₙ_apply (fun z => star (f (star z))) (ofConj x) (ha := hx') (hf := hf')
      (hf0 := by simp [hf0])]
    rfl
  · exact continuous_toConj.comp ((cfcₙHom_continuous hx').comp (continuous_conjFun x))
  · apply ofConj_injective
    change cfcₙHom hx' (conjFun x (.id _)) = ofConj x
    have : conjFun x (.id _) = .id _ := by ext z; simp
    rw [this, cfcₙHom_id]

end Conj

open Conj HilbertModules

/-- `τ(f(a)) = f̄(τ a)` for normal `a`, with `f̄(z) = conj f(conj z)`. -/
theorem realConj_cfcₙ {A : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
    (f : ℂ → ℂ) (a : A) (hf : ContinuousOn f (quasispectrum ℂ a)) (hf0 : f 0 = 0)
    (ha : IsStarNormal a) :
    realConj (cfcₙ f a) = cfcₙ (fun z => star (f (star z))) (realConj a) := by
  let τ : A →⋆ₙₐ[ℂ] Conj A := (RealStructure.conjHom (A := A)).toNonUnitalStarAlgHom
  have hτa : IsStarNormal (τ a) := ha.map τ
  have h := τ.map_cfcₙ f a hf hf0 continuous_conjHom ha hτa
  change ofConj (τ (cfcₙ f a)) = _
  rw [h, ofConj_cfcₙ f (τ a) (hf.mono (NonUnitalAlgHom.quasispectrum_apply_subset τ a)) hf0 hτa]
  rfl

end IndexTheory.Real
