/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.ComultiplicationLaws
public import IndexTheory.CStarAlgebra.ZeroAtInfty

@[expose] public section

/-!
# Graded sums of families

Vault: `statements/graded_sums_of_families.md`, `statements/graded_sum_with_a_projection.md`.

## Graded sums

* `gradedSum_comp`: naturality `ρ ∘ (φ ⋆ ψ) = (ρ ∘ φ) ⋆ (ρ ∘ ψ)` (vault `graded_sum_properties`,
  item 1);
* `Cb.ofHomFamily`, `C0.ofHomFamily`: the graded ⋆-homomorphisms `f ↦ (t ↦ φ_t(f))` of pointwise
  continuous families (into `C₀` when the family vanishes at infinity), their graded commutation
  and the formula `(Φ ⋆ Ψ)(f)(t) = (φ_t ⋆ ψ_t)(f)` (vault `graded_sums_of_families`);
  conversely `C0.evFamily Ψ x = ev_x ∘ Ψ` and `(Φ ⋆ Ψ)(f)(x) = (ev_x Φ ⋆ ev_x Ψ)(f)`;
* `projHom P`, `ε_P(f) = f(0) P`, and `(ε_P ⋆ ψ)(f) = P ψ(f)` (vault
  `graded_sum_with_a_projection`).

## Deviations

* The family results hold for families of graded ⋆-homomorphisms out of an arbitrary graded
  C⋆-algebra `A` (the vault takes `A = 𝒮`); the graded-sum statements take `A = 𝒮`.
-/

open scoped ZeroAtInfty BoundedContinuousFunction Topology

open Filter

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules SpectralAlgebra

/-! ### Naturality of graded sums -/

section Naturality

variable {C D : Type*} [NonUnitalCStarAlgebra C] [Grading C] [NonUnitalCStarAlgebra D]
  [Grading D]

/-- Graded sums only depend on the summands (not on the proof of graded commutation). -/
lemma gradedSum_congr {φ ψ φ' ψ' : 𝒮 →⋆ᵍ C} (h : GradedHom.GradedCommute φ ψ)
    (h' : GradedHom.GradedCommute φ' ψ') (hφ : φ = φ') (hψ : ψ = ψ') :
    gradedSum φ ψ h = gradedSum φ' ψ' h' := by
  subst hφ hψ; rfl

/-- Vault `graded_sum_properties`, item 1 (naturality): `ρ ∘ (φ ⋆ ψ) = (ρ ∘ φ) ⋆ (ρ ∘ ψ)`. -/
theorem gradedSum_comp (ρ : C →⋆ᵍ D) (φ ψ : 𝒮 →⋆ᵍ C) (h : GradedHom.GradedCommute φ ψ) :
    ρ.comp (gradedSum φ ψ h) = gradedSum (ρ.comp φ) (ρ.comp ψ) (h.map ρ) :=
  gradedHom_ext_of_u_v
    (by rw [GradedHom.comp_apply, gradedSum_u, gradedSum_u, map_mul, GradedHom.comp_apply,
      GradedHom.comp_apply])
    (by rw [GradedHom.comp_apply, gradedSum_v, gradedSum_v, map_add, map_mul, map_mul,
      GradedHom.comp_apply, GradedHom.comp_apply, GradedHom.comp_apply, GradedHom.comp_apply])

/-- Asymptotic graded sums need no new construction: `𝔄 D` is a graded C⋆-algebra, so the graded
sum of vault `graded_sum_of_homomorphisms` applies to homomorphisms `𝒮 → 𝔄 D` with
graded-commuting images (as in vault `dirac_class_well_defined`). -/
example (φ ψ : 𝒮 →⋆ᵍ 𝔄 D) (h : GradedHom.GradedCommute φ ψ) : 𝒮 →⋆ᵍ 𝔄 D := gradedSum φ ψ h

end Naturality

/-! ### Graded sums of continuous families -/

section Families

variable {T : Type*} [TopologicalSpace T] {A C : Type*} [NonUnitalCStarAlgebra A] [Grading A]
  [NonUnitalCStarAlgebra C] [Grading C]

namespace Cb

variable [Grading (T →ᵇ C)] [IsPointwiseGrading T C]

/-- The graded ⋆-homomorphism `A → C_b(T, C)`, `a ↦ (t ↦ χ_t(a))`, of a pointwise continuous
family of graded ⋆-homomorphisms (bounded because each `χ_t` is contractive; vault
`graded_sums_of_families`). -/
def ofHomFamily (χ : T → A →⋆ᵍ C) (hχ : ∀ a, Continuous fun t => χ t a) : A →⋆ᵍ (T →ᵇ C) where
  toFun a := ⟨⟨fun t => χ t a, hχ a⟩, ⟨‖a‖ + ‖a‖, fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (NonUnitalStarAlgHom.norm_apply_le (χ x) a)
      (NonUnitalStarAlgHom.norm_apply_le (χ y) a))⟩⟩
  map_smul' c a := BoundedContinuousFunction.ext fun t => map_smul (χ t) c a
  map_zero' := BoundedContinuousFunction.ext fun t => map_zero (χ t)
  map_add' a b := BoundedContinuousFunction.ext fun t => map_add (χ t) a b
  map_mul' a b := BoundedContinuousFunction.ext fun t => map_mul (χ t) a b
  map_star' a := BoundedContinuousFunction.ext fun t => map_star (χ t) a
  map_grading' a := BoundedContinuousFunction.ext fun t =>
    by rw [Cb.grading_apply]; exact (χ t).map_grading a

variable (χ : T → A →⋆ᵍ C) (hχ : ∀ a, Continuous fun t => χ t a)

@[simp] lemma ofHomFamily_apply (a : A) (t : T) : ofHomFamily χ hχ a t = χ t a := rfl

lemma ev_comp_ofHomFamily (t : T) : (ev C t).comp (ofHomFamily χ hχ) = χ t :=
  GradedHom.ext fun _ => rfl

/-- The families of graded-commuting homomorphisms give graded-commuting homomorphisms. -/
lemma gradedCommute_ofHomFamily {B : Type*} [NonUnitalCStarAlgebra B] [Grading B]
    {φ : T → A →⋆ᵍ C} {ψ : T → B →⋆ᵍ C} (hφ : ∀ a, Continuous fun t => φ t a)
    (hψ : ∀ b, Continuous fun t => ψ t b) (h : ∀ t, GradedHom.GradedCommute (φ t) (ψ t)) :
    GradedHom.GradedCommute (ofHomFamily φ hφ) (ofHomFamily ψ hψ) where
  even_left a b ha := BoundedContinuousFunction.ext fun t => (h t).even_left a b ha
  even_right a b hb := BoundedContinuousFunction.ext fun t => (h t).even_right a b hb
  odd_odd a b ha hb := BoundedContinuousFunction.ext fun t => (h t).odd_odd a b ha hb

/-- At `T = Ray`, `Cb.ofHomFamily` is `BoundedPath.ofHomFamily`. -/
lemma ofHomFamily_ray (χ : Ray → A →⋆ᵍ C) (hχ : ∀ a, Continuous fun t => χ t a) :
    ofHomFamily χ hχ = BoundedPath.ofHomFamily χ hχ := rfl

variable {φ ψ : T → 𝒮 →⋆ᵍ C} (hφ : ∀ f, Continuous fun t => φ t f)
  (hψ : ∀ f, Continuous fun t => ψ t f) (h : ∀ t, GradedHom.GradedCommute (φ t) (ψ t))

/-- Vault `graded_sums_of_families`: `(Φ ⋆ Ψ)(f) = (t ↦ (φ_t ⋆ ψ_t)(f))`. -/
theorem gradedSum_ofHomFamily_apply (f : 𝒮) (t : T) :
    gradedSum (ofHomFamily φ hφ) (ofHomFamily ψ hψ) (gradedCommute_ofHomFamily hφ hψ h) f t =
      gradedSum (φ t) (ψ t) (h t) f := by
  have key := DFunLike.congr_fun (gradedSum_comp (ev C t) (ofHomFamily φ hφ) (ofHomFamily ψ hψ)
    (gradedCommute_ofHomFamily hφ hψ h)) f
  rw [gradedSum_congr _ (h t) (ev_comp_ofHomFamily φ hφ t) (ev_comp_ofHomFamily ψ hψ t)] at key
  exact key

omit [Grading (T →ᵇ C)] [IsPointwiseGrading T C] in
include hφ hψ in
/-- The family `t ↦ (φ_t ⋆ ψ_t)(f)` is continuous. -/
lemma continuous_gradedSum_ofHomFamily (f : 𝒮) :
    Continuous fun t => gradedSum (φ t) (ψ t) (h t) f :=
  continuous_gradedSum_family φ ψ h (fun a b => (hφ a).mul (hψ b)) f

/-- Vault `graded_sums_of_families`, as an identity of homomorphisms: `Φ ⋆ Ψ` is the
homomorphism of the family `φ_t ⋆ ψ_t`. -/
theorem gradedSum_ofHomFamily :
    gradedSum (ofHomFamily φ hφ) (ofHomFamily ψ hψ) (gradedCommute_ofHomFamily hφ hψ h) =
      ofHomFamily (fun t => gradedSum (φ t) (ψ t) (h t))
        (continuous_gradedSum_ofHomFamily hφ hψ h) :=
  GradedHom.ext fun f => BoundedContinuousFunction.ext fun t =>
    gradedSum_ofHomFamily_apply hφ hψ h f t

end Cb

namespace C0

/-- The graded ⋆-homomorphism `A → C₀(T, C)`, `a ↦ (t ↦ χ_t(a))`, of a pointwise continuous
family of graded ⋆-homomorphisms vanishing at infinity. -/
def ofHomFamily (χ : T → A →⋆ᵍ C) (hχ : ∀ a, Continuous fun t => χ t a)
    (hχ0 : ∀ a, Tendsto (fun t => χ t a) (cocompact T) (𝓝 0)) : A →⋆ᵍ C₀(T, C) where
  toFun a := ⟨⟨fun t => χ t a, hχ a⟩, hχ0 a⟩
  map_smul' c a := ZeroAtInftyContinuousMap.ext fun t => map_smul (χ t) c a
  map_zero' := ZeroAtInftyContinuousMap.ext fun t => map_zero (χ t)
  map_add' a b := ZeroAtInftyContinuousMap.ext fun t => map_add (χ t) a b
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun t => map_mul (χ t) a b
  map_star' a := ZeroAtInftyContinuousMap.ext fun t => map_star (χ t) a
  map_grading' a := ZeroAtInftyContinuousMap.ext fun t => (χ t).map_grading a

variable (χ : T → A →⋆ᵍ C) (hχ : ∀ a, Continuous fun t => χ t a)
  (hχ0 : ∀ a, Tendsto (fun t => χ t a) (cocompact T) (𝓝 0))

@[simp] lemma ofHomFamily_apply (a : A) (t : T) : ofHomFamily χ hχ hχ0 a t = χ t a := rfl

lemma ev_comp_ofHomFamily (t : T) : (ev C t).comp (ofHomFamily χ hχ hχ0) = χ t :=
  GradedHom.ext fun _ => rfl

/-- The `C₀`-valued homomorphism of a family is the `C_b`-valued one, viewed in the ideal
`C₀(T, C) ⊆ C_b(T, C)`. -/
lemma toCb_comp_ofHomFamily [Grading (T →ᵇ C)] [Cb.IsPointwiseGrading T C] :
    toCb.comp (ofHomFamily χ hχ hχ0) = Cb.ofHomFamily χ hχ :=
  GradedHom.ext fun _ => rfl

/-- The families of graded-commuting homomorphisms give graded-commuting homomorphisms. -/
lemma gradedCommute_ofHomFamily {B : Type*} [NonUnitalCStarAlgebra B] [Grading B]
    {φ : T → A →⋆ᵍ C} {ψ : T → B →⋆ᵍ C} (hφ : ∀ a, Continuous fun t => φ t a)
    (hψ : ∀ b, Continuous fun t => ψ t b)
    (hφ0 : ∀ a, Tendsto (fun t => φ t a) (cocompact T) (𝓝 0))
    (hψ0 : ∀ b, Tendsto (fun t => ψ t b) (cocompact T) (𝓝 0))
    (h : ∀ t, GradedHom.GradedCommute (φ t) (ψ t)) :
    GradedHom.GradedCommute (ofHomFamily φ hφ hφ0) (ofHomFamily ψ hψ hψ0) where
  even_left a b ha := ZeroAtInftyContinuousMap.ext fun t => (h t).even_left a b ha
  even_right a b hb := ZeroAtInftyContinuousMap.ext fun t => (h t).even_right a b hb
  odd_odd a b ha hb := ZeroAtInftyContinuousMap.ext fun t => (h t).odd_odd a b ha hb

/-- The evaluated family `ev_x ∘ Ψ` of a graded ⋆-homomorphism `Ψ : A → C₀(Y, C)`. -/
def evFamily (Ψ : A →⋆ᵍ C₀(T, C)) (x : T) : A →⋆ᵍ C := (ev C x).comp Ψ

@[simp] lemma evFamily_apply (Ψ : A →⋆ᵍ C₀(T, C)) (x : T) (a : A) : evFamily Ψ x a = Ψ a x :=
  rfl

lemma continuous_evFamily (Ψ : A →⋆ᵍ C₀(T, C)) (a : A) : Continuous fun x => evFamily Ψ x a :=
  (Ψ a).continuous

lemma tendsto_evFamily (Ψ : A →⋆ᵍ C₀(T, C)) (a : A) :
    Tendsto (fun x => evFamily Ψ x a) (cocompact T) (𝓝 0) :=
  ZeroAtInftyContinuousMapClass.zero_at_infty (Ψ a)

/-- Every graded ⋆-homomorphism `A → C₀(T, C)` is the homomorphism of its evaluated family. -/
lemma ofHomFamily_evFamily (Ψ : A →⋆ᵍ C₀(T, C)) :
    ofHomFamily (evFamily Ψ) (continuous_evFamily Ψ) (tendsto_evFamily Ψ) = Ψ :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

variable {φ ψ : T → 𝒮 →⋆ᵍ C} (hφ : ∀ f, Continuous fun t => φ t f)
  (hψ : ∀ f, Continuous fun t => ψ t f)
  (hφ0 : ∀ f, Tendsto (fun t => φ t f) (cocompact T) (𝓝 0))
  (hψ0 : ∀ f, Tendsto (fun t => ψ t f) (cocompact T) (𝓝 0))
  (h : ∀ t, GradedHom.GradedCommute (φ t) (ψ t))

/-- Vault `graded_sums_of_families`, `C₀` version: `(Φ ⋆ Ψ)(f) = (t ↦ (φ_t ⋆ ψ_t)(f))`. -/
theorem gradedSum_ofHomFamily_apply (f : 𝒮) (t : T) :
    gradedSum (ofHomFamily φ hφ hφ0) (ofHomFamily ψ hψ hψ0)
        (gradedCommute_ofHomFamily hφ hψ hφ0 hψ0 h) f t =
      gradedSum (φ t) (ψ t) (h t) f := by
  have key := DFunLike.congr_fun (gradedSum_comp (ev C t) (ofHomFamily φ hφ hφ0)
    (ofHomFamily ψ hψ hψ0) (gradedCommute_ofHomFamily hφ hψ hφ0 hψ0 h)) f
  rw [gradedSum_congr _ (h t) (ev_comp_ofHomFamily φ hφ hφ0 t)
    (ev_comp_ofHomFamily ψ hψ hψ0 t)] at key
  exact key

include hφ hψ hφ0 hψ0 in
/-- The graded sum of a pointwise graded-commuting family vanishing at infinity vanishes at
infinity. -/
lemma tendsto_gradedSum_ofHomFamily (f : 𝒮) :
    Tendsto (fun t => gradedSum (φ t) (ψ t) (h t) f) (cocompact T) (𝓝 0) := by
  have := ZeroAtInftyContinuousMapClass.zero_at_infty
    (gradedSum (ofHomFamily φ hφ hφ0) (ofHomFamily ψ hψ hψ0)
      (gradedCommute_ofHomFamily hφ hψ hφ0 hψ0 h) f)
  simpa only [funext (gradedSum_ofHomFamily_apply hφ hψ hφ0 hψ0 h f)] using this

/-- Vault `graded_sums_of_families` (`C₀` version), as an identity of homomorphisms. -/
theorem gradedSum_ofHomFamily :
    gradedSum (ofHomFamily φ hφ hφ0) (ofHomFamily ψ hψ hψ0)
        (gradedCommute_ofHomFamily hφ hψ hφ0 hψ0 h) =
      ofHomFamily (fun t => gradedSum (φ t) (ψ t) (h t))
        (Cb.continuous_gradedSum_ofHomFamily hφ hψ h)
        (tendsto_gradedSum_ofHomFamily hφ hψ hφ0 hψ0 h) :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun t =>
    gradedSum_ofHomFamily_apply hφ hψ hφ0 hψ0 h f t

/-- Graded sums of `C₀(T, C)`-valued homomorphisms are computed pointwise:
`(Φ ⋆ Ψ)(f)(x) = (ev_x Φ ⋆ ev_x Ψ)(f)`. -/
theorem gradedSum_apply (Φ Ψ : 𝒮 →⋆ᵍ C₀(T, C)) (hΦΨ : GradedHom.GradedCommute Φ Ψ) (f : 𝒮)
    (x : T) :
    gradedSum Φ Ψ hΦΨ f x = gradedSum (evFamily Φ x) (evFamily Ψ x) (hΦΨ.map (ev C x)) f :=
  DFunLike.congr_fun (gradedSum_comp (ev C x) Φ Ψ hΦΨ) f

end C0

end Families

/-! ### Graded sum with a projection -/

section Projection

variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] {P : C}

/-- `ε_P(f) = f(0) P` for an even self-adjoint projection `P` (vault
`graded_sum_with_a_projection`). -/
def projHom (P : C) (hPs : star P = P) (hPP : P * P = P) (hPe : IsEven P) : 𝒮 →⋆ᵍ C where
  toFun f := f 0 • P
  map_smul' c f := by simp [smul_smul]
  map_zero' := by simp
  map_add' f g := by simp [add_smul]
  map_mul' f g := by rw [SpectralAlgebra.mul_apply, smul_mul_smul_comm, hPP]
  map_star' f := by simp [star_smul, hPs]
  map_grading' f := by simp [map_smul, hPe.grading_eq]

variable (hPs : star P = P) (hPP : P * P = P) (hPe : IsEven P)

@[simp] lemma projHom_apply (f : 𝒮) : projHom P hPs hPP hPe f = f 0 • P := rfl

variable {ψ : 𝒮 →⋆ᵍ C} (hψP : ∀ f, P * ψ f = ψ f * P)

include hψP in
/-- The image of `ε_P` graded-commutes with `ψ(𝒮)` (it is even and commutes with `ψ(𝒮)`). -/
lemma gradedCommute_projHom : GradedHom.GradedCommute (projHom P hPs hPP hPe) ψ := by
  have hc : ∀ a b, ψ b * projHom P hPs hPP hPe a = projHom P hPs hPP hPe a * ψ b := fun a b => by
    rw [projHom_apply, mul_smul_comm, smul_mul_assoc, hψP]
  exact ⟨fun a b _ => hc a b, fun a b _ => hc a b, fun a b ha _ => by
    have ha0 : a 0 = 0 := by
      have := congrArg (fun f : 𝒮 => f 0) ha
      simp only [SpectralAlgebra.grading_apply, neg_zero, SpectralAlgebra.neg_apply] at this
      linear_combination this / 2
    simp [ha0]⟩

/-- The compression `f ↦ P ψ(f)` of `ψ` by an even projection commuting with `ψ(𝒮)`, a graded
⋆-homomorphism. -/
def compressHom (P : C) (hPs : star P = P) (hPP : P * P = P) (hPe : IsEven P) (ψ : 𝒮 →⋆ᵍ C)
    (hψP : ∀ f, P * ψ f = ψ f * P) : 𝒮 →⋆ᵍ C where
  toFun f := P * ψ f
  map_smul' c f := by simp [mul_smul_comm]
  map_zero' := by simp
  map_add' f g := by simp [mul_add]
  map_mul' f g := by
    rw [map_mul]
    exact (calc P * ψ f * (P * ψ g) = P * (ψ f * P) * ψ g := by simp only [mul_assoc]
      _ = P * (P * ψ f) * ψ g := by rw [hψP]
      _ = P * (ψ f * ψ g) := by rw [← mul_assoc P P, hPP, mul_assoc]).symm
  map_star' f := by
    rw [star_mul, hPs, ← map_star, hψP]
  map_grading' f := by
    rw [map_mul, hPe.grading_eq, ψ.map_grading]

@[simp] lemma compressHom_apply (f : 𝒮) : compressHom P hPs hPP hPe ψ hψP f = P * ψ f := rfl

/-- Vault `graded_sum_with_a_projection`: `(ε_P ⋆ ψ)(f) = P ψ(f)`. -/
theorem gradedSum_projHom (f : 𝒮) :
    gradedSum (projHom P hPs hPP hPe) ψ (gradedCommute_projHom hPs hPP hPe hψP) f = P * ψ f := by
  have key : gradedSum (projHom P hPs hPP hPe) ψ (gradedCommute_projHom hPs hPP hPe hψP) =
      compressHom P hPs hPP hPe ψ hψP :=
    gradedHom_ext_of_u_v (by simp [gradedSum_u]) (by simp [gradedSum_v])
  exact DFunLike.congr_fun key f

end Projection

end IndexTheory.KTheory

end
