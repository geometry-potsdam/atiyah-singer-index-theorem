/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.FunctionAlgebras
public import IndexTheory.KTheory.ComultiplicationLaws
public import IndexTheory.KTheory.AsymptoticAlgebra
public import IndexTheory.CStarAlgebra.GradedSubalgebra
public import IndexTheory.CStarAlgebra.ClosedStarIdeal

@[expose] public section

/-!
# The graded C⋆-algebras `C₀(Y, A)` and `C_b(T, A)`; graded sums of families

Vault: `statements/function_algebras_are_graded.md` (items 2–5, plain version),
`statements/graded_sums_of_families.md`, `statements/graded_sum_with_a_projection.md`.

## `C₀(Y, A)`

Mathlib's `C₀(Y, A)` (`ZeroAtInftyContinuousMap`) is a C⋆-algebra; we add the pointwise grading
`(ε f)(y) = ε_A (f y)` as a global instance (`C0.instGrading`). This does not interfere with the
graded spectral algebra `𝒮`, which is a type synonym of `C₀(ℝ, ℂ)` with its own grading. With the
trivial grading of `ℂ` (`instGradingComplex`) this gives item 2 (`C₀(Y)` with the identity
grading).

* `C0.ev y : C₀(Y, A) →⋆ᵍ A` (evaluation, item 4);
* `C0.pullback g : C₀(Y, A) →⋆ᵍ C₀(Y', A)`, `h ↦ h ∘ g`, for a cocompact (= proper) continuous
  map `g : Y' →co Y` (item 4), with the constructors `C0.properMap` (from `IsProperMap`) and
  `C0.pullbackHomeomorph` (for `g : Y' ≃ₜ Y`);
* `C0.map ρ : C₀(Y, A) →⋆ᵍ C₀(Y, B)`, postcomposition by a graded ⋆-homomorphism `ρ : A →⋆ᵍ B`;
  for a closed graded ⋆-subalgebra `S ⊆ X`, `C0.map S.incl` is injective and isometric, with
  image the functions with values in `S` (`C0.restrictSub`, `C0.liftSub`).

## `C_b(T, A)`

The pointwise grading on Mathlib's `T →ᵇ A` would form a diamond with the existing
`BoundedPath.instGrading : Grading (Ray →ᵇ D)` (not reducibly defeq, since `BoundedPath.mapHom`
is an ordinary definition). Hence (design decision 5) there is **no global** instance:

* `Cb.pointwiseGrading : Grading (T →ᵇ A)` is a definition, available as a *scoped* instance of
  low priority (`open scoped IndexTheory.KTheory.Cb`), so `Ray →ᵇ D` keeps
  `BoundedPath.instGrading`;
* all statements about `T →ᵇ A` are made for an arbitrary grading instance on `T →ᵇ A` together
  with the Prop-valued class `Cb.IsPointwiseGrading T A` (the grading is pointwise), which holds
  for `Cb.pointwiseGrading` and for `BoundedPath.instGrading` (both by `rfl`). Thus every result
  applies verbatim at `T = Ray` with the asymptotic-algebra grading.

`Cb.ev t`, `Cb.map ρ`, and the graded ideal `C₀(T, A) ⊆ T →ᵇ A` (item 5): `C0.toCb` is an
isometric graded ⋆-homomorphism whose image is the grading-invariant closed ⋆-ideal
`Cb.vanishingIdeal T A = {g | g → 0 at infinity}`.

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

* Proper maps are modelled by Mathlib's cocompact maps `CocompactMap Y' Y` (continuous maps with
  `g → ∞` at `∞`); `C0.properMap` produces one from `IsProperMap g`. No local compactness or
  Hausdorff hypotheses are needed anywhere, so they are omitted (the statements are more general).
* The family results hold for families of graded ⋆-homomorphisms out of an arbitrary graded
  C⋆-algebra `A` (the vault takes `A = 𝒮`); the graded-sum statements take `A = 𝒮`.
-/

open scoped ZeroAtInfty BoundedContinuousFunction Topology

open Filter

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules SpectralAlgebra

/-! ### `C₀(Y, A)` as a graded C⋆-algebra -/

namespace C0

variable {Y Y' Y'' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Y'']
  {A B B' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra B']

/-- The function `y ↦ ρ (f y)` for a ⋆-homomorphism `ρ`, as an element of `C₀(Y, B)`. -/
def postcomp (ρ : A →⋆ₙₐ[ℂ] B) (f : C₀(Y, A)) : C₀(Y, B) where
  toFun y := ρ (f y)
  continuous_toFun := (lipschitzWith_one_starHom ρ).continuous.comp f.continuous
  zero_at_infty' := by
    have h := ((lipschitzWith_one_starHom ρ).continuous.tendsto 0).comp
      (ZeroAtInftyContinuousMapClass.zero_at_infty f)
    rwa [map_zero] at h

@[simp] lemma postcomp_apply (ρ : A →⋆ₙₐ[ℂ] B) (f : C₀(Y, A)) (y : Y) :
    postcomp ρ f y = ρ (f y) := rfl

/-- Postcomposition `C₀(Y, A) → C₀(Y, B)` with a ⋆-homomorphism `ρ : A → B`. -/
def mapHom (ρ : A →⋆ₙₐ[ℂ] B) : C₀(Y, A) →⋆ₙₐ[ℂ] C₀(Y, B) where
  toFun := postcomp ρ
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun y => map_smul ρ c (f y)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero ρ
  map_add' f g := ZeroAtInftyContinuousMap.ext fun y => map_add ρ (f y) (g y)
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun y => map_mul ρ (f y) (g y)
  map_star' f := ZeroAtInftyContinuousMap.ext fun y => map_star ρ (f y)

@[simp] lemma mapHom_apply (ρ : A →⋆ₙₐ[ℂ] B) (f : C₀(Y, A)) (y : Y) :
    mapHom ρ f y = ρ (f y) := rfl

variable [Grading A] [Grading B] [Grading B']

/-- Vault `function_algebras_are_graded`, item 3: the pointwise grading
`(ε f)(y) = ε_A (f y)` on `C₀(Y, A)`. -/
instance instGrading : Grading C₀(Y, A) where
  grading := mapHom grading
  grading_grading f := ZeroAtInftyContinuousMap.ext fun y => Grading.grading_grading (f y)

@[simp] lemma grading_apply (f : C₀(Y, A)) (y : Y) : grading f y = grading (f y) := rfl

/-- Vault `function_algebras_are_graded`, item 2: `C₀(Y) = C₀(Y, ℂ)` carries the identity
grading. -/
lemma grading_eq_self (f : C₀(Y, ℂ)) : grading f = f := ZeroAtInftyContinuousMap.ext fun _ => rfl

variable (A) in
/-- Vault `function_algebras_are_graded`, item 4: evaluation `ev_y : C₀(Y, A) → A` is a graded
⋆-homomorphism. -/
def ev (y : Y) : C₀(Y, A) →⋆ᵍ A where
  toFun f := f y
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

@[simp] lemma ev_apply (y : Y) (f : C₀(Y, A)) : ev A y f = f y := rfl

/-- Postcomposition `C₀(Y, A) → C₀(Y, B)`, `f ↦ ρ ∘ f`, with a graded ⋆-homomorphism. -/
def map (ρ : A →⋆ᵍ B) : C₀(Y, A) →⋆ᵍ C₀(Y, B) where
  toNonUnitalStarAlgHom := mapHom ρ.toNonUnitalStarAlgHom
  map_grading' f := ZeroAtInftyContinuousMap.ext fun y => ρ.map_grading (f y)

@[simp] lemma map_apply (ρ : A →⋆ᵍ B) (f : C₀(Y, A)) (y : Y) : map ρ f y = ρ (f y) := rfl

lemma map_id : map (Y := Y) (GradedHom.id A) = GradedHom.id C₀(Y, A) :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

lemma map_comp (σ : B →⋆ᵍ B') (ρ : A →⋆ᵍ B) :
    map (Y := Y) (σ.comp ρ) = (map σ).comp (map ρ) :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

lemma ev_comp_map (ρ : A →⋆ᵍ B) (y : Y) : (ev B y).comp (map ρ) = ρ.comp (ev A y) :=
  GradedHom.ext fun _ => rfl

lemma norm_map_le (ρ : A →⋆ᵍ B) (f : C₀(Y, A)) : ‖map ρ f‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le (map ρ).toNonUnitalStarAlgHom f

variable (A) in
/-- Vault `function_algebras_are_graded`, item 4: the pullback `h ↦ h ∘ g` along a cocompact
(proper) continuous map `g : Y' → Y`, a graded ⋆-homomorphism `C₀(Y, A) → C₀(Y', A)`. -/
def pullback (g : CocompactMap Y' Y) : C₀(Y, A) →⋆ᵍ C₀(Y', A) where
  toFun f := f.comp g
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

@[simp] lemma pullback_apply (g : CocompactMap Y' Y) (f : C₀(Y, A)) (y : Y') :
    pullback A g f y = f (g y) := rfl

lemma pullback_id : pullback A (CocompactMap.id Y) = GradedHom.id C₀(Y, A) :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

lemma pullback_comp (g : CocompactMap Y' Y) (h : CocompactMap Y'' Y') :
    pullback A (g.comp h) = (pullback A h).comp (pullback A g) :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

lemma map_comp_pullback (ρ : A →⋆ᵍ B) (g : CocompactMap Y' Y) :
    (map ρ).comp (pullback A g) = (pullback B g).comp (map ρ) :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

/-- A proper map is a cocompact map (no hypotheses on the spaces are needed). -/
def properMap (g : Y' → Y) (hg : IsProperMap g) : CocompactMap Y' Y where
  toFun := g
  continuous_toFun := hg.continuous
  cocompact_tendsto' := hasBasis_cocompact.tendsto_right_iff.2 fun _ hK =>
    (hg.isCompact_preimage hK).compl_mem_cocompact

@[simp] lemma coe_properMap (g : Y' → Y) (hg : IsProperMap g) : ⇑(properMap g hg) = g := rfl

variable (A) in
/-- The pullback `h ↦ h ∘ g` along a homeomorphism `g : Y' ≃ₜ Y` (e.g. `h ↦ h ∘ g⁻¹` for an
orthogonal transformation, or the dilations `h ↦ h(·/t)`). -/
def pullbackHomeomorph (g : Y' ≃ₜ Y) : C₀(Y, A) →⋆ᵍ C₀(Y', A) :=
  pullback A (properMap g g.isProperMap)

@[simp] lemma pullbackHomeomorph_apply (g : Y' ≃ₜ Y) (f : C₀(Y, A)) (y : Y') :
    pullbackHomeomorph A g f y = f (g y) := rfl

lemma pullbackHomeomorph_symm_comp (g : Y' ≃ₜ Y) :
    (pullbackHomeomorph A g.symm).comp (pullbackHomeomorph A g) = GradedHom.id C₀(Y, A) :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun y => by simp

lemma pullbackHomeomorph_comp_symm (g : Y' ≃ₜ Y) :
    (pullbackHomeomorph A g).comp (pullbackHomeomorph A g.symm) = GradedHom.id C₀(Y', A) :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun y => by simp

lemma pullbackHomeomorph_trans {Y'' : Type*} [TopologicalSpace Y''] (g : Y' ≃ₜ Y)
    (h : Y'' ≃ₜ Y') :
    pullbackHomeomorph A (h.trans g) = (pullbackHomeomorph A h).comp (pullbackHomeomorph A g) :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => by simp

/-! #### Functions with values in a closed graded ⋆-subalgebra -/

section Subalgebra

variable {X : Type*} [NonUnitalCStarAlgebra X] [Grading X] (S : GradedSubalgebra X)

/-- Postcomposition with the inclusion of a closed graded ⋆-subalgebra is injective. -/
lemma map_incl_injective : Function.Injective (map (Y := Y) S.incl) := fun _ _ h =>
  ZeroAtInftyContinuousMap.ext fun y =>
    GradedSubalgebra.incl_injective (DFunLike.congr_fun h y)

/-- Postcomposition with the inclusion of a closed graded ⋆-subalgebra is isometric. -/
lemma norm_map_incl (f : C₀(Y, S.Carrier)) : ‖map S.incl f‖ = ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_eq, BoundedContinuousFunction.norm_eq]
  rfl

/-- A function in `C₀(Y, X)` with values in `S`, as an element of `C₀(Y, S)`. -/
def restrictSub (f : C₀(Y, X)) (hf : ∀ y, f y ∈ S) : C₀(Y, S.Carrier) where
  toFun y := S.of (f y) (hf y)
  continuous_toFun := GradedSubalgebra.continuous_iff.2 f.continuous
  zero_at_infty' :=
    (GradedSubalgebra.isometry_incl (S := S)).isEmbedding.isInducing.tendsto_nhds_iff.2
      (by rw [map_zero]; exact ZeroAtInftyContinuousMapClass.zero_at_infty f)

@[simp] lemma map_incl_restrictSub (f : C₀(Y, X)) (hf : ∀ y, f y ∈ S) :
    map S.incl (restrictSub S f hf) = f := ZeroAtInftyContinuousMap.ext fun _ => rfl

/-- The image of `C₀(Y, S) → C₀(Y, X)` consists of the functions with values in `S`. -/
lemma mem_range_map_incl_iff (f : C₀(Y, X)) :
    f ∈ Set.range (map (Y := Y) S.incl) ↔ ∀ y, f y ∈ S :=
  ⟨by rintro ⟨g, rfl⟩ y; exact (g y).2, fun hf => ⟨restrictSub S f hf, map_incl_restrictSub S f hf⟩⟩

variable {A' : Type*} [NonUnitalCStarAlgebra A'] [Grading A']

/-- Corestriction of a graded ⋆-homomorphism `A' → C₀(Y, X)` with values in functions with
values in `S`. -/
def liftSub (Ψ : A' →⋆ᵍ C₀(Y, X)) (hΨ : ∀ a y, Ψ a y ∈ S) : A' →⋆ᵍ C₀(Y, S.Carrier) where
  toFun a := restrictSub S (Ψ a) (hΨ a)
  map_smul' c a := ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext
    (congrArg (fun F => F y) (map_smul Ψ c a))
  map_zero' := ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext
    (congrArg (fun F => F y) (map_zero Ψ))
  map_add' a b := ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext
    (congrArg (fun F => F y) (map_add Ψ a b))
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext
    (congrArg (fun F => F y) (map_mul Ψ a b))
  map_star' a := ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext
    (congrArg (fun F => F y) (map_star Ψ a))
  map_grading' a := ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext
    (congrArg (fun F => F y) (Ψ.map_grading a))

@[simp] lemma map_incl_comp_liftSub (Ψ : A' →⋆ᵍ C₀(Y, X)) (hΨ : ∀ a y, Ψ a y ∈ S) :
    (map S.incl).comp (liftSub S Ψ hΨ) = Ψ :=
  GradedHom.ext fun _ => map_incl_restrictSub S _ _

end Subalgebra

end C0

/-! ### `C_b(T, A)` as a graded C⋆-algebra -/

namespace Cb

variable {T : Type*} [TopologicalSpace T] {A B : Type*} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B]

/-- Pointwise application of a ⋆-homomorphism, `C_b(T, A) → C_b(T, B)`. -/
def mapHom (ρ : A →⋆ₙₐ[ℂ] B) : (T →ᵇ A) →⋆ₙₐ[ℂ] (T →ᵇ B) where
  toFun f := f.comp ρ (lipschitzWith_one_starHom ρ)
  map_smul' c f := BoundedContinuousFunction.ext fun t => map_smul ρ c (f t)
  map_zero' := BoundedContinuousFunction.ext fun _ => map_zero ρ
  map_add' f g := BoundedContinuousFunction.ext fun t => map_add ρ (f t) (g t)
  map_mul' f g := BoundedContinuousFunction.ext fun t => map_mul ρ (f t) (g t)
  map_star' f := BoundedContinuousFunction.ext fun t => map_star ρ (f t)

@[simp] lemma mapHom_apply (ρ : A →⋆ₙₐ[ℂ] B) (f : T →ᵇ A) (t : T) :
    mapHom ρ f t = ρ (f t) := rfl

variable [Grading A] [Grading B]

variable (T A) in
/-- Vault `function_algebras_are_graded`, item 5: the pointwise grading
`(ε f)(t) = ε_A (f t)` on `C_b(T, A)`. Not a global instance (see the module docstring); it is a
scoped instance of low priority in `IndexTheory.KTheory.Cb`. -/
@[instance_reducible]
def pointwiseGrading : Grading (T →ᵇ A) where
  grading := mapHom grading
  grading_grading f := BoundedContinuousFunction.ext fun t => Grading.grading_grading (f t)

attribute [scoped instance 100] pointwiseGrading

variable (T A) in
/-- The grading of `C_b(T, A)` is the pointwise grading `(ε f)(t) = ε_A (f t)`. Holds for
`Cb.pointwiseGrading` and for `BoundedPath.instGrading` on `Ray →ᵇ D`. -/
class IsPointwiseGrading [Grading (T →ᵇ A)] : Prop where
  grading_apply : ∀ (f : T →ᵇ A) (t : T), grading f t = grading (f t)

instance isPointwiseGrading_pointwiseGrading :
    @IsPointwiseGrading T _ A _ _ (pointwiseGrading T A) :=
  @IsPointwiseGrading.mk T _ A _ _ (pointwiseGrading T A) fun _ _ => rfl

/-- The asymptotic-algebra grading on `Ray →ᵇ D` is pointwise. -/
instance isPointwiseGrading_ray : IsPointwiseGrading Ray A := ⟨fun _ _ => rfl⟩

section Pointwise

variable [Grading (T →ᵇ A)] [IsPointwiseGrading T A] [Grading (T →ᵇ B)] [IsPointwiseGrading T B]

lemma grading_apply (f : T →ᵇ A) (t : T) : grading f t = grading (f t) :=
  IsPointwiseGrading.grading_apply f t

omit [Grading (T →ᵇ A)] [IsPointwiseGrading T A] in
/-- A pointwise grading on `C_b(T, A)` is `Cb.pointwiseGrading`. -/
lemma grading_eq_pointwiseGrading (inst : Grading (T →ᵇ A))
    (h : @IsPointwiseGrading T _ A _ _ inst) : inst = pointwiseGrading T A := by
  obtain ⟨g, hg⟩ := inst
  obtain ⟨h⟩ := h
  have hg' : g = mapHom grading := NonUnitalStarAlgHom.ext fun f =>
    BoundedContinuousFunction.ext fun t => h f t
  subst hg'
  rfl

variable (A) in
/-- Evaluation `ev_t : C_b(T, A) → A`, a graded ⋆-homomorphism. -/
def ev (t : T) : (T →ᵇ A) →⋆ᵍ A where
  toFun f := f t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' f := Cb.grading_apply f t

@[simp] lemma ev_apply (t : T) (f : T →ᵇ A) : ev A t f = f t := rfl

/-- Pointwise application `C_b(T, A) → C_b(T, B)` of a graded ⋆-homomorphism. -/
def map (ρ : A →⋆ᵍ B) : (T →ᵇ A) →⋆ᵍ (T →ᵇ B) where
  toNonUnitalStarAlgHom := mapHom ρ.toNonUnitalStarAlgHom
  map_grading' f := BoundedContinuousFunction.ext fun t => by
    change ρ (grading f t) = grading (mapHom ρ.toNonUnitalStarAlgHom f) t
    rw [Cb.grading_apply, Cb.grading_apply, mapHom_apply, GradedHom.coe_toNonUnitalStarAlgHom,
      ρ.map_grading]

@[simp] lemma map_apply (ρ : A →⋆ᵍ B) (f : T →ᵇ A) (t : T) : map ρ f t = ρ (f t) := rfl

lemma ev_comp_map (ρ : A →⋆ᵍ B) (t : T) : (ev B t).comp (map ρ) = ρ.comp (ev A t) :=
  GradedHom.ext fun _ => rfl

end Pointwise

/-- At `T = Ray`, `Cb.map` is `BoundedPath.map`. -/
lemma map_ray (ρ : A →⋆ᵍ B) : map (T := Ray) ρ = BoundedPath.map ρ := rfl

/-- At `T = Ray`, `Cb.ev` is `BoundedPath.eval`. -/
lemma ev_ray (t : Ray) : ev A t = BoundedPath.eval t := rfl

/-! #### `C₀(T, A)` as a graded closed ideal of `C_b(T, A)` -/

variable (T A) in
/-- The functions in `C_b(T, A)` vanishing at infinity: a closed ⋆-ideal (vault
`function_algebras_are_graded`, item 5). -/
def vanishingIdeal : ClosedStarIdeal (T →ᵇ A) where
  carrier := {g | Tendsto g (cocompact T) (𝓝 0)}
  add_mem' {f g} hf hg := by
    have h := Tendsto.add (f := ⇑f) (g := ⇑g) hf hg
    rw [add_zero] at h
    exact h
  zero_mem' := tendsto_const_nhds
  mul_mem' {f g} hf hg := by
    have h := Tendsto.mul (f := ⇑f) (g := ⇑g) hf hg
    rw [mul_zero] at h
    exact h
  smul_mem' c f hf := by
    have h := Tendsto.const_smul (f := ⇑f) hf c
    rw [smul_zero] at h
    exact h
  star_mem' {f} hf := by
    have h := Tendsto.star (f := ⇑f) hf
    rw [star_zero] at h
    exact h
  mul_mem_left' g f hf := by
    change Tendsto (fun t => g t * f t) _ _
    refine Filter.isBoundedUnder_le_mul_tendsto_zero ?_ hf
    exact ⟨‖g‖, eventually_map.2 (Eventually.of_forall fun t => g.norm_coe_le_norm t)⟩
  mul_mem_right' {f} g hf := by
    change Tendsto (fun t => f t * g t) _ _
    refine Filter.Tendsto.zero_mul_isBoundedUnder_le hf ?_
    exact ⟨‖g‖, eventually_map.2 (Eventually.of_forall fun t => g.norm_coe_le_norm t)⟩
  isClosed' := by
    convert ZeroAtInftyContinuousMap.isClosed_range_toBCF (α := T) (β := A) using 1
    ext g
    refine ⟨fun hg => ⟨⟨⟨⇑g, g.continuous⟩, hg⟩, BoundedContinuousFunction.ext fun _ => by
      rw [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.coe_mk]⟩, ?_⟩
    rintro ⟨f, rfl⟩
    change Tendsto (fun t => f.toBCF t) _ _
    simpa using zero_at_infty f

omit [Grading A] in
lemma mem_vanishingIdeal {g : T →ᵇ A} :
    g ∈ vanishingIdeal T A ↔ Tendsto g (cocompact T) (𝓝 0) := Iff.rfl

instance [Grading (T →ᵇ A)] [IsPointwiseGrading T A] : (vanishingIdeal T A).GradingInvariant where
  grading_mem {g} hg := by
    change Tendsto (fun t => grading g t) _ _
    simp_rw [Cb.grading_apply]
    have h := (continuous_grading (A := A)).tendsto 0
    rw [map_zero] at h
    exact h.comp hg

end Cb

namespace C0

variable {T : Type*} [TopologicalSpace T] {A : Type*} [NonUnitalCStarAlgebra A] [Grading A]
  [Grading (T →ᵇ A)] [Cb.IsPointwiseGrading T A]

/-- The inclusion `C₀(T, A) → C_b(T, A)`, a graded ⋆-homomorphism (vault
`function_algebras_are_graded`, item 5). -/
def toCb : C₀(T, A) →⋆ᵍ (T →ᵇ A) where
  toFun f := f.toBCF
  map_smul' _ _ := BoundedContinuousFunction.ext fun _ => by simp
  map_zero' := BoundedContinuousFunction.ext fun _ => by simp
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => by simp
  map_mul' _ _ := BoundedContinuousFunction.ext fun _ => by simp
  map_star' _ := BoundedContinuousFunction.ext fun _ => by simp
  map_grading' f := BoundedContinuousFunction.ext fun t => by
    rw [Cb.grading_apply, ZeroAtInftyContinuousMap.toBCF_apply,
      ZeroAtInftyContinuousMap.toBCF_apply, grading_apply]

@[simp] lemma toCb_apply (f : C₀(T, A)) (t : T) : toCb f t = f t :=
  ZeroAtInftyContinuousMap.toBCF_apply f t

lemma isometry_toCb : Isometry (toCb (T := T) (A := A)) :=
  ZeroAtInftyContinuousMap.isometry_toBCF

lemma norm_toCb (f : C₀(T, A)) : ‖toCb f‖ = ‖f‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

lemma toCb_injective : Function.Injective (toCb (T := T) (A := A)) :=
  ZeroAtInftyContinuousMap.toBCF_injective T A

lemma isClosed_range_toCb : IsClosed (Set.range (toCb (T := T) (A := A))) :=
  ZeroAtInftyContinuousMap.isClosed_range_toBCF

/-- The image of `C₀(T, A)` in `C_b(T, A)` is the closed graded ideal of functions vanishing at
infinity. -/
lemma range_toCb : Set.range (toCb (T := T) (A := A)) = (Cb.vanishingIdeal T A : Set (T →ᵇ A)) := by
  ext g
  refine ⟨?_, fun hg => ⟨⟨⟨⇑g, g.continuous⟩, (Cb.mem_vanishingIdeal.1 hg :)⟩,
    BoundedContinuousFunction.ext fun _ => by rw [toCb_apply, ZeroAtInftyContinuousMap.coe_mk]⟩⟩
  rintro ⟨f, rfl⟩
  change Tendsto (fun t => toCb f t) _ _
  simpa using zero_at_infty f

end C0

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
