/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.AsymptoticAlgebra
public import IndexTheory.CStarAlgebra.GradedSubalgebra
public import IndexTheory.CStarAlgebra.ClosedStarIdeal

@[expose] public section

/-!
# The graded C⋆-algebras `C₀(Y, A)` and `C_b(T, A)`

Vault: `statements/function_algebras_are_graded.md` (items 2–5, plain version).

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
* `C0.curry : C₀(X × Y, D) →⋆ᵍ C₀(X, C₀(Y, D))` and its inverse `C0.uncurry`.
* Graded ⋆-isomorphisms: `curryIso X Y D : C₀(X × Y, D) ≅ C₀(X, C₀(Y, D))`, `pullbackIso g` for a
  homeomorphism `g`, and `GradedIso.C0map e` (postcomposition).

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

## Deviations

* Proper maps are modelled by Mathlib's cocompact maps `CocompactMap Y' Y` (continuous maps with
  `g → ∞` at `∞`); `C0.properMap` produces one from `IsProperMap g`. No local compactness or
  Hausdorff hypotheses are needed anywhere, so they are omitted (the statements are more general).
-/

open scoped ZeroAtInfty BoundedContinuousFunction Topology

open Filter

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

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

namespace C0

variable {Y : Type*} [TopologicalSpace Y]

/-! #### Norms and compact sets -/

lemma norm_apply_le {Z : Type*} [NormedAddCommGroup Z] (f : C₀(Y, Z)) (y : Y) : ‖f y‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm y

lemma norm_le_of_forall {Z : Type*} [NormedAddCommGroup Z] {f : C₀(Y, Z)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ‖f y‖ ≤ C) :
    ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

/-- Evaluation at a point is continuous on `C₀(Y, Z)`. -/
lemma continuous_eval_const {Z : Type*} [NormedAddCommGroup Z] (y : Y) :
    Continuous fun f : C₀(Y, Z) => f y :=
  ((ZeroAtInftyContinuousMap.isometry_toBCF (α := Y) (β := Z)).continuous.eval_const y :)

/-- For `f ∈ C₀(Z, D)` and `ε > 0` there is a compact set outside which `‖f‖ < ε`. -/
lemma exists_compact_norm_lt {Z D : Type*} [TopologicalSpace Z] [NormedAddCommGroup D]
    (f : C₀(Z, D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Set Z, IsCompact Q ∧ ∀ p ∉ Q, ‖f p‖ < ε := by
  obtain ⟨Q, hQ, hQf⟩ := (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).1
    (ZeroAtInftyContinuousMapClass.zero_at_infty f) ε hε
  exact ⟨Q, hQ, fun p hp => by simpa [dist_zero_right] using hQf p hp⟩

/-- Postcomposition with a bijective graded ⋆-homomorphism is bijective on `C₀`. -/
lemma map_bijective {Y : Type*} [TopologicalSpace Y] {X X' : Type*} [NonUnitalCStarAlgebra X]
    [Grading X] [NonUnitalCStarAlgebra X'] [Grading X'] (κ : X →⋆ᵍ X')
    (hκ : Function.Bijective κ) : Function.Bijective (map (Y := Y) κ) :=
  ⟨fun _ _ h => ZeroAtInftyContinuousMap.ext fun y => hκ.1 (DFunLike.congr_fun h y),
    fun h => ⟨map (gradedHomInv κ hκ) h,
      ZeroAtInftyContinuousMap.ext fun y => apply_gradedHomInv κ hκ (h y)⟩⟩

/-! ### Currying `C₀(X × Y, D) ≅ C₀(X, C₀(Y, D))` -/

section Curry

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup D]

/-- The slice `y ↦ f(x, y)` of `f ∈ C₀(X × Y, D)`, in `C₀(Y, D)`. -/
def slice (f : C₀(X × Y, D)) (x : X) : C₀(Y, D) where
  toFun y := f (x, y)
  continuous_toFun := f.continuous.comp (Continuous.prodMk_right x)
  zero_at_infty' := by
    refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
    obtain ⟨Q, hQ, hQf⟩ := exists_compact_norm_lt f hε
    refine ⟨Prod.snd '' Q, hQ.image continuous_snd, fun y hy => ?_⟩
    have : (x, y) ∉ Q := fun h => hy ⟨_, h, rfl⟩
    simpa using hQf _ this

@[simp] lemma slice_apply (f : C₀(X × Y, D)) (x : X) (y : Y) : slice f x y = f (x, y) := rfl

/-- `x ↦ f(x, ·)` is continuous for the supremum norm. -/
lemma continuous_slice (f : C₀(X × Y, D)) : Continuous (slice f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨Q, hQ, hQf⟩ := exists_compact_norm_lt f (show 0 < ε / 4 by positivity)
  have hL : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ Prod.snd '' Q, dist (f (x, y)) (f (x₀, y)) < ε / 2 := by
    refine hL.eventually_forall_of_forall_eventually fun y _ => ?_
    have h1 : ∀ᶠ z : X × Y in 𝓝 (x₀, y), dist (f z) (f (x₀, y)) < ε / 4 :=
      Metric.tendsto_nhds.1 (f.continuous.tendsto (x₀, y)) _ (by positivity)
    have h2 : ∀ᶠ z : X × Y in 𝓝 (x₀, y), dist (f (x₀, z.2)) (f (x₀, y)) < ε / 4 :=
      Metric.tendsto_nhds.1 (((f.continuous.comp (Continuous.prodMk_right x₀)).comp
        continuous_snd).tendsto (x₀, y)) _ (by positivity)
    filter_upwards [h1, h2] with z hz1 hz2
    calc dist (f (z.1, z.2)) (f (x₀, z.2))
        ≤ dist (f z) (f (x₀, y)) + dist (f (x₀, z.2)) (f (x₀, y)) := dist_triangle_right _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hz1 hz2
      _ = ε / 2 := by ring
  filter_upwards [hev] with x hx
  refine lt_of_le_of_lt (?_ : _ ≤ ε / 2) (by linarith)
  rw [dist_eq_norm]
  refine norm_le_of_forall (by positivity) fun y => ?_
  change ‖f (x, y) - f (x₀, y)‖ ≤ ε / 2
  rw [← dist_eq_norm]
  by_cases hy : y ∈ Prod.snd '' Q
  · exact (hx y hy).le
  · have hx1 : (x, y) ∉ Q := fun h => hy ⟨_, h, rfl⟩
    have hx2 : (x₀, y) ∉ Q := fun h => hy ⟨_, h, rfl⟩
    calc dist (f (x, y)) (f (x₀, y)) ≤ ‖f (x, y)‖ + ‖f (x₀, y)‖ := dist_le_norm_add_norm _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hQf _ hx1).le (hQf _ hx2).le
      _ = ε / 2 := by ring

/-- `x ↦ f(x, ·)` vanishes at infinity. -/
lemma tendsto_slice (f : C₀(X × Y, D)) : Tendsto (slice f) (cocompact X) (𝓝 0) := by
  refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
  obtain ⟨Q, hQ, hQf⟩ := exists_compact_norm_lt f (show 0 < ε / 2 by positivity)
  refine ⟨Prod.fst '' Q, hQ.image continuous_fst, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt (norm_le_of_forall (by positivity) fun y => ?_)
    (by linarith : ε / 2 < ε)
  have : (x, y) ∉ Q := fun h => hx ⟨_, h, rfl⟩
  exact (hQf _ this).le

/-- `f ↦ (x ↦ f(x, ·))` as a function `C₀(X × Y, D) → C₀(X, C₀(Y, D))`. -/
def curryFun (f : C₀(X × Y, D)) : C₀(X, C₀(Y, D)) where
  toFun := slice f
  continuous_toFun := continuous_slice f
  zero_at_infty' := tendsto_slice f

/-- `F ↦ ((x, y) ↦ F x y)` as a function `C₀(X, C₀(Y, D)) → C₀(X × Y, D)`. -/
def uncurryFun (F : C₀(X, C₀(Y, D))) : C₀(X × Y, D) where
  toFun p := F p.1 p.2
  continuous_toFun := by
    have hF : Continuous fun x => ZeroAtInftyContinuousMap.toBCF (F x) :=
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp F.continuous
    exact continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)
  zero_at_infty' := by
    refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
    obtain ⟨Q, hQ, hQf⟩ := exists_compact_norm_lt F hε
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (hQ.image F.continuous)
      (show 0 < ε / 2 by positivity)
    choose L hL hLf using fun g : C₀(Y, D) => exists_compact_norm_lt g (half_pos hε)
    refine ⟨Q ×ˢ ⋃ g ∈ t, L g, hQ.prod (ht.isCompact_biUnion fun g _ => hL g), fun p hp => ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hp1 : p.1 ∈ Q
    · have hp2 : p.2 ∉ ⋃ g ∈ t, L g := fun h => hp ⟨hp1, h⟩
      obtain ⟨g, hg, hFg⟩ := Set.mem_iUnion₂.1 (hcov ⟨p.1, hp1, rfl⟩)
      have hg2 : p.2 ∉ L g := fun h => hp2 (Set.mem_iUnion₂.2 ⟨g, hg, h⟩)
      calc ‖F p.1 p.2‖ = ‖(F p.1 - g) p.2 + g p.2‖ := by
            rw [sub_apply, sub_add_cancel]
        _ ≤ ‖(F p.1 - g) p.2‖ + ‖g p.2‖ := norm_add_le _ _
        _ ≤ ‖F p.1 - g‖ + ‖g p.2‖ := add_le_add (norm_apply_le _ _) le_rfl
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_lt (by rwa [← dist_eq_norm]) (hLf g _ hg2)
        _ = ε := by ring
    · exact lt_of_le_of_lt (norm_apply_le _ _) (hQf _ hp1)

end Curry

section CurryHom

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalCStarAlgebra D]
  [Grading D]

/-- Currying `C₀(X × Y, D) → C₀(X, C₀(Y, D))`, `f ↦ (x ↦ f(x, ·))`, a graded ⋆-homomorphism. -/
def curry : C₀(X × Y, D) →⋆ᵍ C₀(X, C₀(Y, D)) where
  toFun := curryFun
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma curry_apply_apply (f : C₀(X × Y, D)) (x : X) (y : Y) :
    curry f x y = f (x, y) := rfl

/-- Uncurrying `C₀(X, C₀(Y, D)) → C₀(X × Y, D)`, `F ↦ ((x, y) ↦ F x y)`, a graded
⋆-homomorphism. -/
def uncurry : C₀(X, C₀(Y, D)) →⋆ᵍ C₀(X × Y, D) where
  toFun := uncurryFun
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma uncurry_apply (F : C₀(X, C₀(Y, D))) (p : X × Y) : uncurry F p = F p.1 p.2 :=
  rfl

end CurryHom

end C0

/-! ### Graded ⋆-isomorphisms of function algebras -/

/-- `C₀(Y, ·)` applied to a graded ⋆-isomorphism (postcomposition, `C0.map`). -/
def _root_.IndexTheory.HilbertModules.GradedIso.C0map {A B Y : Type*}
    [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B] [Grading B]
    [TopologicalSpace Y] (e : GradedIso A B) :
    GradedIso C₀(Y, A) C₀(Y, B) where
  hom := C0.map e.hom
  inv := C0.map e.inv
  inv_comp_hom := (C0.map_comp _ _).symm.trans ((congrArg C0.map e.inv_comp_hom).trans C0.map_id)
  hom_comp_inv := (C0.map_comp _ _).symm.trans ((congrArg C0.map e.hom_comp_inv).trans C0.map_id)

section CurryIso

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalCStarAlgebra D]
  [Grading D]

variable (X Y D) in
/-- Currying as a graded ⋆-isomorphism `C₀(X × Y, D) ≅ C₀(X, C₀(Y, D))`. -/
def curryIso : GradedIso C₀(X × Y, D) C₀(X, C₀(Y, D)) where
  hom := C0.curry
  inv := C0.uncurry
  inv_comp_hom := GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  hom_comp_inv := GradedHom.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

end CurryIso

/-- The pullback `h ↦ h ∘ g` along a homeomorphism `g : Y' ≃ₜ Y`, as a graded ⋆-isomorphism
`C₀(Y, A) ≅ C₀(Y', A)` (inverse: pullback along `g⁻¹`). -/
def pullbackIso {Y Y' A : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    [NonUnitalCStarAlgebra A] [Grading A] (g : Y' ≃ₜ Y) : GradedIso C₀(Y, A) C₀(Y', A) where
  hom := C0.pullbackHomeomorph A g
  inv := C0.pullbackHomeomorph A g.symm
  inv_comp_hom := C0.pullbackHomeomorph_symm_comp g
  hom_comp_inv := C0.pullbackHomeomorph_comp_symm g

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

end IndexTheory.KTheory

end
