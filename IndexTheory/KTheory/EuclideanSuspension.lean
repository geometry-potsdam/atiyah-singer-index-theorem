/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.FunctionAlgebrasC0
public import IndexTheory.HilbertModules.FunctionModules
public import IndexTheory.KTheory.Suspension
public import IndexTheory.KTheory.CompactsAlgebra
public import IndexTheory.Analysis.ExteriorAlgebra
public import Mathlib.Order.Interval.Set.IsoIoo

@[expose] public section

/-!
# Euclidean suspensions: `C₀(ℝ², C) ≅ S(S C)`

Vault: the suspension `SA` of `definitions/cone_and_suspension_algebras.md` (item 1); the
identification `SA ≅ C₀(ℝ, A)` (via `(0,1) ≅ ℝ`) is standard and used implicitly, not an item of
the vault. `statements/continuous_families_of_compacts.md` (item 2) and
`statements/standard_module_over_function_algebra.md` (items 1, 3) for `C₀(Y, 𝒦)`. Plain versions.
Campaign: Wave 6, step P3 (`K(C₀(ℝ², C)) ≅ K(S(S C))` and the `C₀(Y, 𝒦)` comparison).

## Main definitions

* `ESIso A B`: a graded ⋆-isomorphism, i.e. a pair of mutually inverse graded
  ⋆-homomorphisms; `ESIso.trans`, `ESIso.symm`, `ESIso.C0map` (`C₀(Y, ·)`), `ESIso.suspMap`
  (`S(·)`), and `ESIso.kEquiv : K A ≃+ K B`. The underlying K-equivalence of a pair of inverse
  graded ⋆-homomorphisms is `esKEquiv`.
* `esSigma : ℝ → [0,1]`, an open embedding with range `(0,1)`.
* `realSuspIso C : ESIso C₀(ℝ, C) (Suspension C)`, with `suspToReal C : SC → C₀(ℝ, C)`,
  `g ↦ g ∘ esSigma`, and its inverse `realToSusp C` (extension by zero).
* `curryIso X Y D : ESIso C₀(X × Y, D) C₀(X, C₀(Y, D))` (currying `esCurry`, `esUncurry`).
* `pullbackIso g : ESIso C₀(Y, A) C₀(Y', A)` for a homeomorphism `g : Y' ≃ₜ Y`.
* `esAppendHomeomorph k l : V k × V l ≃ₜ V (k + l)` (`appendVec`), and
  `euclideanCurryIso k l C : ESIso C₀(V (k + l), C) C₀(V k, C₀(V l, C))`.
* `euclideanSuspIso C : ESIso C₀(V 2, C) (Suspension (Suspension C))` and
  `euclideanSuspKEquiv C : K (C₀(V 2, C)) ≃+ K (Suspension (Suspension C))`.
* `C0compactsIso Y S B : ESIso C₀(Y, CompactsAlg B (S ⊗ B)) (CompactsAlg C₀(Y, B) (S ⊗ C₀(Y, B)))`
  (from `C0.homOfFamily`/`C0.familyOfHom`) and `C0compactsKEquiv`.

## Deviations

* Graded ⋆-isomorphisms are pairs of mutually inverse graded ⋆-homomorphisms (`ESIso`). The
  inverse directions `realToSusp` (extension by zero) and the inverse of `C0.homOfFamily` are
  obtained from bijectivity (`gradedHomInv`, as for `C0.famInv`), with characterizing lemmas
  (`realToSusp_apply_esSigma`).
* The homeomorphism `(0,1) ≅ ℝ` is Mathlib's `orderIsoIooNegOneOne` followed by `s ↦ (s+1)/2`;
  nothing depends on this choice.
-/

open scoped ZeroAtInfty Topology ComplexOrder

open Filter Set Topology

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

/-! ### Graded ⋆-isomorphisms -/

/-- A graded ⋆-isomorphism `A ≅ B`: a pair of mutually inverse graded ⋆-homomorphisms. -/
structure ESIso (A B : Type*) [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B]
    [Grading B] where
  /-- The forward graded ⋆-homomorphism. -/
  hom : A →⋆ᵍ B
  /-- The inverse graded ⋆-homomorphism. -/
  inv : B →⋆ᵍ A
  inv_comp_hom : inv.comp hom = GradedHom.id A
  hom_comp_inv : hom.comp inv = GradedHom.id B

namespace ESIso

variable {A B D : Type*} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B]
  [Grading B] [NonUnitalCStarAlgebra D] [Grading D]

@[simp] lemma inv_hom (e : ESIso A B) (a : A) : e.inv (e.hom a) = a :=
  DFunLike.congr_fun e.inv_comp_hom a

@[simp] lemma hom_inv (e : ESIso A B) (b : B) : e.hom (e.inv b) = b :=
  DFunLike.congr_fun e.hom_comp_inv b

/-- The identity graded ⋆-isomorphism. -/
def refl (A : Type*) [NonUnitalCStarAlgebra A] [Grading A] : ESIso A A :=
  ⟨GradedHom.id A, GradedHom.id A, rfl, rfl⟩

/-- The inverse graded ⋆-isomorphism. -/
def symm (e : ESIso A B) : ESIso B A := ⟨e.inv, e.hom, e.hom_comp_inv, e.inv_comp_hom⟩

/-- Composition of graded ⋆-isomorphisms. -/
def trans (e : ESIso A B) (f : ESIso B D) : ESIso A D where
  hom := f.hom.comp e.hom
  inv := e.inv.comp f.inv
  inv_comp_hom := GradedHom.ext fun a =>
    (congrArg e.inv (f.inv_hom (e.hom a))).trans (e.inv_hom a)
  hom_comp_inv := GradedHom.ext fun d =>
    (congrArg f.hom (e.hom_inv (f.inv d))).trans (f.hom_inv d)

@[simp] lemma trans_hom (e : ESIso A B) (f : ESIso B D) : (e.trans f).hom = f.hom.comp e.hom :=
  rfl

@[simp] lemma trans_inv (e : ESIso A B) (f : ESIso B D) : (e.trans f).inv = e.inv.comp f.inv :=
  rfl

/-- `C₀(Y, ·)` applied to a graded ⋆-isomorphism (postcomposition, `C0.map`). -/
def C0map {Y : Type*} [TopologicalSpace Y] (e : ESIso A B) : ESIso C₀(Y, A) C₀(Y, B) where
  hom := C0.map e.hom
  inv := C0.map e.inv
  inv_comp_hom := (C0.map_comp _ _).symm.trans ((congrArg C0.map e.inv_comp_hom).trans C0.map_id)
  hom_comp_inv := (C0.map_comp _ _).symm.trans ((congrArg C0.map e.hom_comp_inv).trans C0.map_id)

/-- The suspension `S(·)` applied to a graded ⋆-isomorphism (`Suspension.map`). -/
def suspMap {A B : Type u} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B]
    [Grading B] (e : ESIso A B) : ESIso (Suspension A) (Suspension B) where
  hom := Suspension.map e.hom
  inv := Suspension.map e.inv
  inv_comp_hom := (Suspension.map_comp _ _).symm.trans
    ((congrArg Suspension.map e.inv_comp_hom).trans Suspension.map_id)
  hom_comp_inv := (Suspension.map_comp _ _).symm.trans
    ((congrArg Suspension.map e.hom_comp_inv).trans Suspension.map_id)

end ESIso

/-- The isomorphism `K B ≃+ K C` induced by mutually inverse graded ⋆-homomorphisms
`φ : B → C`, `ψ : C → B` (`toFun = φ_*`, `invFun = ψ_*`). -/
def esKEquiv {B C : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Grading B] [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
    (φ : B →⋆ᵍ C) (ψ : C →⋆ᵍ B) (h1 : ψ.comp φ = GradedHom.id B)
    (h2 : φ.comp ψ = GradedHom.id C) : K B ≃+ K C where
  toFun := K.map φ
  invFun := K.map ψ
  left_inv x := (K.map_comp_apply ψ φ x).symm.trans
    ((congrArg (fun χ => K.map χ x) h1).trans (DFunLike.congr_fun K.map_id x))
  right_inv x := (K.map_comp_apply φ ψ x).symm.trans
    ((congrArg (fun χ => K.map χ x) h2).trans (DFunLike.congr_fun K.map_id x))
  map_add' := map_add _

@[simp] lemma esKEquiv_apply {B C : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] (φ : B →⋆ᵍ C) (ψ : C →⋆ᵍ B) (h1 : ψ.comp φ = GradedHom.id B)
    (h2 : φ.comp ψ = GradedHom.id C) (x : K B) : esKEquiv φ ψ h1 h2 x = K.map φ x := rfl

/-- The isomorphism of K-groups induced by a graded ⋆-isomorphism. -/
def ESIso.kEquiv {B C : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Grading B] [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
    (e : ESIso B C) : K B ≃+ K C :=
  esKEquiv e.hom e.inv e.inv_comp_hom e.hom_comp_inv

@[simp] lemma ESIso.kEquiv_apply {B C : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] (e : ESIso B C) (x : K B) : e.kEquiv x = K.map e.hom x := rfl

/-! ### Functions vanishing at infinity -/

/-- For `f ∈ C₀(Z, D)` and `ε > 0` there is a compact set outside which `‖f‖ < ε`. -/
lemma es_exists_compact_norm_lt {Z D : Type*} [TopologicalSpace Z] [NormedAddCommGroup D]
    (f : C₀(Z, D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Set Z, IsCompact Q ∧ ∀ p ∉ Q, ‖f p‖ < ε := by
  obtain ⟨Q, hQ, hQf⟩ := (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).1
    (ZeroAtInftyContinuousMapClass.zero_at_infty f) ε hε
  exact ⟨Q, hQ, fun p hp => by simpa [dist_zero_right] using hQf p hp⟩

/-! ### The open embedding `ℝ → [0,1]` with range `(0,1)` -/

/-- An order isomorphism `ℝ ≃ (0,1)` (`orderIsoIooNegOneOne` followed by `s ↦ (s+1)/2`). -/
def esOrderIso : ℝ ≃o Ioo (0 : ℝ) 1 :=
  (orderIsoIooNegOneOne ℝ).trans <| StrictMono.orderIsoOfSurjective
    (fun s : Ioo (-1 : ℝ) 1 => (⟨((s : ℝ) + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩ :
      Ioo (0 : ℝ) 1))
    (fun a b h => by
      change ((a : ℝ) + 1) / 2 < ((b : ℝ) + 1) / 2
      have : (a : ℝ) < b := h
      linarith)
    (fun t => ⟨⟨2 * (t : ℝ) - 1, by linarith [t.2.1], by linarith [t.2.2]⟩,
      Subtype.ext (by change (2 * (t : ℝ) - 1 + 1) / 2 = t; ring)⟩)

/-- The open embedding `ℝ → [0,1]` with range `(0,1)`. -/
def esSigma (x : ℝ) : unitInterval := inclusion Ioo_subset_Icc_self (esOrderIso x)

lemma coe_esSigma (x : ℝ) : (esSigma x : ℝ) = esOrderIso x := rfl

lemma isOpenEmbedding_esSigma : IsOpenEmbedding esSigma :=
  (IsOpenEmbedding.inclusion Ioo_subset_Icc_self
    (isOpen_Ioo.preimage continuous_subtype_val)).comp esOrderIso.toHomeomorph.isOpenEmbedding

lemma mem_range_esSigma {t : unitInterval} :
    t ∈ range esSigma ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (esOrderIso x).2
  · intro h
    refine ⟨esOrderIso.symm ⟨t, h⟩, Subtype.ext ?_⟩
    have e := congrArg Subtype.val (esOrderIso.apply_symm_apply ⟨(t : ℝ), h⟩)
    exact e

lemma mem_range_esSigma_of_ne {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    t ∈ range esSigma :=
  mem_range_esSigma.2 ⟨lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm),
    lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)⟩

lemma eq_zero_or_eq_one_of_notMem_range_esSigma {t : unitInterval} (ht : t ∉ range esSigma) :
    t = 0 ∨ t = 1 := by
  by_contra h
  exact ht (mem_range_esSigma_of_ne (fun h0 => h (Or.inl h0)) fun h1 => h (Or.inr h1))

lemma zero_notMem_range_esSigma : (0 : unitInterval) ∉ range esSigma := fun h =>
  lt_irrefl (0 : ℝ) (mem_range_esSigma.1 h).1

lemma one_notMem_range_esSigma : (1 : unitInterval) ∉ range esSigma := fun h =>
  lt_irrefl (1 : ℝ) (mem_range_esSigma.1 h).2

/-! ### `C₀(ℝ, C) ≅ SC` -/

section RealSusp

variable (C : Type u) [NonUnitalCStarAlgebra C] [Grading C]

variable {C} in
/-- `g ↦ g ∘ esSigma`, as a function `SC → C₀(ℝ, C)`. -/
def suspToRealFun (g : Suspension C) : C₀(ℝ, C) where
  toFun x := g (esSigma x)
  continuous_toFun :=
    (GradedSubalgebra.continuous_coe _ g).comp isOpenEmbedding_esSigma.continuous
  zero_at_infty' := by
    refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
    have hZ : IsClosed {t : unitInterval | ε ≤ ‖g t‖} :=
      isClosed_le continuous_const (continuous_norm.comp (GradedSubalgebra.continuous_coe _ g))
    have hsub : {t : unitInterval | ε ≤ ‖g t‖} ⊆ range esSigma := fun t ht =>
      mem_range_esSigma_of_ne
        (by
          rintro rfl
          change ε ≤ ‖g 0‖ at ht
          rw [Suspension.apply_zero, norm_zero] at ht
          linarith)
        (by
          rintro rfl
          change ε ≤ ‖g 1‖ at ht
          rw [Suspension.apply_one, norm_zero] at ht
          linarith)
    refine ⟨esSigma ⁻¹' {t | ε ≤ ‖g t‖},
      isOpenEmbedding_esSigma.isInducing.isCompact_preimage' hZ.isCompact hsub, fun x hx => ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_not_ge hx

@[simp] lemma suspToRealFun_apply (g : Suspension C) (x : ℝ) :
    suspToRealFun g x = g (esSigma x) := rfl

/-- `SC → C₀(ℝ, C)`, `g ↦ g ∘ esSigma` (the identification `SA ≅ C₀(ℝ, A)` via `(0,1) ≅ ℝ`). -/
def suspToReal : Suspension C →⋆ᵍ C₀(ℝ, C) where
  toFun := suspToRealFun
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_grading' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma suspToReal_apply (g : Suspension C) (x : ℝ) :
    suspToReal C g x = g (esSigma x) := rfl

lemma suspToReal_injective : Function.Injective (suspToReal C) := fun g g' h =>
  Suspension.ext fun t => by
    by_cases ht : t ∈ range esSigma
    · obtain ⟨x, rfl⟩ := ht
      exact DFunLike.congr_fun h x
    · rcases eq_zero_or_eq_one_of_notMem_range_esSigma ht with rfl | rfl
      · rw [Suspension.apply_zero, Suspension.apply_zero]
      · rw [Suspension.apply_one, Suspension.apply_one]

omit [Grading C] in
variable {C} in
/-- The extension by zero of `f ∈ C₀(ℝ, C)` along `esSigma` is continuous on `[0,1]`. -/
lemma continuous_extend_esSigma (f : C₀(ℝ, C)) :
    Continuous (Function.extend esSigma f 0) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t ∈ range esSigma
  · obtain ⟨x, rfl⟩ := ht
    rw [← isOpenEmbedding_esSigma.continuousAt_iff]
    have h : Function.extend esSigma f 0 ∘ esSigma = f :=
      funext fun y => isOpenEmbedding_esSigma.injective.extend_apply f 0 y
    rw [h]
    exact f.continuous.continuousAt
  · have h0 : Function.extend esSigma f 0 t = 0 := by
      rw [Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact ht ⟨x, rfl⟩), Pi.zero_apply]
    change Tendsto _ (𝓝 t) (𝓝 _)
    rw [h0]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨Q, hQ, hQf⟩ := es_exists_compact_norm_lt f hε
    have hK : IsClosed (esSigma '' Q) := (hQ.image isOpenEmbedding_esSigma.continuous).isClosed
    have htK : t ∉ esSigma '' Q := fun ⟨x, _, hx⟩ => ht ⟨x, hx⟩
    filter_upwards [hK.isOpen_compl.mem_nhds htK] with s hs
    rw [dist_zero_right]
    by_cases hs' : s ∈ range esSigma
    · obtain ⟨y, rfl⟩ := hs'
      rw [isOpenEmbedding_esSigma.injective.extend_apply]
      exact hQf y fun hy => hs ⟨y, hy, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact hs' ⟨x, rfl⟩), Pi.zero_apply,
        norm_zero]
      exact hε

lemma suspToReal_surjective : Function.Surjective (suspToReal C) := fun f =>
  ⟨Suspension.of ⟨Function.extend esSigma f 0, continuous_extend_esSigma f⟩
    (by rw [ContinuousMap.coe_mk, Function.extend_apply' _ _ _ (by
          rintro ⟨x, hx⟩; exact zero_notMem_range_esSigma ⟨x, hx⟩), Pi.zero_apply])
    (by rw [ContinuousMap.coe_mk, Function.extend_apply' _ _ _ (by
          rintro ⟨x, hx⟩; exact one_notMem_range_esSigma ⟨x, hx⟩), Pi.zero_apply]),
    ZeroAtInftyContinuousMap.ext fun x => isOpenEmbedding_esSigma.injective.extend_apply f 0 x⟩

lemma suspToReal_bijective : Function.Bijective (suspToReal C) :=
  ⟨suspToReal_injective C, suspToReal_surjective C⟩

/-- `C₀(ℝ, C) → SC`, the inverse of `suspToReal` (extension by zero along `esSigma`). -/
def realToSusp : C₀(ℝ, C) →⋆ᵍ Suspension C :=
  gradedHomInv (suspToReal C) (suspToReal_bijective C)

@[simp] lemma suspToReal_realToSusp (f : C₀(ℝ, C)) : suspToReal C (realToSusp C f) = f :=
  apply_gradedHomInv _ _ f

@[simp] lemma realToSusp_suspToReal (g : Suspension C) : realToSusp C (suspToReal C g) = g :=
  gradedHomInv_apply _ _ g

/-- `realToSusp C f (esSigma x) = f x`. -/
lemma realToSusp_apply_esSigma (f : C₀(ℝ, C)) (x : ℝ) : realToSusp C f (esSigma x) = f x :=
  DFunLike.congr_fun (suspToReal_realToSusp C f) x

/-- `C₀(ℝ, C) ≅ SC`, `f ↦ f ∘ esSigma⁻¹` (extended by
zero), with inverse `g ↦ g ∘ esSigma`. The gradings are pointwise on both sides. -/
def realSuspIso : ESIso C₀(ℝ, C) (Suspension C) where
  hom := realToSusp C
  inv := suspToReal C
  inv_comp_hom := GradedHom.ext (suspToReal_realToSusp C)
  hom_comp_inv := GradedHom.ext (realToSusp_suspToReal C)

end RealSusp

/-! ### Currying `C₀(X × Y, D) ≅ C₀(X, C₀(Y, D))` -/

section Curry

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup D]

/-- The slice `y ↦ f(x, y)` of `f ∈ C₀(X × Y, D)`, in `C₀(Y, D)`. -/
def esSlice (f : C₀(X × Y, D)) (x : X) : C₀(Y, D) where
  toFun y := f (x, y)
  continuous_toFun := f.continuous.comp (Continuous.prodMk_right x)
  zero_at_infty' := by
    refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
    obtain ⟨Q, hQ, hQf⟩ := es_exists_compact_norm_lt f hε
    refine ⟨Prod.snd '' Q, hQ.image continuous_snd, fun y hy => ?_⟩
    have : (x, y) ∉ Q := fun h => hy ⟨_, h, rfl⟩
    simpa using hQf _ this

@[simp] lemma esSlice_apply (f : C₀(X × Y, D)) (x : X) (y : Y) : esSlice f x y = f (x, y) := rfl

/-- `x ↦ f(x, ·)` is continuous for the supremum norm. -/
lemma continuous_esSlice (f : C₀(X × Y, D)) : Continuous (esSlice f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨Q, hQ, hQf⟩ := es_exists_compact_norm_lt f (show 0 < ε / 4 by positivity)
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
  refine C0.norm_le_of_forall (by positivity) fun y => ?_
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
lemma tendsto_esSlice (f : C₀(X × Y, D)) : Tendsto (esSlice f) (cocompact X) (𝓝 0) := by
  refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
  obtain ⟨Q, hQ, hQf⟩ := es_exists_compact_norm_lt f (show 0 < ε / 2 by positivity)
  refine ⟨Prod.fst '' Q, hQ.image continuous_fst, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt (C0.norm_le_of_forall (by positivity) fun y => ?_)
    (by linarith : ε / 2 < ε)
  have : (x, y) ∉ Q := fun h => hx ⟨_, h, rfl⟩
  exact (hQf _ this).le

/-- `f ↦ (x ↦ f(x, ·))` as a function `C₀(X × Y, D) → C₀(X, C₀(Y, D))`. -/
def esCurryFun (f : C₀(X × Y, D)) : C₀(X, C₀(Y, D)) where
  toFun := esSlice f
  continuous_toFun := continuous_esSlice f
  zero_at_infty' := tendsto_esSlice f

/-- `F ↦ ((x, y) ↦ F x y)` as a function `C₀(X, C₀(Y, D)) → C₀(X × Y, D)`. -/
def esUncurryFun (F : C₀(X, C₀(Y, D))) : C₀(X × Y, D) where
  toFun p := F p.1 p.2
  continuous_toFun := by
    have hF : Continuous fun x => ZeroAtInftyContinuousMap.toBCF (F x) :=
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp F.continuous
    exact continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)
  zero_at_infty' := by
    refine (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).2 fun ε hε => ?_
    obtain ⟨Q, hQ, hQf⟩ := es_exists_compact_norm_lt F hε
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (hQ.image F.continuous)
      (show 0 < ε / 2 by positivity)
    choose L hL hLf using fun g : C₀(Y, D) => es_exists_compact_norm_lt g (half_pos hε)
    refine ⟨Q ×ˢ ⋃ g ∈ t, L g, hQ.prod (ht.isCompact_biUnion fun g _ => hL g), fun p hp => ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hp1 : p.1 ∈ Q
    · have hp2 : p.2 ∉ ⋃ g ∈ t, L g := fun h => hp ⟨hp1, h⟩
      obtain ⟨g, hg, hFg⟩ := mem_iUnion₂.1 (hcov ⟨p.1, hp1, rfl⟩)
      have hg2 : p.2 ∉ L g := fun h => hp2 (mem_iUnion₂.2 ⟨g, hg, h⟩)
      calc ‖F p.1 p.2‖ = ‖(F p.1 - g) p.2 + g p.2‖ := by
            rw [sub_apply, sub_add_cancel]
        _ ≤ ‖(F p.1 - g) p.2‖ + ‖g p.2‖ := norm_add_le _ _
        _ ≤ ‖F p.1 - g‖ + ‖g p.2‖ := add_le_add (C0.norm_apply_le _ _) le_rfl
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_lt (by rwa [← dist_eq_norm]) (hLf g _ hg2)
        _ = ε := by ring
    · exact lt_of_le_of_lt (C0.norm_apply_le _ _) (hQf _ hp1)

end Curry

section CurryHom

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalCStarAlgebra D]
  [Grading D]

/-- Currying `C₀(X × Y, D) → C₀(X, C₀(Y, D))`, `f ↦ (x ↦ f(x, ·))`, a graded ⋆-homomorphism. -/
def esCurry : C₀(X × Y, D) →⋆ᵍ C₀(X, C₀(Y, D)) where
  toFun := esCurryFun
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma esCurry_apply_apply (f : C₀(X × Y, D)) (x : X) (y : Y) :
    esCurry f x y = f (x, y) := rfl

/-- Uncurrying `C₀(X, C₀(Y, D)) → C₀(X × Y, D)`, `F ↦ ((x, y) ↦ F x y)`, a graded
⋆-homomorphism. -/
def esUncurry : C₀(X, C₀(Y, D)) →⋆ᵍ C₀(X × Y, D) where
  toFun := esUncurryFun
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma esUncurry_apply (F : C₀(X, C₀(Y, D))) (p : X × Y) : esUncurry F p = F p.1 p.2 :=
  rfl

variable (X Y D) in
/-- Currying as a graded ⋆-isomorphism `C₀(X × Y, D) ≅ C₀(X, C₀(Y, D))`. -/
def curryIso : ESIso C₀(X × Y, D) C₀(X, C₀(Y, D)) where
  hom := esCurry
  inv := esUncurry
  inv_comp_hom := GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  hom_comp_inv := GradedHom.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

end CurryHom

/-! ### Pullback along homeomorphisms -/

/-- The pullback `h ↦ h ∘ g` along a homeomorphism `g : Y' ≃ₜ Y`, as a graded ⋆-isomorphism
`C₀(Y, A) ≅ C₀(Y', A)` (inverse: pullback along `g⁻¹`). -/
def pullbackIso {Y Y' A : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    [NonUnitalCStarAlgebra A] [Grading A] (g : Y' ≃ₜ Y) : ESIso C₀(Y, A) C₀(Y', A) where
  hom := C0.pullbackHomeomorph A g
  inv := C0.pullbackHomeomorph A g.symm
  inv_comp_hom := C0.pullbackHomeomorph_symm_comp g
  hom_comp_inv := C0.pullbackHomeomorph_comp_symm g

/-! ### Euclidean spaces -/

section Euclidean

open IndexTheory.Analysis.Exterior

/-- `V k × V l ≃ₜ V (k + l)`, `(x, y) ↦ appendVec x y`. -/
def esAppendHomeomorph (k l : ℕ) : V k × V l ≃ₜ V (k + l) where
  toFun p := appendVec p.1 p.2
  invFun z :=
    (WithLp.toLp 2 fun i => z (Fin.castAdd l i), WithLp.toLp 2 fun j => z (Fin.natAdd k j))
  left_inv p := by
    ext i
    · exact appendVec_castAdd p.1 p.2 i
    · exact appendVec_natAdd p.1 p.2 i
  right_inv z := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact appendVec_castAdd _ _ a
    · exact appendVec_natAdd _ _ b
  continuous_toFun := by
    change Continuous fun p : V k × V l =>
      WithLp.toLp 2 (Fin.appendHomeomorph k l (p.1.ofLp, p.2.ofLp))
    fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma esAppendHomeomorph_apply (k l : ℕ) (p : V k × V l) :
    esAppendHomeomorph k l p = appendVec p.1 p.2 := rfl

/-- `ℝ ≃ₜ V 1`, `r ↦ (r)`. -/
def esLineHomeomorph : ℝ ≃ₜ V 1 where
  toFun r := WithLp.toLp 2 fun _ : Fin 1 => r
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by
    ext i
    rw [Subsingleton.elim i 0]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `ℝ × ℝ ≃ₜ V 2`, `(s, t) ↦ (s, t)`. -/
def esPlaneHomeomorph : ℝ × ℝ ≃ₜ V 2 :=
  (esLineHomeomorph.prodCongr esLineHomeomorph).trans (esAppendHomeomorph 1 1)

variable (C : Type u) [NonUnitalCStarAlgebra C] [Grading C]

/-- `C₀(V (k + l), C) ≅ C₀(V k, C₀(V l, C))`, `f ↦ (x ↦ (y ↦ f (appendVec x y)))`. -/
def euclideanCurryIso (k l : ℕ) : ESIso C₀(V (k + l), C) C₀(V k, C₀(V l, C)) :=
  (pullbackIso (esAppendHomeomorph k l)).trans (curryIso (V k) (V l) C)

@[simp] lemma euclideanCurryIso_hom_apply (k l : ℕ) (f : C₀(V (k + l), C)) (x : V k) (y : V l) :
    (euclideanCurryIso C k l).hom f x y = f (appendVec x y) := rfl

@[simp] lemma euclideanCurryIso_inv_apply (k l : ℕ) (F : C₀(V k, C₀(V l, C))) (x : V k)
    (y : V l) : (euclideanCurryIso C k l).inv F (appendVec x y) = F x y := by
  change F ((esAppendHomeomorph k l).symm (esAppendHomeomorph k l (x, y))).1
    ((esAppendHomeomorph k l).symm (esAppendHomeomorph k l (x, y))).2 = F x y
  rw [Homeomorph.symm_apply_apply]

/-- `C₀(V 2, C) ≅ C₀(ℝ, C₀(ℝ, C))`, `f ↦ (s ↦ (t ↦ f (s, t)))`. -/
def euclideanPlaneIso : ESIso C₀(V 2, C) C₀(ℝ, C₀(ℝ, C)) :=
  (pullbackIso esPlaneHomeomorph).trans (curryIso ℝ ℝ C)

/-- `C₀(ℝ², C) ≅ S(S C)`: currying `C₀(ℝ², C) ≅ C₀(ℝ, C₀(ℝ, C))` followed by
`C₀(ℝ, C₀(ℝ, C)) ≅ C₀(ℝ, SC) ≅ S(SC)` (twice `realSuspIso`). -/
def euclideanSuspIso : ESIso C₀(V 2, C) (Suspension (Suspension C)) :=
  (euclideanPlaneIso C).trans ((realSuspIso C).C0map.trans (realSuspIso (Suspension C)))

/-- The inverse of `euclideanSuspIso`: `g ↦ ((s, t) ↦ g(σ s)(σ t))`, `σ = esSigma`. -/
lemma euclideanSuspIso_inv_apply (g : Suspension (Suspension C)) (s t : ℝ) :
    (euclideanSuspIso C).inv g (esPlaneHomeomorph (s, t)) = g (esSigma s) (esSigma t) := by
  have h := esPlaneHomeomorph.symm_apply_apply (s, t)
  change g (esSigma (esPlaneHomeomorph.symm (esPlaneHomeomorph (s, t))).1)
    (esSigma (esPlaneHomeomorph.symm (esPlaneHomeomorph (s, t))).2) = _
  rw [h]

/-- `K(C₀(ℝ², C)) ≅ K(S(S C))`, induced by `euclideanSuspIso`. -/
def euclideanSuspKEquiv [PartialOrder C] [StarOrderedRing C] :
    K (C₀(V 2, C)) ≃+ K (Suspension (Suspension C)) :=
  (euclideanSuspIso C).kEquiv

end Euclidean

/-! ### `C₀(Y, 𝒦_B(S ⊗ B)) ≅ 𝒦_{C₀(Y, B)}(S ⊗ C₀(Y, B))` -/

section Compacts

variable (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (S : GHilb ℂ) (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B]

/-- Vault `standard_module_over_function_algebra`, item 3, and `continuous_families_of_compacts`,
item 2: `C₀(Y, 𝒦_B(S ⊗ B)) ≅ 𝒦_{C₀(Y,B)}(S ⊗ C₀(Y, B))`, `T ↦ Y_S⁻¹ M_T Y_S`
(`C0.homOfFamily`), with inverse `C0.familyOfHom`. -/
def C0compactsIso : ESIso C₀(Y, CompactsAlg B (S ⊗ᴴ[B] B))
    (CompactsAlg C₀(Y, B) (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B))) where
  hom := (CompactsAlg.of _ _).comp (C0.homOfFamily S (C0.map (CompactsAlg.to B _)))
  inv := (C0.map (CompactsAlg.of B _)).comp (C0.familyOfHom S (CompactsAlg.to _ _))
  inv_comp_hom := GradedHom.ext fun T => ZeroAtInftyContinuousMap.ext fun y =>
    congrArg (fun g => g y)
      (DFunLike.congr_fun (C0.familyOfHom_homOfFamily S (C0.map (CompactsAlg.to B _))) T)
  hom_comp_inv := GradedHom.ext fun T =>
    DFunLike.congr_fun (C0.homOfFamily_familyOfHom S (CompactsAlg.to _ _)) T

/-- `K(C₀(Y, 𝒦_B(S ⊗ B))) ≅ K(𝒦_{C₀(Y,B)}(S ⊗ C₀(Y, B)))`, induced by `C0compactsIso`. -/
def C0compactsKEquiv : K (C₀(Y, CompactsAlg B (S ⊗ᴴ[B] B))) ≃+
    K (CompactsAlg C₀(Y, B) (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B))) :=
  (C0compactsIso Y S B).kEquiv

/-- The codomain of `C0compactsKEquiv` uses the generic instances of `C₀(Y, B)` as a Hilbert
module over itself (those of `K (CompactsAlg B' (S ⊗ᴴ[B'] B'))` at `B' = C₀(Y, B)`). -/
example : (fun (B' : Type u) [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
      [Grading B'] => K (CompactsAlg B' (S ⊗ᴴ[B'] B'))) C₀(Y, B) =
    K (CompactsAlg C₀(Y, B) (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B))) := by
  with_reducible_and_instances rfl

example : K (C₀(Analysis.Exterior.V 2, CompactsAlg B (S ⊗ᴴ[B] B))) ≃+
    K (CompactsAlg C₀(Analysis.Exterior.V 2, B)
      (S ⊗ᴴ[C₀(Analysis.Exterior.V 2, B)] C₀(Analysis.Exterior.V 2, B))) :=
  C0compactsKEquiv (Analysis.Exterior.V 2) S B

end Compacts

end IndexTheory.KTheory

end
