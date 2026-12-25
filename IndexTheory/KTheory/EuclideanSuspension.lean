/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.FunctionAlgebrasC0
public import IndexTheory.HilbertModules.FunctionModules
public import IndexTheory.KTheory.Functoriality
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

## Main definitions

* `esSigma : ℝ → [0,1]`, an open embedding with range `(0,1)`.
* `realSuspIso C : GradedIso C₀(ℝ, C) (Suspension C)`, with `suspToReal C : SC → C₀(ℝ, C)`,
  `g ↦ g ∘ esSigma`, and its inverse `realToSusp C` (extension by zero).
* `euclideanCurryIso k l C : GradedIso C₀(V (k + l), C) C₀(V k, C₀(V l, C))`, from `C0.curryIso` and
  the homeomorphism `Analysis.Exterior.appendHomeomorph k l : V k × V l ≃ₜ V (k + l)`.
* `euclideanSuspIso C : GradedIso C₀(V 2, C) (Suspension (Suspension C))` and
  `euclideanSuspKEquiv C : K (C₀(V 2, C)) ≃+ K (Suspension (Suspension C))`.
* `C0compactsIso Y S B`, the graded ⋆-isomorphism
  `C₀(Y, CompactsAlg B (S ⊗ B)) ≅ CompactsAlg C₀(Y, B) (S ⊗ C₀(Y, B))` (from
  `C0.homOfFamily`/`C0.familyOfHom`), and `C0compactsKEquiv`.

## Deviations

* Graded ⋆-isomorphisms are pairs of mutually inverse graded ⋆-homomorphisms (`GradedIso`). The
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

/-! ### Operations on graded ⋆-isomorphisms -/

/-- The suspension `S(·)` applied to a graded ⋆-isomorphism (`Suspension.map`). -/
def _root_.IndexTheory.HilbertModules.GradedIso.suspMap {A B : Type u}
    [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B] [Grading B]
    (e : GradedIso A B) : GradedIso (Suspension A) (Suspension B) where
  hom := Suspension.map e.hom
  inv := Suspension.map e.inv
  inv_comp_hom := (Suspension.map_comp _ _).symm.trans
    ((congrArg Suspension.map e.inv_comp_hom).trans Suspension.map_id)
  hom_comp_inv := (Suspension.map_comp _ _).symm.trans
    ((congrArg Suspension.map e.hom_comp_inv).trans Suspension.map_id)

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
    (isOpen_Ioo.preimage continuous_subtypeVal)).comp esOrderIso.toHomeomorph.isOpenEmbedding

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
    obtain ⟨Q, hQ, hQf⟩ := C0.exists_compact_norm_lt f hε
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
def realSuspIso : GradedIso C₀(ℝ, C) (Suspension C) where
  hom := realToSusp C
  inv := suspToReal C
  inv_comp_hom := GradedHom.ext (suspToReal_realToSusp C)
  hom_comp_inv := GradedHom.ext (realToSusp_suspToReal C)

end RealSusp

/-! ### Euclidean spaces -/

section Euclidean

open IndexTheory.Analysis.Exterior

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
  (esLineHomeomorph.prodCongr esLineHomeomorph).trans (appendHomeomorph 1 1)

variable (C : Type u) [NonUnitalCStarAlgebra C] [Grading C]

/-- `C₀(V (k + l), C) ≅ C₀(V k, C₀(V l, C))`, `f ↦ (x ↦ (y ↦ f (appendVec x y)))`. -/
def euclideanCurryIso (k l : ℕ) : GradedIso C₀(V (k + l), C) C₀(V k, C₀(V l, C)) :=
  (pullbackIso (appendHomeomorph k l)).trans (curryIso (V k) (V l) C)

@[simp] lemma euclideanCurryIso_hom_apply (k l : ℕ) (f : C₀(V (k + l), C)) (x : V k) (y : V l) :
    (euclideanCurryIso C k l).hom f x y = f (appendVec x y) := rfl

@[simp] lemma euclideanCurryIso_inv_apply (k l : ℕ) (F : C₀(V k, C₀(V l, C))) (x : V k)
    (y : V l) : (euclideanCurryIso C k l).inv F (appendVec x y) = F x y := by
  change F ((appendHomeomorph k l).symm (appendHomeomorph k l (x, y))).1
    ((appendHomeomorph k l).symm (appendHomeomorph k l (x, y))).2 = F x y
  rw [Homeomorph.symm_apply_apply]

/-- `C₀(V 2, C) ≅ C₀(ℝ, C₀(ℝ, C))`, `f ↦ (s ↦ (t ↦ f (s, t)))`. -/
def euclideanPlaneIso : GradedIso C₀(V 2, C) C₀(ℝ, C₀(ℝ, C)) :=
  (pullbackIso esPlaneHomeomorph).trans (curryIso ℝ ℝ C)

/-- `C₀(ℝ², C) ≅ S(S C)`: currying `C₀(ℝ², C) ≅ C₀(ℝ, C₀(ℝ, C))` followed by
`C₀(ℝ, C₀(ℝ, C)) ≅ C₀(ℝ, SC) ≅ S(SC)` (twice `realSuspIso`). -/
def euclideanSuspIso : GradedIso C₀(V 2, C) (Suspension (Suspension C)) :=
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
  K.congr (euclideanSuspIso C)

end Euclidean

/-! ### `C₀(Y, 𝒦_B(S ⊗ B)) ≅ 𝒦_{C₀(Y, B)}(S ⊗ C₀(Y, B))` -/

section Compacts

variable (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (S : GHilb ℂ) (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B]

/-- Vault `standard_module_over_function_algebra`, item 3, and `continuous_families_of_compacts`,
item 2: `C₀(Y, 𝒦_B(S ⊗ B)) ≅ 𝒦_{C₀(Y,B)}(S ⊗ C₀(Y, B))`, `T ↦ Y_S⁻¹ M_T Y_S`
(`C0.homOfFamily`), with inverse `C0.familyOfHom`. -/
def C0compactsIso : GradedIso C₀(Y, CompactsAlg B (S ⊗ᴴ[B] B))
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
  K.congr (C0compactsIso Y S B)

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
