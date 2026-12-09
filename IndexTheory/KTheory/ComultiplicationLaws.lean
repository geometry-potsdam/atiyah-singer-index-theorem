/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Comultiplication
public import IndexTheory.CStarAlgebra.MaxGradedTensorMaps

@[expose] public section

/-!
# Laws of the spectral comultiplication

Vault: `statements/spectral_comultiplication_laws.md`, `definitions/asymptotic_morphism.md`
(counit extension).

* `scalarCounit : 𝒮 → ℂ` is the counit `ε(f) = f(0)`.
* Counit identities, graded cocommutativity and coassociativity of `Δ`, in terms of the tensor
  maps of `CStarAlgebra/MaxGradedTensorMaps.lean`. Coassociativity is stated between the nested
  binary products (Lean has no simultaneous triple product).
* `counitExt ρ = ρ ∘ L_A ∘ (ε ⊗̂ id_A) : 𝒮 ⊗̂ A → D`, the **counit extension** of a graded
  ⋆-homomorphism `ρ : A → D`, with `counitExt ρ (f ⊗̂ a) = f(0) ρ(a)`. The target needs no unit.
  The already proved internal form of the counit identity is `gradedSum_counit`.
-/

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules SpectralAlgebra

/-- The counit `ε : 𝒮 → ℂ`, `ε(f) = f(0)`. -/
def scalarCounit : 𝒮 →⋆ᵍ ℂ := counit (C := ℂ)

@[simp] lemma scalarCounit_apply (f : 𝒮) : scalarCounit f = f 0 := by
  rw [scalarCounit, counit_apply, smul_eq_mul, mul_one]

/-- Graded ⋆-homomorphisms out of `𝒮` are determined by their values on `u` and `v`. -/
lemma gradedHom_ext_of_u_v {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] {F G : 𝒮 →⋆ᵍ C}
    (hu : F u = G u) (hv : F v = G v) : F = G :=
  GradedHom.ext fun f =>
    DFunLike.congr_fun
      (ext_of_u_v (ρ₁ := F.toNonUnitalStarAlgHom) (ρ₂ := G.toNonUnitalStarAlgHom) hu hv) f

lemma u_apply_zero : u 0 = 1 := by simp

lemma v_apply_zero : v 0 = 0 := by simp

/-- Vault `spectral_comultiplication_laws`, item 3: `(ε ⊗̂ id) Δ = id`. -/
theorem lid_comp_map_counit_comp_comul :
    (MaxGradedTensor.lid 𝒮).comp
      ((MaxGradedTensor.map scalarCounit (GradedHom.id 𝒮)).comp Δ) = GradedHom.id 𝒮 := by
  refine gradedHom_ext_of_u_v ?_ ?_
  · simp only [GradedHom.comp_apply]
    rw [comul_u, MaxGradedTensor.map_tmul, MaxGradedTensor.lid_tmul, scalarCounit_apply,
      u_apply_zero, one_smul]
  · simp only [GradedHom.comp_apply]
    rw [comul_v, map_add, map_add, MaxGradedTensor.map_tmul, MaxGradedTensor.map_tmul,
      MaxGradedTensor.lid_tmul, MaxGradedTensor.lid_tmul, scalarCounit_apply, scalarCounit_apply,
      u_apply_zero, v_apply_zero, one_smul, zero_smul, zero_add]

/-- Vault `spectral_comultiplication_laws`, item 3: `(id ⊗̂ ε) Δ = id`. -/
theorem rid_comp_map_counit_comp_comul :
    (MaxGradedTensor.rid 𝒮).comp
      ((MaxGradedTensor.map (GradedHom.id 𝒮) scalarCounit).comp Δ) = GradedHom.id 𝒮 := by
  refine gradedHom_ext_of_u_v ?_ ?_
  · simp only [GradedHom.comp_apply]
    rw [comul_u, MaxGradedTensor.map_tmul, MaxGradedTensor.rid_tmul, scalarCounit_apply,
      u_apply_zero, one_smul]
  · simp only [GradedHom.comp_apply]
    rw [comul_v, map_add, map_add, MaxGradedTensor.map_tmul, MaxGradedTensor.map_tmul,
      MaxGradedTensor.rid_tmul, MaxGradedTensor.rid_tmul, scalarCounit_apply, scalarCounit_apply,
      u_apply_zero, v_apply_zero, one_smul, zero_smul, add_zero]

/-- Vault `spectral_comultiplication_laws`, item 2: graded cocommutativity `σ Δ = Δ`. -/
theorem comm_comp_comul : (MaxGradedTensor.comm 𝒮 𝒮).comp Δ = Δ := by
  refine gradedHom_ext_of_u_v ?_ ?_
  · simp only [GradedHom.comp_apply]
    rw [comul_u, MaxGradedTensor.comm_tmul_of_isEven_left isEven_u]
  · simp only [GradedHom.comp_apply]
    rw [comul_v, map_add, MaxGradedTensor.comm_tmul_of_isEven_right _ isEven_u,
      MaxGradedTensor.comm_tmul_of_isEven_left isEven_u, add_comm]

/-- Vault `spectral_comultiplication_laws`, item 1: coassociativity
`(Δ ⊗̂ id) Δ = (id ⊗̂ Δ) Δ`, up to the associativity isomorphism. -/
theorem assoc_comp_map_comul_comp_comul :
    (MaxGradedTensor.assoc 𝒮 𝒮 𝒮).comp
        ((MaxGradedTensor.map Δ (GradedHom.id 𝒮)).comp Δ) =
      (MaxGradedTensor.map (GradedHom.id 𝒮) Δ).comp Δ := by
  -- both sides on elementary tensors, as explicit terms (unification through nested products is
  -- slow, so no rewriting under the nested product)
  have hL : ∀ f g : 𝒮, MaxGradedTensor.assoc 𝒮 𝒮 𝒮
      (MaxGradedTensor.map Δ (GradedHom.id 𝒮) (MaxGradedTensor.tmul f g)) =
      MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul (Δ f) g) := fun f g =>
    congrArg _ (MaxGradedTensor.map_tmul Δ (GradedHom.id 𝒮) f g)
  have hR : ∀ f g : 𝒮, MaxGradedTensor.map (GradedHom.id 𝒮) Δ (MaxGradedTensor.tmul f g) =
      MaxGradedTensor.tmul f (Δ g) := fun f g =>
    MaxGradedTensor.map_tmul (GradedHom.id 𝒮) Δ f g
  have hA : ∀ f g h : 𝒮, MaxGradedTensor.assoc 𝒮 𝒮 𝒮
      (MaxGradedTensor.tmul (MaxGradedTensor.tmul f g) h) =
      MaxGradedTensor.tmul f (MaxGradedTensor.tmul g h) := fun f g h =>
    MaxGradedTensor.assoc_tmul f g h
  refine gradedHom_ext_of_u_v ?_ ?_
  · change MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.map Δ (GradedHom.id 𝒮) (Δ u)) =
      MaxGradedTensor.map (GradedHom.id 𝒮) Δ (Δ u)
    refine (congrArg (fun z => MaxGradedTensor.assoc 𝒮 𝒮 𝒮
      (MaxGradedTensor.map Δ (GradedHom.id 𝒮) z)) comul_u).trans ?_
    refine (hL u u).trans ?_
    refine (congrArg (fun z => MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul z u))
      comul_u).trans ?_
    refine (hA u u u).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => MaxGradedTensor.map (GradedHom.id 𝒮) Δ z)
      comul_u).symm
    refine Eq.trans ?_ (hR u u).symm
    exact (congrArg (fun z => MaxGradedTensor.tmul u z) comul_u).symm
  · change MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.map Δ (GradedHom.id 𝒮) (Δ v)) =
      MaxGradedTensor.map (GradedHom.id 𝒮) Δ (Δ v)
    have h1 : MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.map Δ (GradedHom.id 𝒮) (Δ v)) =
        MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul (Δ v) u) +
          MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul (Δ u) v) :=
      (congrArg (fun z => MaxGradedTensor.assoc 𝒮 𝒮 𝒮
        (MaxGradedTensor.map Δ (GradedHom.id 𝒮) z)) comul_v).trans
        ((congrArg (MaxGradedTensor.assoc 𝒮 𝒮 𝒮) (map_add _ _ _)).trans
          ((map_add _ _ _).trans (congrArg₂ (· + ·) (hL v u) (hL u v))))
    have h2 : MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul (Δ v) u) =
        MaxGradedTensor.tmul v (MaxGradedTensor.tmul u u) +
          MaxGradedTensor.tmul u (MaxGradedTensor.tmul v u) :=
      (congrArg (fun z => MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul z u)) comul_v).trans
        ((congrArg (MaxGradedTensor.assoc 𝒮 𝒮 𝒮) (MaxGradedTensor.add_tmul _ _ _)).trans
          ((map_add _ _ _).trans (congrArg₂ (· + ·) (hA v u u) (hA u v u))))
    have h3 : MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul (Δ u) v) =
        MaxGradedTensor.tmul u (MaxGradedTensor.tmul u v) :=
      (congrArg (fun z => MaxGradedTensor.assoc 𝒮 𝒮 𝒮 (MaxGradedTensor.tmul z v)) comul_u).trans
        (hA u u v)
    have h4 : MaxGradedTensor.map (GradedHom.id 𝒮) Δ (Δ v) =
        MaxGradedTensor.tmul v (Δ u) + MaxGradedTensor.tmul u (Δ v) :=
      (congrArg (fun z => MaxGradedTensor.map (GradedHom.id 𝒮) Δ z) comul_v).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) (hR v u) (hR u v)))
    have h5 : MaxGradedTensor.tmul v (Δ u) = MaxGradedTensor.tmul v (MaxGradedTensor.tmul u u) :=
      congrArg (fun z => MaxGradedTensor.tmul v z) comul_u
    have h6 : MaxGradedTensor.tmul u (Δ v) =
        MaxGradedTensor.tmul u (MaxGradedTensor.tmul v u) +
          MaxGradedTensor.tmul u (MaxGradedTensor.tmul u v) :=
      (congrArg (fun z => MaxGradedTensor.tmul u z) comul_v).trans (MaxGradedTensor.tmul_add _ _ _)
    exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans ((add_assoc _ _ _).trans
      ((congrArg₂ (· + ·) h5 h6).symm.trans h4.symm)))

/-! ### The counit extension -/

section CounitExt

variable {A : Type*} {D : Type*} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra D]
  [Grading D]

/-- The **counit extension** `ρ^ε = ρ ∘ L_A ∘ (ε ⊗̂ id_A) : 𝒮 ⊗̂ A → D` of a graded
⋆-homomorphism `ρ : A → D` (vault `asymptotic_morphism`). -/
def counitExt (ρ : A →⋆ᵍ D) : MaxGradedTensor 𝒮 A →⋆ᵍ D :=
  ρ.comp ((MaxGradedTensor.lid A).comp (MaxGradedTensor.map scalarCounit (GradedHom.id A)))

@[simp] lemma counitExt_tmul (ρ : A →⋆ᵍ D) (f : 𝒮) (a : A) :
    counitExt ρ (MaxGradedTensor.tmul f a) = f 0 • ρ a := by
  rw [counitExt, GradedHom.comp_apply, GradedHom.comp_apply, MaxGradedTensor.map_tmul,
    MaxGradedTensor.lid_tmul, scalarCounit_apply, map_smul]
  rfl

/-- The counit identity in the form used for induced maps:
`ρ^ε ∘ (id ⊗̂ Φ) ∘ Δ = ρ ∘ Φ` for graded ⋆-homomorphisms `Φ : 𝒮 → A` and `ρ : A → D`. -/
theorem counitExt_comp_map_comp_comul (ρ : A →⋆ᵍ D) (Φ : 𝒮 →⋆ᵍ A) :
    (counitExt ρ).comp ((MaxGradedTensor.map (GradedHom.id 𝒮) Φ).comp Δ) = ρ.comp Φ := by
  refine gradedHom_ext_of_u_v ?_ ?_
  · simp only [GradedHom.comp_apply]
    rw [comul_u, MaxGradedTensor.map_tmul, counitExt_tmul]
    change u 0 • ρ (Φ u) = ρ (Φ u)
    rw [u_apply_zero, one_smul]
  · simp only [GradedHom.comp_apply]
    rw [comul_v, map_add, map_add, MaxGradedTensor.map_tmul, MaxGradedTensor.map_tmul,
      counitExt_tmul, counitExt_tmul]
    change v 0 • ρ (Φ u) + u 0 • ρ (Φ v) = ρ (Φ v)
    rw [u_apply_zero, v_apply_zero, one_smul, zero_smul, zero_add]

/-- Naturality of the counit extension in the target. -/
theorem comp_counitExt {D' : Type*} [NonUnitalCStarAlgebra D'] [Grading D'] (σ : D →⋆ᵍ D')
    (ρ : A →⋆ᵍ D) : σ.comp (counitExt ρ) = counitExt (σ.comp ρ) :=
  GradedHom.ext fun _ => rfl

end CounitExt

end IndexTheory.KTheory

end
