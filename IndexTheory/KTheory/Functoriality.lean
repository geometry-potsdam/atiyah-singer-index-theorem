/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.KGroup
public import IndexTheory.KTheory.Suspension
public import IndexTheory.HilbertModules.InteriorTensorIso

@[expose] public section

/-!
# Functoriality and homotopy invariance of `K`

Vault: `definitions/induced_map_on_k_theory.md`, `statements/pushforward_respects_equivalence.md`,
`statements/functoriality_and_homotopy_invariance.md`, `definitions/graded_c_star_algebra.md`
(homotopies).

* `K.map ψ : K A →+ K B`, `ψ_*[E, φ] = [E ⊗_ψ B, φ ⊗ 1]`, for a graded ⋆-homomorphism `ψ : A → B`.
* `K.map_comp`, `K.map_id`: `(χ ∘ ψ)_* = χ_* ∘ ψ_*` and `(id_A)_* = id`.
* `GradedHom.Homotopy`, `GradedHom.Homotopic` and `K.map_eq_of_homotopic`: homotopic graded
  ⋆-homomorphisms induce the same map.

The cycle-level inputs are `Cycle.Equiv.pushforward` (vault `pushforward_respects_equivalence`),
`Cycle.pushforward_comp_iso` and `Cycle.pushforward_id_iso` (vault
`interior_tensor_product_isomorphisms`, parts 2 and 1, from the unitaries of
`HilbertModules/InteriorTensorIso.lean`) and `Cycle.pushforward_sum_iso`
(`Cycle.Iso.pushforwardSum`, `KTheory/Cycles.lean`). Everything on `K` is derived from them;
homotopy invariance follows the vault proof (a homotopy is a homomorphism `A → B[0,1]`, whose
pushforward is a concordance).
-/

set_option linter.unusedSectionVars false

noncomputable section

universe u

/-! ### Homotopies of graded ⋆-homomorphisms -/

namespace IndexTheory.HilbertModules.GradedHom

open IndexTheory.KTheory

variable {A B : Type*} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B] [Grading B]

/-- A **homotopy** from `ψ₀` to `ψ₁` (vault `graded_c_star_algebra`): a family `(ψ_s)_{s ∈ [0,1]}`
of graded ⋆-homomorphisms `A → B` with the given endpoints such that `s ↦ ψ_s(a)` is
norm-continuous for every `a ∈ A`. -/
structure Homotopy (ψ₀ ψ₁ : A →⋆ᵍ B) where
  /-- The family `s ↦ ψ_s`. -/
  toFun : unitInterval → A →⋆ᵍ B
  continuous_apply : ∀ a, Continuous fun s => toFun s a
  source : toFun 0 = ψ₀
  target : toFun 1 = ψ₁

/-- `ψ₀` and `ψ₁` are **homotopic**. -/
def Homotopic (ψ₀ ψ₁ : A →⋆ᵍ B) : Prop := Nonempty (Homotopy ψ₀ ψ₁)

namespace Homotopy

variable {ψ₀ ψ₁ : A →⋆ᵍ B}

/-- A homotopy as a graded ⋆-homomorphism `Ψ : A → B[0,1]`, `Ψ(a)(s) = ψ_s(a)`. -/
def toPath (h : Homotopy ψ₀ ψ₁) : A →⋆ᵍ C(unitInterval, B) where
  toFun a := ⟨fun s => h.toFun s a, h.continuous_apply a⟩
  map_smul' c a := by ext s; simp
  map_zero' := by ext s; simp
  map_add' a a' := by ext s; simp
  map_mul' a a' := by ext s; simp
  map_star' a := by ext s; simp [map_star]
  map_grading' a := by ext s; simp

@[simp] lemma toPath_apply (h : Homotopy ψ₀ ψ₁) (a : A) (s : unitInterval) :
    h.toPath a s = h.toFun s a := rfl

/-- `ev_t ∘ Ψ = ψ_t`. -/
lemma ev_comp_toPath (h : Homotopy ψ₀ ψ₁) (t : unitInterval) : (ev t).comp h.toPath = h.toFun t :=
  GradedHom.ext fun _ => rfl

end Homotopy

end IndexTheory.HilbertModules.GradedHom

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {A B C : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]

/-! ### Cycle-level statements -/

namespace Cycle

/-- Vault `interior_tensor_product_isomorphisms`, part 4: an isomorphism `U` of cycles induces the
isomorphism `U ⊗ 1` of their pushforwards. -/
def Iso.pushforward (ψ : A →⋆ᵍ B) {x y : Cycle A} (i : x.Iso y) :
    (x.pushforward ψ).Iso (y.pushforward ψ) where
  U := InteriorTensor.unitaryTensor (leftMulHom.comp ψ) i.U
  conj f u := (InteriorTensor.unitaryTensor_tensorOne (leftMulHom.comp ψ) i.U (x.op f) (y.op f)
    (fun e => (i.conj f e).symm) u).symm

/-- Vault `pushforward_respects_equivalence` ("moreover"): `ψ_*(x ⊕ y) ≅ ψ_* x ⊕ ψ_* y`. -/
lemma pushforward_sum_iso (ψ : A →⋆ᵍ B) (x y : Cycle A) :
    Nonempty (((x.sum y).pushforward ψ).Iso ((x.pushforward ψ).sum (y.pushforward ψ))) :=
  ⟨Iso.pushforwardSum ψ x y⟩

/-- `((E ⊗_ψ B) ⊗_χ C, (φ ⊗ 1) ⊗ 1) ≅ (E ⊗_{χψ} C, φ ⊗ 1)` by the unitary
`(e ⊗ b) ⊗ c ↦ e ⊗ χ(b) c`. -/
def Iso.pushforwardComp (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B) (x : Cycle A) :
    ((x.pushforward ψ).pushforward χ).Iso (x.pushforward (χ.comp ψ)) where
  U := InteriorTensor.compUnitary x.E χ ψ
  conj f u := (InteriorTensor.compUnitary_tensorOne χ ψ (x.op f) u).symm

/-- Vault `interior_tensor_product_isomorphisms`, part 2:
`((E ⊗_ψ B) ⊗_χ C, (φ ⊗ 1) ⊗ 1) ≅ (E ⊗_{χψ} C, φ ⊗ 1)`. -/
lemma pushforward_comp_iso (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B) (x : Cycle A) :
    Nonempty (((x.pushforward ψ).pushforward χ).Iso (x.pushforward (χ.comp ψ))) :=
  ⟨Iso.pushforwardComp χ ψ x⟩

/-- `(E ⊗_id A, φ ⊗ 1) ≅ (E, φ)` by the unitary `e ⊗ a ↦ e a`. -/
def Iso.pushforwardId (x : Cycle A) : (x.pushforward (GradedHom.id A)).Iso x where
  U := InteriorTensor.idUnitary A x.E
  conj f u := (InteriorTensor.idUnitary_tensorOne (x.op f) u).symm

/-- Vault `interior_tensor_product_isomorphisms`, part 1: `(E ⊗_id A, φ ⊗ 1) ≅ (E, φ)`. -/
lemma pushforward_id_iso (x : Cycle A) : Nonempty ((x.pushforward (GradedHom.id A)).Iso x) :=
  ⟨Iso.pushforwardId x⟩

/-- Vault `pushforward_respects_equivalence`: `x ∼ x'` implies `ψ_* x ∼ ψ_* x'`. An isomorphism
`U` is sent to `U ⊗ 1`. A concordance `x̃` over `A[0,1]` is sent to the concordance
`ψ[0,1]_* x̃` over `B[0,1]`, whose endpoints are
`(ev_t)_* ψ[0,1]_* x̃ ≅ (ev_t ∘ ψ[0,1])_* x̃ = (ψ ∘ ev_t)_* x̃ ≅ ψ_* (ev_t)_* x̃`. -/
lemma Equiv.pushforward (ψ : A →⋆ᵍ B) {x y : Cycle A} (h : Cycle.Equiv x y) :
    Cycle.Equiv (x.pushforward ψ) (y.pushforward ψ) := by
  induction h with
  | refl x => exact Equiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y h =>
    cases h with
    | iso i =>
      obtain ⟨i⟩ := i
      exact Equiv.of_iso ⟨i.pushforward ψ⟩
    | concordance c =>
      have key : ∀ t : unitInterval, Nonempty
          ((Concordance.endpoint (c.pushforward (IntervalAlgebra.map ψ)) t).Iso
            ((c.endpoint t).pushforward ψ)) := fun t => by
        obtain ⟨i⟩ := pushforward_comp_iso (ev t) (IntervalAlgebra.map ψ) c
        obtain ⟨j⟩ := pushforward_comp_iso ψ (ev t) c
        have e : (ev t).comp (IntervalAlgebra.map ψ) = ψ.comp (ev t) := GradedHom.ext fun _ => rfl
        rw [e] at i
        exact ⟨i.trans j.symm⟩
      exact Equiv.of_concordance (c.pushforward (IntervalAlgebra.map ψ)) (key 0) (key 1)

end Cycle

/-! ### The induced map -/

namespace K

/-- The **induced map** `ψ_* : K(A) → K(B)`, `ψ_*[E, φ] = [E ⊗_ψ B, φ ⊗ 1]` (vault
`induced_map_on_k_theory`); a group homomorphism by `functoriality_and_homotopy_invariance`,
part 1. -/
def map (ψ : A →⋆ᵍ B) : K A →+ K B :=
  AddMonoidHom.mk'
    (Quotient.lift (fun x => mk (x.pushforward ψ)) fun _ _ h =>
      mk_eq_mk.2 (Cycle.Equiv.pushforward ψ h))
    fun a b => by
      induction a using K.ind with | h x => ?_
      induction b using K.ind with | h y => ?_
      exact mk_eq_mk.2 (.of_iso (Cycle.pushforward_sum_iso ψ x y))

@[simp] lemma map_mk (ψ : A →⋆ᵍ B) (x : Cycle A) : map ψ (mk x) = mk (x.pushforward ψ) := rfl

/-- Vault `functoriality_and_homotopy_invariance`, part 2: `(χ ∘ ψ)_* = χ_* ∘ ψ_*`. -/
lemma map_comp (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B) : map (χ.comp ψ) = (map χ).comp (map ψ) :=
  AddMonoidHom.ext fun a => by
    induction a using K.ind with | h x => ?_
    exact (mk_eq_mk.2 (.of_iso (Cycle.pushforward_comp_iso χ ψ x))).symm

lemma map_comp_apply (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B) (a : K A) :
    map (χ.comp ψ) a = map χ (map ψ a) := by
  rw [map_comp]; rfl

/-- Vault `functoriality_and_homotopy_invariance`, part 2: `(id_A)_* = id`. -/
@[simp] lemma map_id : map (GradedHom.id A) = AddMonoidHom.id (K A) :=
  AddMonoidHom.ext fun a => by
    induction a using K.ind with | h x => ?_
    exact mk_eq_mk.2 (.of_iso (Cycle.pushforward_id_iso x))

/-- The isomorphism `K A ≃+ K B` induced by a graded ⋆-isomorphism `A ≅ B`. -/
def congr (e : GradedIso A B) : K A ≃+ K B where
  toFun := map e.hom
  invFun := map e.inv
  left_inv a := by rw [← map_comp_apply, e.inv_comp_hom, map_id]; rfl
  right_inv b := by rw [← map_comp_apply, e.hom_comp_inv, map_id]; rfl
  map_add' := _root_.map_add _

@[simp] lemma congr_apply (e : GradedIso A B) (a : K A) : congr e a = map e.hom a := rfl

@[simp] lemma congr_symm_apply (e : GradedIso A B) (b : K B) :
    (congr e).symm b = map e.inv b := rfl

/-- Vault `functoriality_and_homotopy_invariance`, part 3: homotopic graded ⋆-homomorphisms induce
the same map. For a homotopy `(ψ_s)` with `Ψ : A → B[0,1]`, `Ψ_*(E, φ)` is a concordance from
`(ψ₀)_*(E, φ)` to `(ψ₁)_*(E, φ)` up to the endpoint isomorphisms
`(ev_t)_* Ψ_* ≅ (ev_t ∘ Ψ)_* = (ψ_t)_*`. -/
theorem map_eq_of_homotopic {ψ₀ ψ₁ : A →⋆ᵍ B} (h : ψ₀.Homotopic ψ₁) : map ψ₀ = map ψ₁ := by
  obtain ⟨h⟩ := h
  refine AddMonoidHom.ext fun a => ?_
  induction a using K.ind with | h x => ?_
  obtain ⟨i₀⟩ := Cycle.pushforward_comp_iso (ev 0) h.toPath x
  obtain ⟨i₁⟩ := Cycle.pushforward_comp_iso (ev 1) h.toPath x
  rw [h.ev_comp_toPath, h.source] at i₀
  rw [h.ev_comp_toPath, h.target] at i₁
  exact mk_eq_mk.2 (.of_concordance (x.pushforward h.toPath) ⟨i₀⟩ ⟨i₁⟩)

end K

end IndexTheory.KTheory

end
