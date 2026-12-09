/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Conj
public import IndexTheory.CStarAlgebra.MaxGradedTensorMaps

@[expose] public section

/-!
# The Real structure on the maximal graded tensor product

Vault: `definitions/maximal_graded_tensor_product.md` (Real version: `τ(a ⊗̂ b) = τ_A a ⊗̂ τ_B b`),
`statements/maximal_graded_tensor_product_maps.md` (Real version of the universal property).

**Pilot** for the `Conj` encoding of Real structures. No new analytic input is needed: the Real
structure `A ⊗̂ B → Conj (A ⊗̂ B)` is the plain universal product map `MaxGradedTensor.lift` of the
`ℂ`-linear maps `a ↦ conj (τ_A a ⊗̂ 1)`, `b ↦ conj (1 ⊗̂ τ_B b)` into `Conj (Amb A B)`, corestricted
to `A ⊗̂ B`. Involutivity and Realness of product maps are instances of the plain uniqueness
theorem `MaxGradedTensor.hom_ext`.

## Main definitions and statements

* `MaxGradedTensor.instRealStructure`: the Real structure on `A ⊗̂ B`, with
  `realConj_tmul : τ (a ⊗̂ b) = τ a ⊗̂ τ b`.
* `MaxGradedTensor.isReal_lift`: the universal product map `m_{φ,ψ}` of Real `φ, ψ` is Real.
* `realStructureComplex`: `ℂ` with complex conjugation (vault `function_algebras`, item 1), and
  a check that `ℂ ⊗̂ ℂ` gets its Real structure by instance resolution.
-/

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj ComplexConjugate
open scoped MaxGradedTensor

universe uA uB

namespace MaxGradedTensor

open HilbertModules.MaxGradedTensor

variable {A : Type uA} {B : Type uB} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [Grading B] [RealStructure B]

/-- The conjugate-linear map `a ↦ τ_A a ⊗̂ 1` into the ambient algebra, as a `ℂ`-linear map. -/
def conjLeft : A →⋆ᵍ Conj (Amb A B) := (mapGraded (left A B)).comp RealStructure.conjHom

/-- The conjugate-linear map `b ↦ 1 ⊗̂ τ_B b` into the ambient algebra, as a `ℂ`-linear map. -/
def conjRight : B →⋆ᵍ Conj (Amb A B) := (mapGraded (right A B)).comp RealStructure.conjHom

lemma gradedCommute_conjLeft_conjRight :
    GradedHom.GradedCommute (conjLeft (A := A) (B := B)) conjRight :=
  gradedCommute_left_right.conj.comp _ _

/-- `τ_A ⊗̂ τ_B` with values in the ambient algebra: the plain universal product map. -/
def conjAmb : A ⊗̂ B →⋆ᵍ Conj (Amb A B) :=
  lift conjLeft conjRight gradedCommute_conjLeft_conjRight

lemma ofConj_conjAmb_tmul (a : A) (b : B) :
    ofConj (conjAmb (tmul a b)) = left A B (realConj a) * right A B (realConj b) := by
  rw [conjAmb, lift_tmul]; rfl

lemma conjAmb_mem (z : A ⊗̂ B) : ofConj (conjAmb z) ∈ subalgebra A B := by
  refine induction_on (P := fun z => ofConj (conjAmb z) ∈ subalgebra A B)
    (isClosed_subalgebra.preimage (continuous_ofConj.comp (continuous_lift _ _ _)))
    (fun a b => by rw [ofConj_conjAmb_tmul]; exact tmul_mem _ _) ?_ ?_ ?_ ?_ ?_ z
  · intro x y hx hy; rw [map_add, ofConj_add]; exact add_mem hx hy
  · rw [map_zero, ofConj_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_mul, ofConj_mul]; exact mul_mem hx hy
  · intro c x hx; rw [map_smul, ofConj_smul]; exact SMulMemClass.smul_mem _ hx
  · intro x hx; rw [map_star, ofConj_star]; exact star_mem hx

/-- The Real structure `τ_A ⊗̂ τ_B : A ⊗̂ B → Conj (A ⊗̂ B)`. -/
def conjHom : A ⊗̂ B →⋆ᵍ Conj (A ⊗̂ B) where
  toFun z := toConj ⟨ofConj (conjAmb z), conjAmb_mem z⟩
  map_smul' c z := Subtype.ext (congrArg ofConj (map_smul conjAmb c z))
  map_zero' := Subtype.ext (congrArg ofConj (map_zero conjAmb))
  map_add' x y := Subtype.ext (congrArg ofConj (map_add conjAmb x y))
  map_mul' x y := Subtype.ext (congrArg ofConj (map_mul conjAmb x y))
  map_star' x := Subtype.ext (congrArg ofConj (map_star conjAmb x))
  map_grading' x := Subtype.ext (congrArg ofConj (conjAmb.map_grading x))

lemma ofConj_conjHom_tmul (a : A) (b : B) :
    ofConj (conjHom (tmul a b)) = tmul (realConj a) (realConj b) :=
  Subtype.ext (ofConj_conjAmb_tmul a b)

/-- `τ̄ ∘ τ = id`: both sides are graded ⋆-homomorphisms `A ⊗̂ B → A ⊗̂ B` that agree on
elementary tensors (plain uniqueness, `hom_ext`). -/
lemma conjConj_comp_conjHom :
    conjConj.comp ((mapGraded (conjHom (A := A) (B := B))).comp conjHom) =
      GradedHom.id (A ⊗̂ B) :=
  hom_ext fun a b => by
    change ofConj (conjHom (ofConj (conjHom (tmul a b)))) = tmul a b
    rw [ofConj_conjHom_tmul, ofConj_conjHom_tmul, realConj_realConj, realConj_realConj]

/-- The Real structure on `A ⊗̂ B` (vault `maximal_graded_tensor_product`, Real version). -/
instance instRealStructure : RealStructure (A ⊗̂ B) :=
  RealStructure.ofHom conjHom conjConj_comp_conjHom

@[simp] lemma realConj_tmul (a : A) (b : B) :
    realConj (tmul a b) = tmul (realConj a) (realConj b) :=
  ofConj_conjHom_tmul a b

/-- Vault `maximal_graded_tensor_product_maps` (Real version): the universal product map of Real
graded ⋆-homomorphisms is Real. Both `m̄ ∘ τ` and `τ ∘ m` are `ℂ`-linear maps `A ⊗̂ B → C̄` that
agree on elementary tensors. -/
theorem isReal_lift {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] [RealStructure C]
    {φ : A →⋆ᵍ C} {ψ : B →⋆ᵍ C} (h : GradedHom.GradedCommute φ ψ) (hφ : φ.IsReal)
    (hψ : ψ.IsReal) : (lift φ ψ h).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| hom_ext fun a b => by
    apply ofConj_injective
    change lift φ ψ h (realConj (tmul a b)) = realConj (lift φ ψ h (tmul a b))
    rw [realConj_tmul, lift_tmul, lift_tmul, realConj_mul, hφ, hψ]

end MaxGradedTensor

/-! ### Example: `ℂ` with complex conjugation -/

/-- Complex conjugation `ℂ → ℂ̄`, a `ℂ`-linear ⋆-homomorphism. -/
def complexConjHom : ℂ →⋆ᵍ Conj ℂ where
  toFun z := toConj (conj z)
  map_smul' c z := by
    apply ofConj_injective
    change conj (c * z) = conj c * conj z
    exact map_mul _ _ _
  map_zero' := by apply ofConj_injective; exact map_zero (starRingEnd ℂ)
  map_add' x y := by apply ofConj_injective; exact map_add (starRingEnd ℂ) x y
  map_mul' x y := by apply ofConj_injective; exact map_mul (starRingEnd ℂ) x y
  map_star' x := rfl
  map_grading' _ := rfl

/-- The Real structure of `ℂ` (vault `function_algebras`, item 1): complex conjugation. -/
instance realStructureComplex : RealStructure ℂ where
  conjHom := complexConjHom
  conjHom_conjHom z := Complex.conj_conj z

/-! ### Instance check: `ℂ ⊗̂ ℂ` -/

example : RealStructure (ℂ ⊗̂ ℂ) := inferInstance

example (z w : ℂ) :
    realConj (HilbertModules.MaxGradedTensor.tmul z w) =
      HilbertModules.MaxGradedTensor.tmul (starRingEnd ℂ z) (starRingEnd ℂ w) := by
  rw [MaxGradedTensor.realConj_tmul]; rfl

end IndexTheory.Real
