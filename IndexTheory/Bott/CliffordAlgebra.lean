/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.GradedHilbertSpaces
public import IndexTheory.HilbertModules.TwistedIsometry
public import IndexTheory.Analysis.ExteriorAlgebra
public import IndexTheory.CStarAlgebra.GradedCommutant

@[expose] public section

/-!
# Clifford commutants and Clifford coefficient algebras

Vault: `definitions/clifford_coefficient_algebra.md` (item 1),
`definitions/clifford_coefficient_homomorphisms.md` (items 1–3, values),
`statements/clifford_coefficient_homomorphisms_properties.md` (item 1, values),
`definitions/clifford_orthogonal_action.md` (value level). Plain (complex) versions only.
Graded commutants (`GradedSubalgebra.gradedCommutant`) are defined in
`CStarAlgebra/GradedCommutant.lean`, twisted isometries and the coefficient homomorphisms
`coeffMap`, `coeffCompacts` in `HilbertModules/TwistedIsometry.lean`.

## Main definitions

* `ExtH m`: `Λ_m` as a graded Hilbert space (the carrier of `GHilb.exterior m`);
  `cliffOp m v = ĉ(v) = c₋(v)` in `𝓛_ℂ(Λ_m)`; `cliffTensor A F m v = ĉ(v) ⊗ 1` on `Λ_m ⊗ F`.
* `cliffCommutant A F m`, `cliffCompactsGen A F m` (commutant ∩ compacts) for any graded Hilbert
  `A`-module `F`; `cliffCompacts H A m = 𝒦^H_{m,A}` (`F = H ⊗ A`), `cliffCoeff A m = D_{m,A}`
  (`F = A`).
* `extUnitary g = Λ(g)` (even unitary of `Λ_m`), `extTensor A F g = Λ(g) ⊗ 1`, and
  `cliffRho A F g`: conjugation by `Λ(g) ⊗ 1` as a graded ⋆-homomorphism of
  `cliffCompactsGen A F m` (vault `ρ_g` on values; `cliffCompactsRho`, `cliffCoeffRho`).
* `pointUnitary A F : Λ_0 ⊗ F ≅ F` and `pointHom A = ε_A : A → D_{0,A}`.
* `cliffCoeffHom ψ m = id ⊗ ψ : D_{m,A} → D_{m,A'}`, the restriction of `coeffCompacts ψ Λ_m`.
* General `V`: `cliffBasis V`, `cliffOpV`, `cliffTensorV`, `cliffCompactsV H A V`,
  `cliffCoeffV A V`, `orthCoord ι`, `cliffRhoV A F ι`.

## Main statements

* `mem_cliffCommutant_iff`, `mem_cliffCommutant_iff_basis` (basis vectors suffice),
  `mem_cliffCompacts_iff`, `mem_cliffCoeff_iff`, `mem_cliffCompactsGen_dim_zero`.
* `extUnitary_conj_cliffOp`, `extTensor_conj_cliffTensor`: `Λ(g) ĉ(v) Λ(g)⁻¹ = ĉ(gv)`.
* `cliffRho_one`, `cliffRho_mul`, `cliffRho_bijective`; `pointHom_apply_tmul`,
  `pointHom_bijective`; `cliffCoeffHom_apply`, `cliffCoeffHom_apply_tmul`, `cliffCoeffHom_id`,
  `cliffCoeffHom_comp`, `cliffCoeffHom_comp_cliffRho`.

## Deviations

* The Clifford commutants are defined for `Λ_m ⊗ F` with an arbitrary graded Hilbert `A`-module
  `F` (`cliffCompactsGen`); `𝒦^H_{m,A}` and `D_{m,A}` are the abbreviations `F = H ⊗ A` and
  `F = A`. As in the vault's construction they are graded subalgebras of `𝓛_A(Λ_m ⊗ F)` (commutant
  in `𝓛` intersected with the compacts), all of whose elements are compact.
* `Λ_0` is `EuclideanSpace ℂ (Finset (Fin 0))`, not literally `ℂ`; `ε_A` uses the even unitary
  `Λ_0 ⊗ A ≅ A`, `ξ ⊗ b ↦ ξ(∅) b` (`pointUnitary`), and its value formula is
  `ε_A(a)(ξ ⊗ b) = ξ ⊗ a b`.
* Only the values of `ρ_ι`, `ε_A`, `id ⊗ ψ` are treated (maps between `D_{m,A}`, resp.
  `𝒦^H_{m,A}` for `ρ`); the function algebras `C₀(V, D_{V,A})` come in a later file.
* Isometries: only orthogonal transformations `g ∈ O(m)` of `ℝ^m` (and `ι ∈ O(V)`) are treated;
  `extMap` is only defined for `ℝ^m ≃ ℝ^m`, and an isometry `V ≃ V'` forces `dim V = dim V'`.
* `id ⊗ ψ`: see the deviations of `HilbertModules/TwistedIsometry.lean`. The value formula is
  stated as `(id ⊗ ψ)(T) ∘ (id ⊗ ψ) = (id ⊗ ψ) ∘ T` on `Λ_m ⊗ A` (`cliffCoeffHom_apply`). The
  family version on `𝒦^H_{m,A}` (properties item 3) is not part of this file.
* General `V` (DESIGN decision 4, change of model): `Λ_V := Λ_{dim V}` with
  `ĉ_V(v) := ĉ(b.repr v)` for the fixed orthonormal basis `b = stdOrthonormalBasis ℝ V`, and
  `Λ(ι) := Λ(b.repr ∘ ι ∘ b.repr⁻¹)` for `ι ∈ O(V)`. The commutant does not depend on `b`
  (`mem_cliffCommutant_iff_V`: it is the commutant of `{ĉ(w) ⊗ 1 | w ∈ ℝ^{dim V}}`).
-/

open scoped RightActions ComplexOrder TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory

open HilbertModules

/-! ### The Clifford operators `ĉ(v)` on `Λ_m` -/

namespace Bott

open KTheory

section CliffOp

open Analysis.Exterior (V stdVec)

variable {m : ℕ}

variable (m) in
/-- `Λ_m` as a graded Hilbert space (`γ e_I = (-1)^{|I|} e_I`): the carrier of
`GHilb.exterior m` (`coe_ghilbExterior`). -/
abbrev ExtH : Type := ScalarHilb (Analysis.Exterior.Λ m) (HilbGrading.exterior m)

variable (m) in
lemma coe_ghilbExterior : ((GHilb.exterior m : GHilb ℂ) : Type) = ExtH m := rfl

variable (m) in
/-- The grading of `GHilb.exterior m` is the grading operator `γ_Λ` of `ExteriorAlgebra`. -/
lemma exterior_toCLM : (HilbGrading.exterior m).toCLM = Analysis.Exterior.grading m :=
  ContinuousLinearMap.ext fun x => PiLp.ext fun I => by
    rw [HilbGrading.toCLM_apply, HilbGrading.exterior_apply, Analysis.Exterior.grading_apply]

variable (m) in
/-- Vault `clifford_coefficient_algebra`: the odd operator `ĉ(v) = c₋(v)` of
`exterior_algebra_operators`, as an adjointable operator on the graded Hilbert space `Λ_m`. -/
def cliffOp (v : V m) : 𝓛[ℂ](ExtH m) :=
  ScalarHilb.toAdjointable (HilbGrading.exterior m) (Analysis.Exterior.cMinus m v)

lemma cliffOp_apply (v : V m) (x : ExtH m) :
    cliffOp m v x = Analysis.Exterior.cMinus m v (show Analysis.Exterior.Λ m from x) := rfl

/-- `ĉ(v)` is odd. -/
theorem isOdd_cliffOp (v : V m) : IsOdd (cliffOp m v) := by
  rw [IsOdd, cliffOp, ScalarHilb.grading_toAdjointable, exterior_toCLM,
    Analysis.Exterior.grading_mul_cMinus, neg_mul, mul_assoc, Analysis.Exterior.grading_mul_self,
    mul_one, map_neg]

/-- `ĉ(v)⋆ = -ĉ(v)`. -/
theorem star_cliffOp (v : V m) : star (cliffOp m v) = -cliffOp m v := by
  rw [cliffOp, ← map_star, Analysis.Exterior.star_cMinus, map_neg]

lemma cliffOp_neg (v : V m) : cliffOp m (-v) = -cliffOp m v := by
  rw [cliffOp, map_neg, map_neg]
  rfl

lemma cliffOp_zero : cliffOp m 0 = 0 := by
  rw [cliffOp, map_zero, map_zero]

/-- `c₋(v) = ∑ⱼ vⱼ c₋(e_j)`. -/
lemma cMinus_eq_sum (v : V m) :
    Analysis.Exterior.cMinus m v =
      ∑ j, ((v j : ℝ) : ℂ) • Analysis.Exterior.cMinus m (stdVec j) := by
  simp only [Analysis.Exterior.cMinus, LinearMap.sub_apply, Analysis.Exterior.eps_stdVec,
    Analysis.Exterior.iota_stdVec, smul_sub, Finset.sum_sub_distrib]
  rfl

/-- `ĉ(v) = ∑ⱼ vⱼ ĉ(e_j)`. -/
lemma cliffOp_eq_sum (v : V m) : cliffOp m v = ∑ j, ((v j : ℝ) : ℂ) • cliffOp m (stdVec j) := by
  rw [cliffOp, cMinus_eq_sum, map_sum]
  simp only [map_smul]
  rfl

/-- On `ℝ⁰` every `ĉ(v)` vanishes. -/
lemma cliffOp_dim_zero (v : V 0) : cliffOp 0 v = 0 := by
  have : v = 0 := PiLp.ext fun i => i.elim0
  rw [this, cliffOp_zero]

end CliffOp

/-! ### Clifford commutants -/

section Commutant

open Analysis.Exterior (V stdVec)

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
variable (m : ℕ)

/-- `ĉ(v) ⊗ 1` on `Λ_m ⊗ F` (vault `clifford_coefficient_algebra`, item 1). -/
def cliffTensor (v : V m) : 𝓛[A](ExtH m ⊗ᴴ[A] F) := HilbTensor.tensorOne A (ExtH m) F (cliffOp m v)

variable {m}

/-- `ĉ(v) ⊗ 1` is odd. -/
theorem isOdd_cliffTensor (v : V m) : IsOdd (cliffTensor A F m v) :=
  (isOdd_cliffOp v).map _

/-- `(ĉ(v) ⊗ 1)⋆ = ĉ(-v) ⊗ 1 = -(ĉ(v) ⊗ 1)`. -/
theorem star_cliffTensor (v : V m) : star (cliffTensor A F m v) = cliffTensor A F m (-v) := by
  rw [cliffTensor, ← map_star, star_cliffOp, ← cliffOp_neg]
  rfl

lemma cliffTensor_neg (v : V m) : cliffTensor A F m (-v) = -cliffTensor A F m v := by
  rw [cliffTensor, cliffOp_neg, map_neg]
  rfl

lemma cliffTensor_eq_sum (v : V m) :
    cliffTensor A F m v = ∑ j, ((v j : ℝ) : ℂ) • cliffTensor A F m (stdVec j) := by
  rw [cliffTensor, cliffOp_eq_sum, map_sum]
  simp only [map_smul]
  rfl

lemma cliffTensor_dim_zero (v : V 0) : cliffTensor A F 0 v = 0 := by
  rw [cliffTensor, cliffOp_dim_zero, map_zero]

variable (m)

/-- The set `{ĉ(v) ⊗ 1 | v ∈ ℝ^m}` of odd operators on `Λ_m ⊗ F`. -/
def cliffSet : Set 𝓛[A](ExtH m ⊗ᴴ[A] F) := Set.range (cliffTensor A F m)

lemma cliffSet_homogeneous : ∀ s ∈ cliffSet A F m, IsEven s ∨ IsOdd s := by
  rintro _ ⟨v, rfl⟩
  exact Or.inr (isOdd_cliffTensor A F v)

lemma cliffSet_star : ∀ s ∈ cliffSet A F m, star s ∈ cliffSet A F m ∨ -star s ∈ cliffSet A F m := by
  rintro _ ⟨v, rfl⟩
  exact Or.inl ⟨-v, (star_cliffTensor A F v).symm⟩

/-- The graded commutant of `{ĉ(v) ⊗ 1}` in `𝓛_A(Λ_m ⊗ F)` (vault `graded_commutant_subalgebra`
applied to `clifford_coefficient_algebra`, item 1). -/
def cliffCommutant : GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] F) :=
  GradedSubalgebra.gradedCommutant (cliffSet A F m) (cliffSet_homogeneous A F m)
    (cliffSet_star A F m)

/-- The compact operators on `Λ_m ⊗ F` graded-commuting with all `ĉ(v) ⊗ 1`, a closed graded
⋆-subalgebra of `𝓛_A(Λ_m ⊗ F)` (vault `clifford_coefficient_algebra`, item 1, for an arbitrary
graded Hilbert `A`-module `F` in place of `H ⊗ A` resp. `A`). -/
def cliffCompactsGen : GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] F) :=
  (cliffCommutant A F m).infIdeal 𝒦[A](ExtH m ⊗ᴴ[A] F)


/-- Vault `clifford_coefficient_algebra`, item 1: `𝒦^H_{m,A}`, the compact operators on
`K^H = Λ_m ⊗ (H ⊗ A)` graded-commuting with all `ĉ(v) ⊗ 1`, `v ∈ ℝ^m`. -/
abbrev cliffCompacts (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (m : ℕ) :
    GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  cliffCompactsGen A (H ⊗ᴴ[A] A) m

/-- Vault `clifford_coefficient_algebra`, item 1: the Clifford coefficient algebra `D_{m,A}`, the
compact operators on `G = Λ_m ⊗ A` graded-commuting with all `ĉ(v) ⊗ 1`, `v ∈ ℝ^m`. -/
abbrev cliffCoeff : GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] A) := cliffCompactsGen A A m

variable {A F m}

lemma mem_cliffCommutant_iff_gradedCommutesWith {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F m ↔ ∀ v, GradedCommutesWith T (cliffTensor A F m v) :=
  ⟨fun h v => h _ ⟨v, rfl⟩, fun h _ ⟨v, hv⟩ => hv ▸ h v⟩

/-- Membership in the Clifford commutant: `T (ĉ(v) ⊗ 1) = (ĉ(v) ⊗ 1) ε(T)` for all `v`. -/
theorem mem_cliffCommutant_iff {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F m ↔
      ∀ v, T * cliffTensor A F m v = cliffTensor A F m v * grading T := by
  rw [mem_cliffCommutant_iff_gradedCommutesWith]
  exact forall_congr' fun v => GradedCommutesWith.iff_of_isOdd (isOdd_cliffTensor A F v)

/-- Vault `clifford_coefficient_algebra`, item 1 (parenthetical remark): it suffices to check the
standard basis vectors `e_j`. -/
theorem mem_cliffCommutant_iff_basis {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F m ↔
      ∀ j, T * cliffTensor A F m (stdVec j) = cliffTensor A F m (stdVec j) * grading T := by
  rw [mem_cliffCommutant_iff]
  refine ⟨fun h j => h _, fun h v => ?_⟩
  rw [cliffTensor_eq_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, h j]

lemma mem_cliffCompactsGen_iff {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCompactsGen A F m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] F) ∧
      ∀ v, T * cliffTensor A F m v = cliffTensor A F m v * grading T := by
  rw [cliffCompactsGen, GradedSubalgebra.mem_infIdeal, mem_cliffCommutant_iff, and_comm]

lemma mem_cliffCompactsGen_iff_basis {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCompactsGen A F m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] F) ∧
      ∀ j, T * cliffTensor A F m (stdVec j) = cliffTensor A F m (stdVec j) * grading T := by
  rw [cliffCompactsGen, GradedSubalgebra.mem_infIdeal, mem_cliffCommutant_iff_basis, and_comm]

/-- Membership in `𝒦^H_{m,A}`. -/
theorem mem_cliffCompacts_iff {H : GHilb ℂ} {T : 𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))} :
    T ∈ cliffCompacts H A m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ∧
      ∀ v, T * cliffTensor A _ m v = cliffTensor A _ m v * grading T :=
  mem_cliffCompactsGen_iff

/-- Membership in `D_{m,A}`. -/
theorem mem_cliffCoeff_iff {T : 𝓛[A](ExtH m ⊗ᴴ[A] A)} :
    T ∈ cliffCoeff A m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] A) ∧
      ∀ v, T * cliffTensor A A m v = cliffTensor A A m v * grading T :=
  mem_cliffCompactsGen_iff

/-- For `m = 0` the commutant condition is empty. -/
lemma mem_cliffCommutant_dim_zero (T : 𝓛[A](ExtH 0 ⊗ᴴ[A] F)) : T ∈ cliffCommutant A F 0 :=
  mem_cliffCommutant_iff.mpr fun v => by rw [cliffTensor_dim_zero, mul_zero, zero_mul]

lemma mem_cliffCompactsGen_dim_zero {T : 𝓛[A](ExtH 0 ⊗ᴴ[A] F)} :
    T ∈ cliffCompactsGen A F 0 ↔ T ∈ 𝒦[A](ExtH 0 ⊗ᴴ[A] F) :=
  ⟨fun h => h.2, fun h => ⟨mem_cliffCommutant_dim_zero T, h⟩⟩

end Commutant

/-! ### Orthogonal transformations -/

section Orthogonal

open Analysis.Exterior (V stdVec extMap)

variable {m : ℕ}

/-- `Λ(g)` (`extMap g` of `ExteriorAlgebra`) as an even unitary of the graded Hilbert space
`Λ_m`, for `g ∈ O(m)`. -/
def extUnitary (g : V m ≃ₗᵢ[ℝ] V m) : EvenUnitary ℂ (ExtH m) (ExtH m) :=
  ScalarHilb.evenUnitary (extMap g) fun x => by
    have h := congrArg (fun T : Analysis.Exterior.Λ m →L[ℂ] Analysis.Exterior.Λ m => T x)
      (Analysis.Exterior.extMapOp_mul_grading g)
    change extMap g ((HilbGrading.exterior m).toCLM x) =
      (HilbGrading.exterior m).toCLM (extMap g x)
    rw [exterior_toCLM]
    exact h

lemma extUnitary_apply (g : V m ≃ₗᵢ[ℝ] V m) (x : ExtH m) :
    extUnitary g x = extMap g (show Analysis.Exterior.Λ m from x) := rfl

/-- Vault `exterior_algebra_relations`, item 5, for `ĉ`: `Λ(g) ĉ(v) Λ(g)⁻¹ = ĉ(gv)`
(vault `clifford_orthogonal_action`). -/
theorem extUnitary_conj_cliffOp (g : V m ≃ₗᵢ[ℝ] V m) (v : V m) :
    (extUnitary g).conj (cliffOp m v) = cliffOp m (g v) :=
  (EvenUnitary.conj_eq_iff _).mpr fun x => by
    have h := congrArg (fun T : Analysis.Exterior.Λ m →L[ℂ] Analysis.Exterior.Λ m => T x)
      (Analysis.Exterior.extMapOp_mul_cMinus g v)
    exact h

lemma extUnitary_mul (g g' : V m ≃ₗᵢ[ℝ] V m) (x : ExtH m) :
    extUnitary (g * g') x = extUnitary g (extUnitary g' x) := by
  rw [extUnitary_apply, Analysis.Exterior.extMap_mul]
  rfl

lemma extUnitary_one (x : ExtH m) : extUnitary (1 : V m ≃ₗᵢ[ℝ] V m) x = x := by
  rw [extUnitary_apply, Analysis.Exterior.extMap_one]
  rfl

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

/-- The even unitary `Λ(g) ⊗ 1` of `Λ_m ⊗ F`. -/
def extTensor (g : V m ≃ₗᵢ[ℝ] V m) : EvenUnitary A (ExtH m ⊗ᴴ[A] F) (ExtH m ⊗ᴴ[A] F) :=
  InteriorTensor.unitaryTensor (scalarHom A F) (extUnitary g)

variable {A F}

@[simp] lemma extTensor_tmul (g : V m ≃ₗᵢ[ℝ] V m) (ξ : ExtH m) (x : F) :
    extTensor A F g (HilbTensor.tmul A ξ x) = HilbTensor.tmul A (extUnitary g ξ) x :=
  InteriorTensor.unitaryTensor_tmul _ _ ξ x

lemma extTensor_mul (g g' : V m ≃ₗᵢ[ℝ] V m) (u : ExtH m ⊗ᴴ[A] F) :
    extTensor A F (g * g') u = extTensor A F g (extTensor A F g' u) :=
  InteriorTensor.eq_of_tmul _ (EvenUnitary.continuous_coe _)
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (EvenUnitary.map_add _) (fun u v => by
      simp only [Function.comp_apply, EvenUnitary.map_add])
    (fun ξ x => by
      change extTensor A F (g * g') (HilbTensor.tmul A ξ x) =
        extTensor A F g (extTensor A F g' (HilbTensor.tmul A ξ x))
      rw [extTensor_tmul, extTensor_tmul, extTensor_tmul, extUnitary_mul]) u

lemma extTensor_one (u : ExtH m ⊗ᴴ[A] F) : extTensor A F (1 : V m ≃ₗᵢ[ℝ] V m) u = u :=
  InteriorTensor.eq_of_tmul (f := fun u => extTensor A F (1 : V m ≃ₗᵢ[ℝ] V m) u) (g := id) _
    (EvenUnitary.continuous_coe _) continuous_id (EvenUnitary.map_add _) (fun _ _ => rfl)
    (fun ξ x => by
      change extTensor A F 1 (HilbTensor.tmul A ξ x) = HilbTensor.tmul A ξ x
      rw [extTensor_tmul, extUnitary_one]) u

/-- `(Λ(g) ⊗ 1)(ĉ(v) ⊗ 1)(Λ(g) ⊗ 1)⁻¹ = ĉ(gv) ⊗ 1`. -/
theorem extTensor_conj_cliffTensor (g : V m ≃ₗᵢ[ℝ] V m) (v : V m) :
    (extTensor A F g).conj (cliffTensor A F m v) = cliffTensor A F m (g v) :=
  (HilbTensor.unitaryTensor_conj_tensorOne A (extUnitary g) (cliffOp m v)).trans
    (congrArg (HilbTensor.tensorOne A (ExtH m) F) (extUnitary_conj_cliffOp g v))

lemma extTensor_conj_mul (g g' : V m ≃ₗᵢ[ℝ] V m) (T : 𝓛[A](ExtH m ⊗ᴴ[A] F)) :
    (extTensor A F (g * g')).conj T = (extTensor A F g).conj ((extTensor A F g').conj T) :=
  (EvenUnitary.conj_eq_iff _).mpr fun x => by
    simp only [extTensor_mul, EvenUnitary.conj_apply_apply]

lemma extTensor_conj_one (T : 𝓛[A](ExtH m ⊗ᴴ[A] F)) :
    (extTensor A F (1 : V m ≃ₗᵢ[ℝ] V m)).conj T = T :=
  (EvenUnitary.conj_eq_iff _).mpr fun x => by rw [extTensor_one, extTensor_one]

/-- Conjugation by `Λ(g) ⊗ 1` preserves the Clifford commutant and compactness (vault
`clifford_coefficient_homomorphisms`, item 1, and `clifford_orthogonal_action`). -/
theorem extTensor_conj_mem (g : V m ≃ₗᵢ[ℝ] V m) {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)}
    (hT : T ∈ cliffCompactsGen A F m) : (extTensor A F g).conj T ∈ cliffCompactsGen A F m := by
  refine ⟨GradedSubalgebra.map_mem_gradedCommutant (extTensor A F g).conj ?_ hT.1, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨cliffTensor A F m (g.symm w), ⟨_, rfl⟩, by
      rw [extTensor_conj_cliffTensor, LinearIsometryEquiv.apply_symm_apply]⟩
  · rw [← EvenUnitary.embCompacts_toIsometry (extTensor A F g) ⟨T, hT.2⟩]
    exact (EvenIsometry.embCompacts (extTensor A F g).toIsometry ⟨T, hT.2⟩).2

variable (A F)

/-- Vault `clifford_coefficient_homomorphisms`, item 1, and `clifford_orthogonal_action`, at the
level of values: conjugation `T ↦ (Λ(g) ⊗ 1) T (Λ(g) ⊗ 1)⁻¹` by the even unitary `Λ(g) ⊗ 1`,
`g ∈ O(m)`, as a graded ⋆-homomorphism of `𝒦_{m}(F)` (`F = H ⊗ A`: `𝒦^H_{m,A}`; `F = A`:
`D_{m,A}`). -/
def cliffRho (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCompactsGen A F m).Carrier →⋆ᵍ (cliffCompactsGen A F m).Carrier :=
  (cliffCompactsGen A F m).lift ((extTensor A F g).conj.comp (cliffCompactsGen A F m).incl)
    fun T => extTensor_conj_mem g T.2

variable {A F}

@[simp] lemma incl_cliffRho (g : V m ≃ₗᵢ[ℝ] V m) (T : (cliffCompactsGen A F m).Carrier) :
    (cliffCompactsGen A F m).incl (cliffRho A F g T) =
      (extTensor A F g).conj ((cliffCompactsGen A F m).incl T) := rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_{id} = id`. -/
theorem cliffRho_one : cliffRho A F (1 : V m ≃ₗᵢ[ℝ] V m) = GradedHom.id _ :=
  GradedHom.ext fun _ => GradedSubalgebra.ext (extTensor_conj_one _)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_g ρ_{g'} = ρ_{g g'}`. -/
theorem cliffRho_mul (g g' : V m ≃ₗᵢ[ℝ] V m) :
    cliffRho A F (g * g') = (cliffRho A F g).comp (cliffRho A F g') :=
  GradedHom.ext fun _ => GradedSubalgebra.ext (extTensor_conj_mul g g' _)

lemma cliffRho_inv_comp (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffRho A F g⁻¹).comp (cliffRho A F g) = GradedHom.id _ := by
  rw [← cliffRho_mul, inv_mul_cancel, cliffRho_one]

lemma cliffRho_comp_inv (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffRho A F g).comp (cliffRho A F g⁻¹) = GradedHom.id _ := by
  rw [← cliffRho_mul, mul_inv_cancel, cliffRho_one]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_g` is a graded
⋆-isomorphism (with inverse `ρ_{g⁻¹}`). -/
theorem cliffRho_bijective (g : V m ≃ₗᵢ[ℝ] V m) : Function.Bijective (cliffRho A F g) :=
  ⟨Function.LeftInverse.injective (g := cliffRho A F g⁻¹) fun T =>
      congrArg (fun f => f T) (cliffRho_inv_comp g),
    Function.RightInverse.surjective (g := cliffRho A F g⁻¹) fun T =>
      congrArg (fun f => f T) (cliffRho_comp_inv g)⟩

/-- `ρ_g` on `𝒦^H_{m,A}` (vault `clifford_orthogonal_action`, values). -/
abbrev cliffCompactsRho (H : GHilb ℂ) (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCompacts H A m).Carrier →⋆ᵍ (cliffCompacts H A m).Carrier :=
  cliffRho A (H ⊗ᴴ[A] A) g

/-- `ρ_g` on `D_{m,A}` (vault `clifford_coefficient_homomorphisms`, item 1, values). -/
abbrev cliffCoeffRho (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A m).Carrier :=
  cliffRho A A g

end Orthogonal

/-! ### The point: `Λ_0 ⊗ F ≅ F` and `ε_A : A ≅ D_{0,A}` -/

section Point

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

/-- The coordinate `ξ ↦ ξ(∅)` of `Λ_0 = ℂ e_∅`. -/
def extEv0 : ExtH 0 →ₗ[ℂ] ℂ :=
  (EuclideanSpace.proj (∅ : Finset (Fin 0)) : Analysis.Exterior.Λ 0 →L[ℂ] ℂ).toLinearMap ∘ₗ
    (ScalarHilb.equiv (HilbGrading.exterior 0)).symm.toLinearEquiv.toLinearMap

lemma extEv0_apply (ξ : ExtH 0) : extEv0 ξ = (show Analysis.Exterior.Λ 0 from ξ) ∅ := rfl

lemma extEv0_gradingOp (ξ : ExtH 0) : extEv0 (gradingOp (A := ℂ) ξ) = extEv0 ξ := by
  rw [extEv0_apply, extEv0_apply, ScalarHilb.gradingOp_eq, HilbGrading.exterior_apply]
  simp

lemma hinner_ext0 (ξ η : ExtH 0) : ⟪ξ, η⟫_[ℂ] = star (extEv0 ξ) * extEv0 η := by
  rw [ScalarHilb.hinner_eq_inner, extEv0_apply, extEv0_apply]
  change inner ℂ (show Analysis.Exterior.Λ 0 from ξ) (show Analysis.Exterior.Λ 0 from η) = _
  rw [PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply']
  rfl

/-- The basis vector `e_∅` of `Λ_0`. -/
def extUnit0 : ExtH 0 := Analysis.Exterior.basisVec (∅ : Finset (Fin 0))

lemma extEv0_unit0 : extEv0 extUnit0 = 1 := by
  rw [extEv0_apply, extUnit0, Analysis.Exterior.basisVec_apply]
  exact ite_eq_left_iff.mpr fun h => absurd rfl h

/-- `ξ ⊗ x ↦ ξ(∅) x` on the algebraic tensor product. -/
def pointLinear : ExtH 0 ⊗[ℂ] F →ₗ[ℂ] F := TensorProduct.lift ((LinearMap.lsmul ℂ F).comp extEv0)

variable {A F}

lemma pointLinear_tmul (ξ : ExtH 0) (x : F) : pointLinear F (ξ ⊗ₜ x) = extEv0 ξ • x := rfl

lemma pointLinear_hinner (z w : ExtH 0 ⊗[ℂ] F) :
    ⟪pointLinear F z, pointLinear F w⟫_[A] = InteriorTensor.tinner (scalarHom A F) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul η y =>
      rw [pointLinear_tmul, pointLinear_tmul, HilbTensor.tinner_tmul_tmul, hinner_ext0,
        hinner_smul_left, hinner_smul_right, smul_smul]

lemma pointLinear_rightAct (b : A) (z : ExtH 0 ⊗[ℂ] F) :
    pointLinear F (InteriorTensor.rightAct b z) = pointLinear F z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul ξ x =>
    rw [InteriorTensor.rightAct_tmul, pointLinear_tmul, pointLinear_tmul, smul_op_smul_complex]

lemma pointLinear_gradingTensor (z : ExtH 0 ⊗[ℂ] F) :
    pointLinear F (InteriorTensor.gradingTensor ℂ A z) =
      gradingOp (A := A) (pointLinear F z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := A) (E := F)).map_add _ _).symm
  | tmul ξ x =>
    rw [InteriorTensor.gradingTensor_tmul, pointLinear_tmul, pointLinear_tmul, extEv0_gradingOp,
      LinearMap.map_smul]

lemma dense_range_pointLinear : Dense (Set.range (pointLinear F)) := by
  have : Set.range (pointLinear F) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨extUnit0 ⊗ₜ x, by rw [pointLinear_tmul, extEv0_unit0, one_smul]⟩
  rw [this]
  exact dense_univ

variable (A F)

/-- The even unitary `Λ_0 ⊗ F ≅ F`, `ξ ⊗ x ↦ ξ(∅) x` (for `F = A`: the identification
`ℂ ⊗ A ≅ A`, `λ ⊗ b ↦ λ b`, of vault `clifford_coefficient_homomorphisms`, item 2). -/
def pointUnitary : EvenUnitary A (ExtH 0 ⊗ᴴ[A] F) F :=
  InteriorTensor.unitary (scalarHom A F) (pointLinear F) pointLinear_hinner pointLinear_rightAct
    pointLinear_gradingTensor dense_range_pointLinear

variable {A F}

@[simp] lemma pointUnitary_tmul (ξ : ExtH 0) (x : F) :
    pointUnitary A F (HilbTensor.tmul A ξ x) = extEv0 ξ • x :=
  InteriorTensor.lift_tmul _ _ _ ξ x

variable (A)

/-- `a ↦ U⁻¹ L_a U` with `U : Λ_0 ⊗ A ≅ A`, as a graded ⋆-homomorphism into `𝓛_A(Λ_0 ⊗ A)`. -/
def pointHomAux : A →⋆ᵍ 𝓛[A](ExtH 0 ⊗ᴴ[A] A) :=
  (pointUnitary A A).symm.conj.comp ((ClosedStarIdeal.incl 𝒦[A](A)).comp (leftMulCompacts A))

lemma pointHomAux_apply (a : A) :
    pointHomAux A a = (pointUnitary A A).symm.conj (leftMul a) := rfl

lemma pointHomAux_mem (a : A) : pointHomAux A a ∈ cliffCoeff A 0 := by
  refine mem_cliffCompactsGen_dim_zero.mpr ?_
  rw [pointHomAux_apply, ← coe_leftMulCompacts,
    ← EvenUnitary.embCompacts_toIsometry (pointUnitary A A).symm (leftMulCompacts A a)]
  exact (EvenIsometry.embCompacts _ _).2

/-- Vault `clifford_coefficient_homomorphisms`, item 2: `ε_A : A → D_{0,A}`, `a` ↦ the left
multiplication `L_a` transported by the even unitary `Λ_0 ⊗ A ≅ A`
(`pointHom_apply_tmul`: `ε_A(a)(λ ⊗ b) = λ ⊗ a b`). -/
def pointHom : A →⋆ᵍ (cliffCoeff A 0).Carrier :=
  (cliffCoeff A 0).lift (pointHomAux A) (pointHomAux_mem A)

variable {A}

@[simp] lemma incl_pointHom (a : A) :
    (cliffCoeff A 0).incl (pointHom A a) = (pointUnitary A A).symm.conj (leftMul a) := rfl

/-- `ε_A(a)(ξ ⊗ b) = ξ ⊗ a b`. -/
theorem pointHom_apply_tmul (a : A) (ξ : ExtH 0) (b : A) :
    (cliffCoeff A 0).incl (pointHom A a) (HilbTensor.tmul A ξ b) = HilbTensor.tmul A ξ (a * b) := by
  set U := pointUnitary A A
  have h1 : HilbTensor.tmul A ξ b = U.symm (U (HilbTensor.tmul A ξ b)) :=
    (U.symm_apply_apply _).symm
  have h2 : HilbTensor.tmul A ξ (a * b) = U.symm (U (HilbTensor.tmul A ξ (a * b))) :=
    (U.symm_apply_apply _).symm
  rw [incl_pointHom, h1, EvenUnitary.conj_apply_apply, h2, pointUnitary_tmul, pointUnitary_tmul,
    leftMul_apply, mul_smul_comm]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ε_A` is a graded
⋆-isomorphism `A ≅ D_{0,A}`. -/
theorem pointHom_bijective : Function.Bijective (pointHom A) := by
  set U := pointUnitary A A
  refine ⟨fun a b hab => ?_, fun T => ?_⟩
  · have h := congrArg (fun T => (pointUnitary A A).symm.symm.conj ((cliffCoeff A 0).incl T)) hab
    simp only [incl_pointHom, EvenUnitary.conj_symm_conj] at h
    exact (leftMulCompacts_bijective A).1 (Subtype.ext h)
  · have hT : (cliffCoeff A 0).incl T ∈ 𝒦[A](ExtH 0 ⊗ᴴ[A] A) := T.2.2
    obtain ⟨a, ha⟩ := (leftMulCompacts_bijective A).2
      (U.toIsometry.embCompacts ⟨(cliffCoeff A 0).incl T, hT⟩)
    refine ⟨a, GradedSubalgebra.ext ?_⟩
    have ha' : leftMul a = U.conj ((cliffCoeff A 0).incl T) := by
      rw [← coe_leftMulCompacts, ha, EvenUnitary.embCompacts_toIsometry]
    rw [incl_pointHom, ha', EvenUnitary.conj_symm_conj]

end Point

/-! ### The coefficient homomorphism of Clifford coefficient algebras -/

section Coeff

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable (ψ : A →⋆ᵍ A') (χ : A' →⋆ᵍ A'')

variable (m : ℕ)

lemma coeffCompacts_mem_cliffCoeff (T : (cliffCoeff A m).Carrier) :
    (coeffCompacts ψ (ExtH m)
      (GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A) T) :
        𝓛[A'](ExtH m ⊗ᴴ[A'] A')) ∈ cliffCoeff A' m := by
  set K := GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A) T
  have hT : (K : 𝓛[A](ExtH m ⊗ᴴ[A] A)) ∈ cliffCommutant A A m := T.2.1
  refine ⟨mem_cliffCommutant_iff.mpr fun v => ?_, (coeffCompacts ψ (ExtH m) K).2⟩
  have hK : (K : 𝓛[A](ExtH m ⊗ᴴ[A] A)) * cliffTensor A A m v =
      cliffTensor A A m v * ((grading K : 𝒦[A](ExtH m ⊗ᴴ[A] A)) : 𝓛[A](ExtH m ⊗ᴴ[A] A)) :=
    mem_cliffCommutant_iff.mp hT v
  have h1 := coeffCompacts_mul_tensorOne ψ K (cliffOp m v)
  have h2 := coeffCompacts_tensorOne_mul ψ (grading K) (cliffOp m v)
  have h3 : (⟨(K : 𝓛[A](ExtH m ⊗ᴴ[A] A)) * HilbTensor.tensorOne A (ExtH m) A (cliffOp m v),
      ClosedStarIdeal.mul_mem_right K.2 _⟩ : 𝒦[A](ExtH m ⊗ᴴ[A] A)) =
      ⟨HilbTensor.tensorOne A (ExtH m) A (cliffOp m v) *
        ((grading K : 𝒦[A](ExtH m ⊗ᴴ[A] A)) : 𝓛[A](ExtH m ⊗ᴴ[A] A)),
        ClosedStarIdeal.mul_mem_left _ (grading K).2⟩ := Subtype.ext hK
  rw [h3, h2, GradedHom.map_grading] at h1
  exact h1.symm

/-- Vault `clifford_coefficient_homomorphisms`, item 3, and
`clifford_coefficient_homomorphisms_properties`, item 1 (values): the coefficient homomorphism
`id ⊗ ψ : D_{m,A} → D_{m,A'}`, `T ↦ j_ψ_*(U_ψ (T ⊗ 1) U_ψ⁻¹)`; it is a graded
⋆-homomorphism. -/
def cliffCoeffHom : (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A' m).Carrier :=
  (cliffCoeff A' m).lift ((ClosedStarIdeal.incl 𝒦[A'](ExtH m ⊗ᴴ[A'] A')).comp
    ((coeffCompacts ψ (ExtH m)).comp
      (GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A))))
    (coeffCompacts_mem_cliffCoeff ψ m)

variable {m}

lemma incl_cliffCoeffHom (T : (cliffCoeff A m).Carrier) :
    (cliffCoeff A' m).incl (cliffCoeffHom ψ m T) =
      (coeffCompacts ψ (ExtH m)
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A) T) :
          𝓛[A'](ExtH m ⊗ᴴ[A'] A')) := rfl

/-- The value formula of `id ⊗ ψ`: `(id ⊗ ψ)(T) ∘ (id ⊗ ψ) = (id ⊗ ψ) ∘ T` on `Λ_m ⊗ A`. -/
theorem cliffCoeffHom_apply (T : (cliffCoeff A m).Carrier) (u : ExtH m ⊗ᴴ[A] A) :
    (cliffCoeff A' m).incl (cliffCoeffHom ψ m T) (coeffMap ψ (ExtH m) u) =
      coeffMap ψ (ExtH m) ((cliffCoeff A m).incl T u) :=
  coeffCompacts_apply ψ _ u

/-- On simple tensors: `(id ⊗ ψ)(T)(ξ ⊗ ψ(a)) = (id ⊗ ψ)(T(ξ ⊗ a))`. -/
theorem cliffCoeffHom_apply_tmul (T : (cliffCoeff A m).Carrier) (ξ : ExtH m) (a : A) :
    (cliffCoeff A' m).incl (cliffCoeffHom ψ m T) (HilbTensor.tmul A' ξ (ψ a)) =
      coeffMap ψ (ExtH m) ((cliffCoeff A m).incl T (HilbTensor.tmul A ξ a)) := by
  rw [← coeffMap_tmul, cliffCoeffHom_apply]

variable (m)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `id ⊗ id = id`. -/
theorem cliffCoeffHom_id : cliffCoeffHom (GradedHom.id A) m = GradedHom.id _ :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    rw [incl_cliffCoeffHom, coeffCompacts_id]
    rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: functoriality
`id ⊗ χψ = (id ⊗ χ)(id ⊗ ψ)`. -/
theorem cliffCoeffHom_comp :
    cliffCoeffHom (χ.comp ψ) m = (cliffCoeffHom χ m).comp (cliffCoeffHom ψ m) :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    rw [incl_cliffCoeffHom, coeffCompacts_comp]
    rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1:
`(id ⊗ ψ) ∘ ρ_g = ρ_g ∘ (id ⊗ ψ)` for `g ∈ O(m)`. -/
theorem cliffCoeffHom_comp_cliffRho (g : Analysis.Exterior.V m ≃ₗᵢ[ℝ] Analysis.Exterior.V m) :
    (cliffCoeffHom ψ m).comp (cliffRho A A g) = (cliffRho A' A' g).comp (cliffCoeffHom ψ m) :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    have hT : (cliffCoeff A m).incl T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] A) := T.2.2
    have h1 : GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A)
        (cliffRho A A g T) = (extTensor A A g).toIsometry.embCompacts ⟨_, hT⟩ :=
      Subtype.ext (EvenUnitary.embCompacts_toIsometry (extTensor A A g) ⟨_, hT⟩).symm
    have h2 := congrArg (fun f => (f ⟨_, hT⟩ : 𝒦[A'](ExtH m ⊗ᴴ[A'] A')))
      (coeffCompacts_unitaryTensor ψ (extUnitary g))
    simp only [GradedHom.comp_apply] at h2
    rw [GradedHom.comp_apply, GradedHom.comp_apply, incl_cliffCoeffHom, h1]
    change (coeffCompacts ψ (ExtH m) ((InteriorTensor.unitaryTensor (scalarHom A A)
      (extUnitary g)).toIsometry.embCompacts ⟨_, hT⟩) : 𝓛[A'](ExtH m ⊗ᴴ[A'] A')) = _
    rw [h2, EvenUnitary.embCompacts_toIsometry]
    rfl

end Coeff

/-! ### General finite-dimensional inner product spaces (change of model) -/

section GeneralV

open Module (finrank)

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The fixed orthonormal basis `b` of `V`, indexed by `Fin (finrank ℝ V)`, used to model `Λ_V`
as `Λ_{dim V}` (DESIGN decision 4). -/
abbrev cliffBasis : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V

variable {V}

/-- `ĉ_V(v) := ĉ(b.repr v)` on `Λ_V := Λ_{dim V}`. -/
def cliffOpV (v : V) : 𝓛[ℂ](ExtH (finrank ℝ V)) := cliffOp _ ((cliffBasis V).repr v)

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

/-- `ĉ_V(v) ⊗ 1` on `Λ_V ⊗ F`. -/
def cliffTensorV (v : V) : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] F) :=
  cliffTensor A F _ ((cliffBasis V).repr v)

/-- Vault `clifford_coefficient_algebra`, item 1, for `V`: `𝒦^H_{V,A}`. -/
abbrev cliffCompactsV (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    GradedSubalgebra 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  cliffCompacts H A (finrank ℝ V)

/-- Vault `clifford_coefficient_algebra`, item 1, for `V`: `D_{V,A}`. -/
abbrev cliffCoeffV (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : GradedSubalgebra 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] A) :=
  cliffCoeff A (finrank ℝ V)

variable {A F}

/-- The Clifford commutant of `Λ_V ⊗ F` is the commutant of `{ĉ_V(v) ⊗ 1 | v ∈ V}`; this does
not depend on the choice of the basis `b`. -/
theorem mem_cliffCommutant_iff_V {T : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F (finrank ℝ V) ↔
      ∀ v : V, T * cliffTensorV A F v = cliffTensorV A F v * grading T := by
  rw [mem_cliffCommutant_iff]
  refine ⟨fun h v => h _, fun h w => ?_⟩
  have := h ((cliffBasis V).repr.symm w)
  rwa [cliffTensorV, LinearIsometryEquiv.apply_symm_apply] at this

/-- Membership in `D_{V,A}`. -/
theorem mem_cliffCoeffV_iff {T : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] A)} :
    T ∈ cliffCoeffV A V ↔ T ∈ 𝒦[A](ExtH (finrank ℝ V) ⊗ᴴ[A] A) ∧
      ∀ v : V, T * cliffTensorV A A v = cliffTensorV A A v * grading T := by
  refine GradedSubalgebra.mem_infIdeal.trans ?_
  rw [mem_cliffCommutant_iff_V, and_comm]

/-- Membership in `𝒦^H_{V,A}`. -/
theorem mem_cliffCompactsV_iff {H : GHilb ℂ}
    {T : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] (H ⊗ᴴ[A] A))} :
    T ∈ cliffCompactsV H A V ↔ T ∈ 𝒦[A](ExtH (finrank ℝ V) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ∧
      ∀ v : V, T * cliffTensorV A (H ⊗ᴴ[A] A) v = cliffTensorV A (H ⊗ᴴ[A] A) v * grading T := by
  refine GradedSubalgebra.mem_infIdeal.trans ?_
  rw [mem_cliffCommutant_iff_V, and_comm]

/-- An orthogonal transformation `ι` of `V` in the coordinates `b`: `b.repr ∘ ι ∘ b.repr⁻¹`. -/
def orthCoord (ι : V ≃ₗᵢ[ℝ] V) :
    Analysis.Exterior.V (finrank ℝ V) ≃ₗᵢ[ℝ] Analysis.Exterior.V (finrank ℝ V) :=
  ((cliffBasis V).repr.symm.trans ι).trans (cliffBasis V).repr

lemma orthCoord_repr (ι : V ≃ₗᵢ[ℝ] V) (v : V) :
    orthCoord ι ((cliffBasis V).repr v) = (cliffBasis V).repr (ι v) := by
  simp [orthCoord]

lemma orthCoord_mul (ι ι' : V ≃ₗᵢ[ℝ] V) : orthCoord (ι * ι') = orthCoord ι * orthCoord ι' :=
  LinearIsometryEquiv.ext fun x => by simp [orthCoord]

lemma orthCoord_one : orthCoord (1 : V ≃ₗᵢ[ℝ] V) = 1 :=
  LinearIsometryEquiv.ext fun x => by simp [orthCoord]

/-- `Λ(ι) ĉ_V(v) Λ(ι)⁻¹ = ĉ_V(ι v)` with `Λ(ι) := Λ(b.repr ∘ ι ∘ b.repr⁻¹)`. -/
theorem extTensor_conj_cliffTensorV (ι : V ≃ₗᵢ[ℝ] V) (v : V) :
    (extTensor A F (orthCoord ι)).conj (cliffTensorV A F v) = cliffTensorV A F (ι v) := by
  rw [cliffTensorV, extTensor_conj_cliffTensor, orthCoord_repr]
  rfl

variable (A F) in
/-- Vault `clifford_coefficient_homomorphisms`, item 1 (values), for an orthogonal
transformation `ι` of `V`: conjugation by `Λ(ι) ⊗ 1`. -/
abbrev cliffRhoV (ι : V ≃ₗᵢ[ℝ] V) :
    (cliffCompactsGen A F (finrank ℝ V)).Carrier →⋆ᵍ (cliffCompactsGen A F (finrank ℝ V)).Carrier :=
  cliffRho A F (orthCoord ι)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1, for `V`: `ρ_{id} = id`. -/
theorem cliffRhoV_one : cliffRhoV A F (1 : V ≃ₗᵢ[ℝ] V) = GradedHom.id _ := by
  rw [cliffRhoV, orthCoord_one, cliffRho_one]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1, for `V`:
`ρ_ι ρ_{ι'} = ρ_{ι ι'}`. -/
theorem cliffRhoV_mul (ι ι' : V ≃ₗᵢ[ℝ] V) :
    cliffRhoV A F (ι * ι') = (cliffRhoV A F ι).comp (cliffRhoV A F ι') := by
  rw [cliffRhoV, orthCoord_mul, cliffRho_mul]

end GeneralV

end Bott

end IndexTheory

end
