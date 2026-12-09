/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.HalfExactness

@[expose] public section

/-!
# Contractible graded C⋆-algebras

Vault: `statements/k_theory_of_contractible_algebras.md`, `statements/path_algebra_functoriality.md`
(item 2, for the suspension).

* Continuity criteria for maps into closed graded subalgebras of `A[0,1]`.
* `IntervalAlgebra.comap γ`, `Cone.comap γ`: reparametrization `f ↦ f ∘ γ`.
* `GradedHom.Homotopy.suspension`: `(Sψ_r)` is a homotopy if `(ψ_r)` is.
* `Contractible A`: `id_A` is homotopic to `0`; `Cone.contractible`, `Contractible.suspension`.
* `K.eq_zero_of_contractible`: `K(A) = 0` for contractible `A`.

Plain version only.
-/

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules unitInterval

section

variable {A B : Type u} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B]
  [Grading B]

/-! ### Continuity of maps into subalgebras of `A[0,1]` -/

/-- A map `f` into a closed graded subalgebra of `A[0,1]` is continuous if `(x, t) ↦ f x t` is
jointly continuous. -/
lemma _root_.IndexTheory.GradedSubalgebra.continuous_of_uncurry {T : Type*} [TopologicalSpace T]
    {S : GradedSubalgebra C(unitInterval, A)} {f : T → S.Carrier}
    (h : Continuous fun p : T × unitInterval => f p.1 p.2) : Continuous f :=
  GradedSubalgebra.continuous_iff.2 (ContinuousMap.continuous_of_continuous_uncurry _ h)

/-- Joint continuity of evaluation: `x ↦ F x (γ x)` is continuous for continuous `F`, `γ`. -/
lemma _root_.IndexTheory.GradedSubalgebra.continuous_eval_comp {T : Type*} [TopologicalSpace T]
    {S : GradedSubalgebra C(unitInterval, A)} {F : T → S.Carrier} {γ : T → unitInterval}
    (hF : Continuous F) (hγ : Continuous γ) : Continuous fun x => F x (γ x) :=
  continuous_eval.comp ((S.incl.continuous.comp hF).prodMk hγ)

/-! ### Reparametrization -/

/-- Reparametrization `f ↦ f ∘ γ` of `A[0,1]` by a continuous map `γ : [0,1] → [0,1]`. -/
def IntervalAlgebra.comap (γ : C(unitInterval, unitInterval)) :
    C(unitInterval, A) →⋆ᵍ C(unitInterval, A) where
  toFun f := f.comp γ
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

/-- Reparametrization `f ↦ f ∘ γ` of the cone by a continuous map `γ` fixing `1`. -/
def Cone.comap (γ : C(unitInterval, unitInterval)) (hγ : γ 1 = 1) : Cone A →⋆ᵍ Cone A :=
  (coneSubalgebra A).lift ((IntervalAlgebra.comap γ).comp (coneSubalgebra A).incl) fun f =>
    mem_coneSubalgebra.2 <| by
      change f (γ 1) = 0
      rw [hγ, Cone.apply_one]

@[simp] lemma Cone.comap_apply (γ : C(unitInterval, unitInterval)) (hγ : γ 1 = 1) (f : Cone A)
    (t : unitInterval) : Cone.comap γ hγ f t = f (γ t) := rfl

/-! ### Homotopies -/

/-- Vault `path_algebra_functoriality`, item 2: if `(ψ_r)` is a homotopy of graded
⋆-homomorphisms `A → B`, then `(Sψ_r)` is a homotopy of graded ⋆-homomorphisms `SA → SB`. -/
def _root_.IndexTheory.HilbertModules.GradedHom.Homotopy.suspension {ψ₀ ψ₁ : A →⋆ᵍ B}
    (h : GradedHom.Homotopy ψ₀ ψ₁) :
    GradedHom.Homotopy (Suspension.map ψ₀) (Suspension.map ψ₁) where
  toFun r := Suspension.map (h.toFun r)
  continuous_apply f := GradedSubalgebra.continuous_of_uncurry <|
    show Continuous fun p : unitInterval × unitInterval => h.toPath (f p.2) p.1 from
      continuous_eval.comp
        ((h.toPath.continuous.comp
          (((suspensionSubalgebra A).continuous_coe f).comp continuous_snd)).prodMk continuous_fst)
  source := by rw [h.source]
  target := by rw [h.target]

lemma _root_.IndexTheory.HilbertModules.GradedHom.Homotopic.suspension {ψ₀ ψ₁ : A →⋆ᵍ B}
    (h : ψ₀.Homotopic ψ₁) : (Suspension.map ψ₀).Homotopic (Suspension.map ψ₁) :=
  h.elim fun h => ⟨h.suspension⟩

/-! ### Contractible algebras -/

variable (A) in
/-- A graded C⋆-algebra is **contractible** if its identity is homotopic to the zero map (vault
`k_theory_of_contractible_algebras`). -/
def Contractible : Prop := (GradedHom.id A).Homotopic 0

/-- The contraction `(1 - r) t + r = 1 - (1 - r)(1 - t)` of `[0,1]` to `1`. -/
def contractionMap (r : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun t => σ (σ r * σ t), by fun_prop⟩

variable (A) in
/-- The contraction `h_r(f)(t) = f((1 - r) t + r)` of the cone, from `id` to `0`. -/
def Cone.contraction : GradedHom.Homotopy (GradedHom.id (Cone A)) 0 where
  toFun r := Cone.comap (contractionMap r) (by simp [contractionMap])
  continuous_apply f := GradedSubalgebra.continuous_of_uncurry <|
    show Continuous fun p : unitInterval × unitInterval => f (σ (σ p.1 * σ p.2)) from
      ((coneSubalgebra A).continuous_coe f).comp (by fun_prop)
  source := GradedHom.ext fun f => Cone.ext fun t => by simp [contractionMap]
  target := GradedHom.ext fun f => Cone.ext fun t => by
    simp only [Cone.comap_apply, contractionMap, ContinuousMap.coe_mk, symm_one, zero_mul,
      symm_zero, Cone.apply_one]
    rfl

@[simp] lemma Cone.contraction_apply (r : unitInterval) :
    (Cone.contraction A).toFun r = Cone.comap (contractionMap r) (by simp [contractionMap]) :=
  rfl

/-- Vault `k_theory_of_contractible_algebras`, item 3: the cone `CA` is contractible, via
`h_r(f)(t) = f((1 - r) t + r)`. -/
theorem Cone.contractible : Contractible (Cone A) := ⟨Cone.contraction A⟩

/-- Vault `k_theory_of_contractible_algebras`, item 4: the suspension of a contractible algebra
is contractible. -/
theorem Contractible.suspension (h : Contractible A) : Contractible (Suspension A) :=
  GradedHom.Homotopic.suspension h

end

/-- Vault `k_theory_of_contractible_algebras`, item 2: `K(A) = 0` for contractible `A`. -/
theorem K.eq_zero_of_contractible {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (h : Contractible A) (x : K A) : x = 0 := by
  have := congrArg (fun f => f x) (K.map_eq_of_homotopic h)
  simpa using this

end IndexTheory.KTheory

end
