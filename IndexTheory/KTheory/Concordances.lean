/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Equivalence
public import IndexTheory.KTheory.IntervalModules
public import IndexTheory.HilbertModules.Submodules

@[expose] public section

/-!
# Concordances from interval modules

Vault: `statements/evaluation_of_interval_submodules.md`,
`statements/homotopy_gives_concordance.md`,
`statements/zero_summand_equivalence.md`, `statements/direct_sum_respects_equivalence.md`.

All endpoint isomorphisms are instances of the abstract evaluation lemma
`InteriorTensor.pushUnitary` for `ψ = ev_t`: if `j : M → G` satisfies
`⟨j ξ, j η⟩ = ⟨ξ, η⟩(t)`, commutes with the gradings and its values `j(ξ) a` span a dense
subspace, then `ξ ⊗ a ↦ j(ξ) a` is an even unitary `M ⊗_{ev_t} A ≅ G`, carrying `R ⊗ 1` to `T`
whenever `j ∘ R = T ∘ j`.

* `Cycle.Equiv.of_homFamily` (vault `homotopy_gives_concordance`): a fixed-carrier homotopy
  `(φ_s)` gives `(E, φ₀) ∼ (E, φ₁)`, via the concordance `(C(I, E), M_{φ})` and `j = ev_t`.
* `Cycle.Equiv.zeroSummand` (vault `zero_summand_equivalence`): `(E, φ) ∼ (E ⊕ E', φ ⊕ 0)`, via the
  cone concordance `(C(I, E) ⊕ C₀((0,1], E'), M_φ ⊕ 0)`.
* `Cycle.Equiv.sum` (vault `direct_sum_respects_equivalence`): `⊕` respects `∼`. A concordance
  `x̃` is summed with the constant concordance of `y`, and the endpoints are identified by
  `(M ⊕ N) ⊗_{ev_t} A ≅ M ⊗_{ev_t} A ⊕ N ⊗_{ev_t} A` (`Cycle.Iso.pushforwardSum`).
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite

universe u

local notation "I" => unitInterval

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-! ### The interval module of a bundled module -/

/-- `C(I, H)` as a bundled graded Hilbert `A[0,1]`-module. -/
abbrev GHilb.interval (H : GHilb A) : GHilb (IntervalAlgebra A) := GHilb.of C(I, H)

/-- Evaluation `ξ ↦ ξ(t)` as a linear map `C(I, H) → H`. -/
def evalₗ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (t : I) : C(I, H) →ₗ[ℂ] H where
  toFun ξ := ξ t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalₗ_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (t : I)
    (ξ : C(I, H)) : evalₗ H t ξ = ξ t := rfl

/-! ### Homotopies give concordances -/

namespace HomFamily

variable {H : GHilb A}

/-- The concordance `(C(I, H), Φ)` of a fixed-carrier homotopy. -/
def concordance (φ : HomFamily 𝒮 A H) : Concordance A := ⟨H.interval, φ.toHom⟩

variable (H) in
/-- The values `ξ(t) a` of the evaluation span a dense subspace of `H`. -/
lemma dense_span_evalₗ (t : I) :
    Dense (Submodule.span ℂ (Set.range fun p : C(I, H) × A => evalₗ H t p.1 <• p.2) : Set H) :=
  dense_span_smul_op_of_surjective fun x => ⟨ContinuousMap.const I x, rfl⟩

/-- Vault `homotopy_gives_concordance` / `evaluation_of_interval_submodules` for the full section
module: `(ev_t)_* (C(I, H), Φ) ≅ (H, φ_t)`, `ξ ⊗ a ↦ ξ(t) a`. -/
def endpointIso (φ : HomFamily 𝒮 A H) (t : I) :
    (φ.concordance.endpoint t).Iso ⟨H, φ.toFun t⟩ where
  U := InteriorTensor.pushUnitary (ψ := ev t) (evalₗ H t) (fun _ _ => rfl) (fun _ => rfl)
    (dense_span_evalₗ H t)
  conj f u := (InteriorTensor.pushUnitary_tensorOne _ _ _ _ (φ.toHom f : 𝓛[C(I, A)](C(I, H)))
    (φ.toFun t f : 𝓛[A](H)) (fun _ => rfl) u).symm

@[simp] lemma endpointIso_tmul (φ : HomFamily 𝒮 A H) (t : I) (ξ : C(I, H)) (a : A) :
    (φ.endpointIso t).U (InteriorTensor.tmul _ ξ a) = ξ t <• a := by
  simp only [endpointIso]
  exact InteriorTensor.pushUnitary_tmul (ψ := ev t) (evalₗ H t) (fun _ _ => rfl) (fun _ => rfl)
    (dense_span_evalₗ H t) ξ a

end HomFamily

/-- Vault `homotopy_gives_concordance`: a fixed-carrier homotopy `(φ_s)` gives
`(E, φ₀) ∼ (E, φ₁)`. -/
theorem Cycle.Equiv.of_homFamily {H : GHilb A} (φ : HomFamily 𝒮 A H) :
    Cycle.Equiv ⟨H, φ.toFun 0⟩ ⟨H, φ.toFun 1⟩ :=
  .of_concordance φ.concordance ⟨φ.endpointIso 0⟩ ⟨φ.endpointIso 1⟩

/-- The constant concordance of a cycle `y`: `(C(I, F), M_ψ)`, with endpoints `≅ y`. -/
abbrev Cycle.constConcordance (y : Cycle A) : Concordance A := (HomFamily.const y.φ).concordance

/-- The endpoints of the constant concordance of `y` are isomorphic to `y`. -/
def Cycle.constConcordanceIso (y : Cycle A) (t : I) : (y.constConcordance.endpoint t).Iso y :=
  (HomFamily.const y.φ).endpointIso t

/-! ### The cone and zero summands -/

section Cone

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule A H]

variable (A H) in
/-- The cone `C₀((0,1], H) = {η ∈ C(I, H) | η(0) = 0}`, a closed graded submodule of `C(I, H)`. -/
def cone : HilbertSubmodule (C(I, A)) C(I, H) where
  toSubmodule :=
    { carrier := {η | η 0 = 0}
      add_mem' := fun {η η'} (h : η 0 = 0) (h' : η' 0 = 0) => by
        change η 0 + η' 0 = 0; rw [h, h', add_zero]
      zero_mem' := rfl
      smul_mem' := fun c η (h : η 0 = 0) => by change c • η 0 = 0; rw [h, smul_zero] }
  isClosed := isClosed_eq (continuous_eval_const 0) continuous_const
  smul_op_mem η (h : η 0 = 0) b := by
    change η 0 <• b 0 = 0; rw [h, zero_smul_op]
  gradingOp_mem η (h : η 0 = 0) := by
    change gradingOp (A := A) (η 0) = 0; rw [h, map_zero]

lemma cone_apply_zero (η : (cone A H).toSubmodule) : (η : C(I, H)) 0 = 0 := η.2

/-- The section `s ↦ s y` of the cone. -/
def coneLine (y : H) : (cone A H).toSubmodule :=
  ⟨⟨fun s => ((s : ℝ) : ℂ) • y, (Complex.continuous_ofReal.comp continuous_subtype_val).smul
    continuous_const⟩, by change ((0 : ℝ) : ℂ) • y = 0; simp⟩

@[simp] lemma coneLine_apply_one (y : H) : ((coneLine (A := A) y : C(I, H))) 1 = y := by
  change ((1 : ℝ) : ℂ) • y = y; simp

end Cone

/-- The bundled cone module of `E'`. -/
abbrev GHilb.cone (E' : GHilb A) : GHilb (IntervalAlgebra A) :=
  GHilb.of (KTheory.cone A E').toSubmodule

/-- The **cone concordance** `(C(I, E) ⊕ C₀((0,1], E'), M_φ ⊕ 0)` of vault
`zero_summand_equivalence`. -/
def Cycle.coneConcordance (x : Cycle A) (E' : GHilb A) : Concordance A :=
  ⟨x.E.interval.sum E'.cone, (HomFamily.const x.φ).toHom.directSum 0⟩

/-! #### The endpoint maps of the cone concordance -/

section ConeEval

variable (E E' : GHilb A)

/-- `j₀(ξ, η) = ξ(0)` on `C(I, E) ⊕ C₀((0,1], E')`. -/
def coneEval₀ : (C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) →ₗ[ℂ] E :=
  (evalₗ E 0).comp ((LinearMap.fst ℂ _ _).comp (WithCStarModule.linearEquiv ℂ _ _).toLinearMap)

@[simp] lemma coneEval₀_apply (m : C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) :
    coneEval₀ E E' m = m.1 0 := rfl

lemma hinner_coneEval₀ (m m' : C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) :
    ⟪coneEval₀ E E' m, coneEval₀ E E' m'⟫_[A] = ev 0 ⟪m, m'⟫_[C(I, A)] := by
  change ⟪m.1 0, m'.1 0⟫_[A] = (⟪m, m'⟫_[C(I, A)]) 0
  rw [HilbertModules.DirectSum.hinner_def, ContinuousMap.add_apply]
  change _ = _ + ⟪(m.2 : C(I, E')) 0, (m'.2 : C(I, E')) 0⟫_[A]
  rw [cone_apply_zero, hinner_zero_left, add_zero]
  rfl

lemma dense_span_coneEval₀ : Dense (Submodule.span ℂ
    (Set.range fun p : (C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) × A =>
      coneEval₀ E E' p.1 <• p.2) : Set E) :=
  dense_span_smul_op_of_surjective fun e =>
    ⟨HilbertModules.DirectSum.mk (A := C(I, A)) (ContinuousMap.const I e) 0, rfl⟩

/-- `j₁(ξ, η) = (ξ(1), η(1))` on `C(I, E) ⊕ C₀((0,1], E')`. -/
def coneEval₁ : (C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) →ₗ[ℂ] E ⊕[A] E' where
  toFun m := HilbertModules.DirectSum.mk (A := A) (m.1 1) ((m.2 : C(I, E')) 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coneEval₁_apply (m : C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) :
    coneEval₁ E E' m = HilbertModules.DirectSum.mk (A := A) (m.1 1) ((m.2 : C(I, E')) 1) := rfl

lemma hinner_coneEval₁ (m m' : C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) :
    ⟪coneEval₁ E E' m, coneEval₁ E E' m'⟫_[A] = ev 1 ⟪m, m'⟫_[C(I, A)] := by
  change ⟪m.1 1, m'.1 1⟫_[A] + ⟪(m.2 : C(I, E')) 1, (m'.2 : C(I, E')) 1⟫_[A] =
    (⟪m, m'⟫_[C(I, A)]) 1
  rw [HilbertModules.DirectSum.hinner_def m m', ContinuousMap.add_apply]
  rfl

lemma dense_span_coneEval₁ : Dense (Submodule.span ℂ
    (Set.range fun p : (C(I, E) ⊕[C(I, A)] (cone A E').toSubmodule) × A =>
      coneEval₁ E E' p.1 <• p.2) : Set (E ⊕[A] E')) :=
  dense_span_smul_op_of_surjective fun e =>
    ⟨HilbertModules.DirectSum.mk (A := C(I, A)) (ContinuousMap.const I e.1)
      (coneLine (A := A) e.2), by
      refine HilbertModules.DirectSum.ext (A := A) rfl ?_
      exact coneLine_apply_one (A := A) e.2⟩

end ConeEval

/-- `(ev₀)_*` of the cone concordance is `≅ x`, via `j₀(ξ, η) = ξ(0)`. -/
def Cycle.coneConcordanceIso₀ (x : Cycle A) (E' : GHilb A) :
    ((x.coneConcordance E').endpoint 0).Iso x where
  U := InteriorTensor.pushUnitary (ψ := ev 0) (coneEval₀ x.E E') (hinner_coneEval₀ x.E E')
    (fun _ => rfl) (dense_span_coneEval₀ x.E E')
  conj f u := (InteriorTensor.pushUnitary_tensorOne _ _ _ _
    ((x.coneConcordance E').op f) (x.op f) (fun _ => rfl) u).symm

@[simp] lemma Cycle.coneConcordanceIso₀_tmul (x : Cycle A) (E' : GHilb A)
    (m : C(I, x.E) ⊕[C(I, A)] (cone A E').toSubmodule) (a : A) :
    (x.coneConcordanceIso₀ E').U (InteriorTensor.tmul _ m a) =
      m.1 0 <• a := by
  simp only [Cycle.coneConcordanceIso₀]
  exact InteriorTensor.pushUnitary_tmul (ψ := ev 0) (coneEval₀ x.E E') (hinner_coneEval₀ x.E E')
    (fun _ => rfl) (dense_span_coneEval₀ x.E E') m a

/-- `(ev₁)_*` of the cone concordance is `≅ x ⊕ (E', 0)`, via `j₁(ξ, η) = (ξ(1), η(1))`. -/
def Cycle.coneConcordanceIso₁ (x : Cycle A) (E' : GHilb A) :
    ((x.coneConcordance E').endpoint 1).Iso (x.sum (zeroOn E')) where
  U := InteriorTensor.pushUnitary (ψ := ev 1) (G := (x.sum (zeroOn E')).E)
    (coneEval₁ x.E E') (hinner_coneEval₁ x.E E') (fun _ => rfl) (dense_span_coneEval₁ x.E E')
  conj f u := (InteriorTensor.pushUnitary_tensorOne _ _ _ _
    ((x.coneConcordance E').op f) ((x.sum (zeroOn E')).op f) (fun _ => rfl) u).symm

@[simp] lemma Cycle.coneConcordanceIso₁_tmul (x : Cycle A) (E' : GHilb A)
    (m : C(I, x.E) ⊕[C(I, A)] (cone A E').toSubmodule) (a : A) :
    (x.coneConcordanceIso₁ E').U (InteriorTensor.tmul _ m a) =
      HilbertModules.DirectSum.mk (A := A) (m.1 1) ((m.2 : C(I, E')) 1) <• a := by
  simp only [Cycle.coneConcordanceIso₁]
  exact InteriorTensor.pushUnitary_tmul (ψ := ev 1) (G := (x.sum (zeroOn E')).E)
    (coneEval₁ x.E E') (hinner_coneEval₁ x.E E') (fun _ => rfl) (dense_span_coneEval₁ x.E E') m a

namespace Cycle

/-- Vault `zero_summand_equivalence`: `(E, φ) ∼ (E ⊕ E', φ ⊕ 0)`, by the cone concordance. -/
lemma Equiv.zeroSummand (x : Cycle A) (E' : GHilb A) : Cycle.Equiv x (x.sum (zeroOn E')) :=
  .of_concordance (x.coneConcordance E') ⟨x.coneConcordanceIso₀ E'⟩ ⟨x.coneConcordanceIso₁ E'⟩

/-! ### Direct sums respect equivalence -/

/-- A single move on the left summand: `x → x'` gives `x ⊕ y ∼ x' ⊕ y`. -/
lemma Equiv.sum_left_of_move {x x' : Cycle A} (h : Cycle.Move x x') (y : Cycle A) :
    Cycle.Equiv (x.sum y) (x'.sum y) := by
  cases h with
  | iso i =>
    obtain ⟨i⟩ := i
    exact .of_iso ⟨i.sumCongr (Iso.refl y)⟩
  | concordance c =>
    exact .of_concordance (c.sum y.constConcordance)
      ⟨(Iso.pushforwardSum (ev 0) c y.constConcordance).trans
        ((Iso.refl _).sumCongr (y.constConcordanceIso 0))⟩
      ⟨(Iso.pushforwardSum (ev 1) c y.constConcordance).trans
        ((Iso.refl _).sumCongr (y.constConcordanceIso 1))⟩

lemma Equiv.sum_left {x x' : Cycle A} (h : Cycle.Equiv x x') (y : Cycle A) :
    Cycle.Equiv (x.sum y) (x'.sum y) := by
  induction h with
  | rel x x' h => exact sum_left_of_move h y
  | refl x => exact .refl _
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Vault `direct_sum_respects_equivalence`: `⊕` is compatible with `∼`. -/
lemma Equiv.sum {x x' y y' : Cycle A} (hx : Cycle.Equiv x x') (hy : Cycle.Equiv y y') :
    Cycle.Equiv (x.sum y) (x'.sum y') :=
  ((((Equiv.sum_left hx y).trans (.of_iso (sum_comm_iso x' y))).trans
    (Equiv.sum_left hy x')).trans (.of_iso (sum_comm_iso y' x')))

end Cycle

end IndexTheory.KTheory

end
