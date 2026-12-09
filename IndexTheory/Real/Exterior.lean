/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Operators
public import IndexTheory.Real.MaxGradedTensor
public import IndexTheory.Bott.CliffordAlgebra

@[expose] public section

/-!
# The Real exterior algebra

Vault: `content/bott_periodicity_guide.md` ("Which conjugation does the Dirac operator need?"):
`Λ = Λ(ℝⁿ) ⊗ ℂ` carries the conjugation fixing the real wedges, i.e. coordinatewise complex
conjugation in the wedge basis `e_I`.

* `conjΛ`: coordinatewise conjugation of `Λ n = ℓ²(subsets of Fin n)`; `IsRealOp T`: `T` commutes
  with it (equivalently, `T` has a real matrix in the wedge basis, `isRealOp_of_basisVec`).
* The basis operators `εⱼ`, `ιⱼ`, real diagonal operators, `ε(v)`, `ι(v)`, `c₊(v)`, `c₋(v)`, the
  grading, wedges of real vectors and `Λ(g)` for `g ∈ O(n)` are Real.
* `ExtH m` is a Real graded Hilbert space (`instRealHilbertModuleExtH`), and `ĉ(v)` and `Λ(g)`
  are Real.
-/

open scoped ComplexConjugate RightActions ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules Finset

namespace Exterior

open Analysis.Exterior

variable {n : ℕ}

/-- Coordinatewise conjugation `x ↦ x̄` of `Λ n` (in the wedge basis). -/
def conjΛ (x : Λ n) : Λ n := WithLp.toLp 2 fun K => conj (x K)

@[simp] lemma conjΛ_apply (x : Λ n) (K : Finset (Fin n)) : conjΛ x K = conj (x K) := rfl

@[simp] lemma conjΛ_conjΛ (x : Λ n) : conjΛ (conjΛ x) = x := by ext K; simp

lemma conjΛ_add (x y : Λ n) : conjΛ (x + y) = conjΛ x + conjΛ y := by ext K; simp

lemma conjΛ_smul (c : ℂ) (x : Λ n) : conjΛ (c • x) = conj c • conjΛ x := by ext K; simp

lemma conjΛ_sum {ι : Type*} (s : Finset ι) (f : ι → Λ n) :
    conjΛ (∑ i ∈ s, f i) = ∑ i ∈ s, conjΛ (f i) := by ext K; simp

@[simp] lemma conjΛ_basisVec (I : Finset (Fin n)) : conjΛ (basisVec I) = basisVec I := by
  ext K; simp [basisVec_apply, apply_ite]

lemma inner_conjΛ (x y : Λ n) : inner ℂ (conjΛ x) (conjΛ y) = conj (inner ℂ x y) := by
  simp [PiLp.inner_apply, map_sum, mul_comm]

/-- An operator on `Λ n` is **Real** if it commutes with the coordinatewise conjugation. -/
def IsRealOp (T : Λ n →L[ℂ] Λ n) : Prop := ∀ x, T (conjΛ x) = conjΛ (T x)

lemma isRealOp_of_basisVec {T : Λ n →L[ℂ] Λ n}
    (h : ∀ I, conjΛ (T (basisVec I)) = T (basisVec I)) : IsRealOp T := fun x => by
  have hx : ∀ y : Λ n, y = ∑ I, y I • basisVec I := fun y => by
    ext K; simp [basisVec_apply]
  rw [hx x, conjΛ_sum, map_sum, map_sum, conjΛ_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [conjΛ_smul, conjΛ_basisVec, map_smul, map_smul, conjΛ_smul, h]

lemma IsRealOp.add {S T : Λ n →L[ℂ] Λ n} (hS : IsRealOp S) (hT : IsRealOp T) :
    IsRealOp (S + T) := fun x => by
  simp only [add_apply, hS x, hT x, conjΛ_add]

lemma IsRealOp.neg {T : Λ n →L[ℂ] Λ n} (hT : IsRealOp T) : IsRealOp (-T) := fun x => by
  simp only [neg_apply, hT x]
  ext K; simp

lemma IsRealOp.sub {S T : Λ n →L[ℂ] Λ n} (hS : IsRealOp S) (hT : IsRealOp T) :
    IsRealOp (S - T) := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg

lemma IsRealOp.mul {S T : Λ n →L[ℂ] Λ n} (hS : IsRealOp S) (hT : IsRealOp T) :
    IsRealOp (S * T) := fun x => by
  simp only [mul_apply_eq_comp, hT x, hS (T x)]

lemma IsRealOp.smul_real {T : Λ n →L[ℂ] Λ n} (hT : IsRealOp T) (r : ℝ) :
    IsRealOp (((r : ℂ)) • T) := fun x => by
  simp only [smul_apply, hT x, conjΛ_smul, Complex.conj_ofReal]

lemma isRealOp_sum {ι : Type*} (s : Finset ι) {T : ι → Λ n →L[ℂ] Λ n}
    (hT : ∀ i ∈ s, IsRealOp (T i)) : IsRealOp (∑ i ∈ s, T i) := fun x => by
  simp only [sum_apply, conjΛ_sum]
  exact Finset.sum_congr rfl fun i hi => hT i hi x

lemma isRealOp_one : IsRealOp (1 : Λ n →L[ℂ] Λ n) := fun _ => rfl

lemma isRealOp_epsB (j : Fin n) : IsRealOp (epsB j) := fun x => by
  ext K; simp only [epsB_apply, conjΛ_apply]; split_ifs <;> simp [conj_sgn]

lemma isRealOp_iotaB (j : Fin n) : IsRealOp (iotaB j) := fun x => by
  ext K; simp only [iotaB_apply, conjΛ_apply]; split_ifs <;> simp [conj_sgn]

lemma isRealOp_diag {d : Finset (Fin n) → ℂ} (hd : ∀ K, conj (d K) = d K) :
    IsRealOp (diag d) := fun x => by
  ext K; simp [diag_apply, hd]

lemma isRealOp_grading : IsRealOp (grading n) := isRealOp_diag fun K => by simp

lemma isRealOp_ofBasisOps {T : Fin n → Λ n →L[ℂ] Λ n} (hT : ∀ j, IsRealOp (T j)) (v : V n) :
    IsRealOp (ofBasisOps T v) := by
  rw [ofBasisOps_apply]
  exact isRealOp_sum _ fun j _ => (hT j).smul_real _

lemma isRealOp_eps (v : V n) : IsRealOp (eps n v) := isRealOp_ofBasisOps isRealOp_epsB v

lemma isRealOp_iota (v : V n) : IsRealOp (iota n v) := isRealOp_ofBasisOps isRealOp_iotaB v

lemma isRealOp_cPlus (v : V n) : IsRealOp (cPlus n v) := (isRealOp_eps v).add (isRealOp_iota v)

lemma isRealOp_cMinus (v : V n) : IsRealOp (cMinus n v) := (isRealOp_eps v).sub (isRealOp_iota v)

/-- Wedges of real vectors are real. -/
lemma conjΛ_wedge : ∀ {p : ℕ} (u : Fin p → V n), conjΛ (wedge u) = wedge u
  | 0, _ => conjΛ_basisVec ∅
  | _ + 1, u => by
    rw [wedge_succ, ← isRealOp_eps (u 0), conjΛ_wedge]

/-- `Λ(g)` is Real: it maps the wedge basis to wedges of real vectors. -/
lemma isRealOp_extMap (g : V n ≃ₗᵢ[ℝ] V n) : IsRealOp (extMapOp g) :=
  isRealOp_of_basisVec fun I => by
    rw [extMapOp_apply, extMap_basisVec, conjΛ_wedge]

end Exterior

/-! ### `ExtH m` as a Real graded Hilbert space -/

namespace Bott

open Analysis.Exterior Exterior IndexTheory.Bott

variable {m : ℕ}

/-- The conjugation of `ExtH m`, as a semilinear map. -/
def extRealOp : ExtH m →ₗ⋆[ℂ] ExtH m where
  toFun x := conjΛ (show Λ m from x)
  map_add' x y := conjΛ_add (show Λ m from x) y
  map_smul' c x := conjΛ_smul c (show Λ m from x)

/-- `Λ_m` with the conjugation fixing the real wedges. -/
instance instRealHilbertModuleExtH : RealHilbertModule ℂ (ExtH m) :=
  RealHilbertModule.ofRealOp extRealOp
    (fun x => conjΛ_conjΛ (show Λ m from x))
    (fun x a => conjΛ_smul a (show Λ m from x))
    (fun x y => by
      change inner ℂ (conjΛ (show Λ m from x)) (conjΛ (show Λ m from y)) = conj (inner ℂ x y)
      exact inner_conjΛ _ _)
    (fun x => by
      change conjΛ ((HilbGrading.exterior m) (show Λ m from x)) =
        (HilbGrading.exterior m) (conjΛ (show Λ m from x))
      ext K
      change conj ((HilbGrading.exterior m) (show Λ m from x) K) =
        (HilbGrading.exterior m) (conjΛ (show Λ m from x)) K
      rw [HilbGrading.exterior_apply, HilbGrading.exterior_apply, conjΛ_apply]
      simp)

lemma realOp_extH (x : ExtH m) : realOp (A := ℂ) x = conjΛ (show Λ m from x) := rfl

/-- `ĉ(v)` is Real. -/
lemma realConj_cliffOp (v : V m) : realConj (cliffOp m v) = cliffOp m v :=
  Adjointable.ext fun x => by
    rw [realConj_adjointable_apply]
    change conjΛ (cMinus m v (conjΛ (show Λ m from x))) = cMinus m v (show Λ m from x)
    rw [isRealOp_cMinus, conjΛ_conjΛ]

/-- `Λ(g)` is Real. -/
lemma isReal_extUnitary (g : V m ≃ₗᵢ[ℝ] V m) : (extUnitary g).IsReal := fun x => by
  rw [extUnitary_apply, realOp_extH, realOp_extH, extUnitary_apply]
  exact isRealOp_extMap g _

end Bott

end IndexTheory.Real
