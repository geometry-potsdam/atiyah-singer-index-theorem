/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort

/-!
# The complexified exterior algebra as a concrete Hilbert space

Vault: `definitions/exterior_algebra_operators.md`, `statements/exterior_inner_product.md`,
`statements/exterior_algebra_relations.md` (items 1–5), `statements/exterior_algebra_of_a_sum.md`
(plain/complex versions only).

## Model

* `Λ n := EuclideanSpace ℂ (Finset (Fin n))` (an `abbrev`), with orthonormal basis
  `e_I = basisVec I`, standing for `e_{i₁} ∧ ⋯ ∧ e_{i_p}`, `I = {i₁ < ⋯ < i_p}`.
  `ℝⁿ` is `V n := EuclideanSpace ℝ (Fin n)` with standard basis `stdVec j`. Indices are `0`-based.
* `epsB j`, `iotaB j` are `ε(e_j)`, `ι(e_j)` given by explicit coordinate formulas with the sign
  `sgn j I = (-1)^{#{i ∈ I | i < j}}`; `eps n v = ∑ⱼ vⱼ ε(e_j)`, `iota n v = ∑ⱼ vⱼ ι(e_j)`,
  `cPlus = eps + iota`, `cMinus = eps - iota`, all `ℝ`-linear maps
  `V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)`. `iota_eq_adjoint : ι(v) = ε(v)†`.
* `grading n` (`γ_Λ`) and `degree n` (`N`) are diagonal operators.
* `wedge u = u₀ ∧ ⋯ ∧ u_{p-1} := ε(u₀) ⋯ ε(u_{p-1}) e_∅` for `u : Fin p → V n`;
  `basisVec_eq_wedge` identifies `e_I` with the wedge of the standard frame of `I`.
* `extMap g : Λ n ≃ₗᵢ[ℂ] Λ n` (`Λ(g)`, `g ∈ O(n)`) is defined by
  `e_I ↦ g e_{i₁} ∧ ⋯ ∧ g e_{i_p}` (as the change of orthonormal basis to `wedgeONB`, which is
  orthonormal by the Gram determinant formula); `extMap_wedge` gives
  `Λ(g)(u₀ ∧ ⋯ ∧ u_{p-1}) = g u₀ ∧ ⋯ ∧ g u_{p-1}` for all `u`. `extMapOp g` is the same as a
  bounded operator.
* `ΛTensor k l := EuclideanSpace ℂ (Finset (Fin k) × Finset (Fin l))` models `Λ_k ⊗ Λ_l`
  (orthonormal basis `e_I ⊗ e_J = single (I, J) 1`); `X ⊗ 1` is `opTensorOne X`, `1 ⊗ Y` is
  `oneTensorOp Y`, and the graded `1 ⊗̂ Y` of an odd `Y` is
  `gradedOneTensorOp Y = (γ_Λ ⊗ 1)(1 ⊗ Y)`.
  `sumMap k l : ΛTensor k l ≃ₗᵢ[ℂ] Λ (k + l)` is `j`, `e_I ⊗ e_J ↦ e_{I ∪ (k + J)}`; `(x, y)` is
  `appendVec x y = Fin.append x y`, so `k + J` means `Fin.natAdd k '' J`.

## General inner product spaces (change of model, DESIGN decision 4)

For a finite-dimensional real inner product space `V` of dimension `m`, the vault's `Λ_V` is
modelled as `Λ m`, with `c±_V(v) := c±(b.repr v)` for a fixed orthonormal basis `b` of `V`
indexed by `Fin m`, and `Λ(ι) := Λ(b'.repr ∘ ι ∘ b.repr.symm)` for an isometry `ι : V ≃ₗᵢ V'`.
By `orthonormal_wedge` (every orthonormal basis of `ℝⁿ` yields an orthonormal basis `b_I` of
`Λ n`) and `extMap_wedge` nothing depends on the choice of `b`.

## Deviations

* `exterior_inner_product`: the inner product of the model is fixed (that of `EuclideanSpace`);
  the note's uniqueness assertion is therefore not a statement about the model. We prove its
  content: the Gram determinant formula `inner_wedge`, orthogonality of different degrees
  `inner_wedge_of_ne`, and orthonormality of `(b_I)` for every orthonormal basis `b`
  (`orthonormal_wedge`, `wedgeONB`).
* Item 1 of the relations is `iota_wedge` (the derivation formula on decomposable vectors).
  Its `0`-based sign is `(-1)^k`.
* Real structures and complex conjugation are omitted, as are the Real versions.
* `Λ(g)` is stated for `g ∈ O(n)` acting on `ℝⁿ` (see the change of model above). Continuity of
  `g ↦ Λ(g)` is stated for families: `continuous_extMapOp` says that if `x ↦ g x` is continuous
  into bounded operators, then so is `x ↦ Λ(g x)`. Mathlib has no topology on `≃ₗᵢ`.
* `j⁻¹ T j` is written `sumOpInv k l ∘L T ∘L sumOp k l`, and `sumOpInv_eq_adjoint` gives
  `j⁻¹ = j*`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
open Finset

noncomputable section

namespace IndexTheory.Analysis.Exterior

/-- The complexified exterior algebra `Λ_n = Λ^* ℝⁿ ⊗ ℂ`, modelled concretely as the Hilbert
space with orthonormal basis indexed by the subsets `I ⊆ {0, …, n-1}`. -/
abbrev Λ (n : ℕ) : Type := EuclideanSpace ℂ (Finset (Fin n))

/-- The real Euclidean space `ℝⁿ` whose exterior algebra is `Λ n`. -/
abbrev V (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The orthonormal basis vector `e_I = e_{i₁} ∧ ⋯ ∧ e_{i_p}` (`I = {i₁ < ⋯ < i_p}`). -/
def basisVec (I : Finset (Fin n)) : Λ n := EuclideanSpace.single I 1

/-- The standard basis vector `e_j` of `ℝⁿ`. -/
def stdVec (j : Fin n) : V n := EuclideanSpace.single j 1

/-- The sign `(-1)^{#{i ∈ I | i < j}}` occurring in `e_j ∧ e_I = ± e_{I ∪ {j}}`. -/
def sgn (j : Fin n) (I : Finset (Fin n)) : ℂ := (-1) ^ #(I.filter (· < j))

lemma basisVec_apply (I K : Finset (Fin n)) : basisVec I K = if K = I then 1 else 0 := by
  simp [basisVec]

lemma sgn_mul_self (j : Fin n) (I : Finset (Fin n)) : sgn j I * sgn j I = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

lemma conj_sgn (j : Fin n) (I : Finset (Fin n)) : conj (sgn j I) = sgn j I := by
  simp [sgn]

lemma sgn_insert_self (j : Fin n) (I : Finset (Fin n)) : sgn j (insert j I) = sgn j I := by
  simp [sgn, filter_insert]

lemma sgn_erase_self (j : Fin n) (I : Finset (Fin n)) : sgn j (I.erase j) = sgn j I := by
  simp [sgn, filter_erase]

lemma sgn_insert {j k : Fin n} {I : Finset (Fin n)} (hk : k ∉ I) :
    sgn j (insert k I) = if k < j then -sgn j I else sgn j I := by
  unfold sgn
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hk]), pow_succ]; ring
  · rfl

lemma sgn_erase {j k : Fin n} {I : Finset (Fin n)} (hk : k ∈ I) :
    sgn j (I.erase k) = if k < j then -sgn j I else sgn j I := by
  have := sgn_insert (j := j) (notMem_erase k I)
  rw [insert_erase hk] at this
  split_ifs at this ⊢ with h
  · rw [this]; ring
  · rw [this]

/-! ### Operators given by coordinate formulas -/

/-- Exterior multiplication by the basis vector `e_j`, given in coordinates:
`(εⱼ x)_K = (-1)^{#{i ∈ K | i < j}} x_{K ∖ j}` if `j ∈ K`, and `0` otherwise. -/
def epsB (j : Fin n) : Λ n →L[ℂ] Λ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun K => if j ∈ K then sgn j K * x (K.erase j) else 0
      map_add' := fun x y => by
        ext K; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext K; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- Interior multiplication by the basis vector `e_j`, given in coordinates:
`(ιⱼ x)_K = (-1)^{#{i ∈ K | i < j}} x_{K ∪ j}` if `j ∉ K`, and `0` otherwise. -/
def iotaB (j : Fin n) : Λ n →L[ℂ] Λ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun K => if j ∈ K then 0 else sgn j K * x (insert j K)
      map_add' := fun x y => by
        ext K; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext K; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- The diagonal operator `e_K ↦ d K • e_K`. -/
def diag (d : Finset (Fin n) → ℂ) : Λ n →L[ℂ] Λ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun K => d K * x K
      map_add' := fun x y => by
        ext K; simp only [PiLp.add_apply]; ring
      map_smul' := fun c x => by
        ext K; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

lemma epsB_apply (j : Fin n) (x : Λ n) (K : Finset (Fin n)) :
    epsB j x K = if j ∈ K then sgn j K * x (K.erase j) else 0 := rfl

lemma iotaB_apply (j : Fin n) (x : Λ n) (K : Finset (Fin n)) :
    iotaB j x K = if j ∈ K then 0 else sgn j K * x (insert j K) := rfl

lemma diag_apply (d : Finset (Fin n) → ℂ) (x : Λ n) (K : Finset (Fin n)) :
    diag d x K = d K * x K := rfl

/-- The grading operator `γ_Λ`, `e_I ↦ (-1)^{|I|} e_I`. -/
def grading (n : ℕ) : Λ n →L[ℂ] Λ n := diag fun K => (-1) ^ #K

/-- The degree operator `N`, `e_I ↦ |I| e_I`. -/
def degree (n : ℕ) : Λ n →L[ℂ] Λ n := diag fun K => (#K : ℂ)

/-- Assemble an `ℝ`-linear family `v ↦ ∑ⱼ vⱼ Tⱼ` from operators attached to the basis vectors. -/
def ofBasisOps (T : Fin n → Λ n →L[ℂ] Λ n) : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n) where
  toFun v := ∑ j, ((v j : ℝ) : ℂ) • T j
  map_add' v w := by
    simp only [PiLp.add_apply, Complex.ofReal_add, add_smul, sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, RingHom.id_apply,
      smul_sum]
    rfl

lemma ofBasisOps_apply (T : Fin n → Λ n →L[ℂ] Λ n) (v : V n) :
    ofBasisOps T v = ∑ j, ((v j : ℝ) : ℂ) • T j := rfl

/-- Exterior multiplication `ε(v) ω = v ∧ ω`, `ℝ`-linear in `v ∈ ℝⁿ`. -/
def eps (n : ℕ) : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n) := ofBasisOps epsB

/-- Interior multiplication `ι(v)`; it is the adjoint of `ε(v)` (`iota_eq_star`). -/
def iota (n : ℕ) : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n) := ofBasisOps iotaB

/-- `c₊(v) = ε(v) + ι(v)`. -/
def cPlus (n : ℕ) : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n) := eps n + iota n

/-- `c₋(v) = ε(v) - ι(v)`. -/
def cMinus (n : ℕ) : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n) := eps n - iota n

/-! ### Basic lemmas -/

lemma apply_eq_inner (y : Λ n) (K : Finset (Fin n)) : y K = ⟪basisVec K, y⟫_ℂ := by
  simp [basisVec, EuclideanSpace.inner_single_left]

lemma ext_basisVec {T S : Λ n →L[ℂ] Λ n} (h : ∀ I, T (basisVec I) = S (basisVec I)) :
    T = S := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Finset (Fin n)) ℂ).toBasis.ext fun I => ?_)
  simpa [basisVec] using h I

lemma epsB_basisVec (j : Fin n) (I : Finset (Fin n)) :
    epsB j (basisVec I) = if j ∈ I then 0 else sgn j I • basisVec (insert j I) := by
  ext L
  simp only [epsB_apply, basisVec_apply]
  by_cases hjI : j ∈ I
  · simp only [hjI, ite_true, PiLp.zero_apply]
    split_ifs with h1 h2 <;> try rfl
    · exact absurd (h2 ▸ hjI) (notMem_erase j L)
    · simp
  · simp only [hjI, ite_false, PiLp.smul_apply, basisVec_apply, smul_eq_mul]
    by_cases hL : L = insert j I
    · subst hL; simp [erase_insert hjI, sgn_insert_self]
    · simp only [hL, ite_false, mul_zero]
      split_ifs with h1 h2
      · exact (hL (by rw [← h2, insert_erase h1])).elim
      · rw [mul_zero]
      · rfl

/-- `ι(e_j) e_I = (-1)^{#{i ∈ I | i < j}} e_{I ∖ j}` if `j ∈ I`, and `0` otherwise. -/
lemma iotaB_basisVec (j : Fin n) (I : Finset (Fin n)) :
    iotaB j (basisVec I) = if j ∈ I then sgn j I • basisVec (I.erase j) else 0 := by
  ext L
  simp only [iotaB_apply, basisVec_apply]
  by_cases hjI : j ∈ I
  · simp only [hjI, ite_true, PiLp.smul_apply, basisVec_apply, smul_eq_mul]
    by_cases hL : L = I.erase j
    · subst hL; simp [insert_erase hjI, sgn_erase_self]
    · by_cases hjL : j ∈ L
      · simp [hjL, hL]
      · have : insert j L ≠ I := fun h => hL (by rw [← h, erase_insert hjL])
        simp [hjL, hL, this]
  · simp only [hjI, ite_false, PiLp.zero_apply]
    by_cases hjL : j ∈ L
    · simp [hjL]
    · have : insert j L ≠ I := fun h => hjI (h ▸ mem_insert_self j L)
      simp [hjL, this]

lemma epsB_anticomm (j k : Fin n) : epsB j * epsB k + epsB k * epsB j = 0 := by
  ext x K
  simp only [add_apply, mul_apply_eq_comp, epsB_apply,
    PiLp.add_apply, zero_apply, PiLp.zero_apply, mem_erase]
  by_cases hjk : j = k
  · subst hjk; simp
  by_cases hj : j ∈ K <;> by_cases hk : k ∈ K <;>
    simp only [hj, hk, hjk, Ne.symm hjk, ne_eq, not_false_eq_true, true_and, ite_true, ite_false,
      and_false, mul_zero, add_zero, sgn_erase, erase_right_comm (a := j)]
  rcases lt_or_gt_of_ne hjk with h | h
  · simp only [h, h.not_gt, ite_true, ite_false]; ring
  · simp only [h, h.not_gt, ite_true, ite_false]; ring

lemma iotaB_epsB (j k : Fin n) :
    iotaB j * epsB k + epsB k * iotaB j = if j = k then 1 else 0 := by
  ext x K
  simp only [add_apply, mul_apply_eq_comp, epsB_apply,
    iotaB_apply, PiLp.add_apply, mem_erase, mem_insert]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j ∈ K
    · simp [hj, sgn_erase_self, insert_erase hj, ← mul_assoc, sgn_mul_self]
    · simp [hj, sgn_insert_self, erase_insert hj, ← mul_assoc, sgn_mul_self]
  simp only [hjk, ite_false, zero_apply, PiLp.zero_apply]
  by_cases hj : j ∈ K <;> by_cases hk : k ∈ K <;>
    simp only [hj, hk, hjk, Ne.symm hjk, ne_eq, not_false_eq_true, true_and, ite_true, ite_false,
      and_false, or_true, or_false, mul_zero, add_zero, 
      sgn_erase, sgn_insert, erase_insert_of_ne hjk]
  rcases lt_or_gt_of_ne hjk with h | h
  · simp only [h, h.not_gt, ite_true, ite_false]; ring
  · simp only [h, h.not_gt, ite_true, ite_false]; ring

lemma star_epsB (j : Fin n) : star (epsB j) = iotaB j := by
  ext x K
  rw [apply_eq_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, epsB_basisVec, iotaB_apply]
  split_ifs
  · simp
  · rw [inner_smul_left, conj_sgn, ← apply_eq_inner]

lemma ofBasisOps_stdVec (T : Fin n → Λ n →L[ℂ] Λ n) (j : Fin n) :
    ofBasisOps T (stdVec j) = T j := by
  simp [ofBasisOps_apply, stdVec, PiLp.single_apply]

lemma ofBasisOps_mul (S T : Fin n → Λ n →L[ℂ] Λ n) (v w : V n) :
    ofBasisOps S v * ofBasisOps T w = ∑ j, ∑ k, ((v j * w k : ℝ) : ℂ) • (S j * T k) := by
  simp only [ofBasisOps_apply, sum_mul, mul_sum, smul_mul_smul_comm, Complex.ofReal_mul]
  exact Finset.sum_comm

lemma real_inner_eq_sum (v w : V n) : ⟪v, w⟫_ℝ = ∑ j, v j * w j := by
  simp [PiLp.inner_apply, mul_comm]

lemma ofBasisOps_anticomm (S T : Fin n → Λ n →L[ℂ] Λ n) (a : Λ n →L[ℂ] Λ n)
    (h : ∀ j k, S j * T k + T k * S j = if j = k then a else 0) (v w : V n) :
    ofBasisOps S v * ofBasisOps T w + ofBasisOps T w * ofBasisOps S v =
      ((⟪v, w⟫_ℝ : ℝ) : ℂ) • a := by
  rw [ofBasisOps_mul, ofBasisOps_mul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp_rw [← sum_add_distrib, mul_comm (w _) (v _), ← smul_add, h, smul_ite, smul_zero,
    sum_ite_eq, mem_univ, ite_true, ← sum_smul, real_inner_eq_sum, Complex.ofReal_sum]

/-! ### The relations (vault `statements/exterior_algebra_relations.md`, items 2–3) -/

lemma eps_stdVec (j : Fin n) : eps n (stdVec j) = epsB j := ofBasisOps_stdVec _ _

lemma iota_stdVec (j : Fin n) : iota n (stdVec j) = iotaB j := ofBasisOps_stdVec _ _

/-- `ι(v) = ε(v)*`. -/
theorem iota_eq_star (v : V n) : iota n v = star (eps n v) := by
  simp [iota, eps, ofBasisOps_apply, star_sum, star_smul, star_epsB]

/-- `ι(v) = ε(v)†`. -/
theorem iota_eq_adjoint (v : V n) : iota n v = ContinuousLinearMap.adjoint (eps n v) := by
  rw [iota_eq_star, ContinuousLinearMap.star_eq_adjoint]

/-- Item 2: `ε(v)ε(w) + ε(w)ε(v) = 0`. -/
theorem eps_anticomm (v w : V n) : eps n v * eps n w + eps n w * eps n v = 0 := by
  rw [eps, ofBasisOps_anticomm epsB epsB 0 (fun j k => by simp [epsB_anticomm]), smul_zero]

/-- Item 2: `ι(v)ε(w) + ε(w)ι(v) = ⟨v, w⟩`. -/
theorem iota_eps_anticomm (v w : V n) :
    iota n v * eps n w + eps n w * iota n v = ((⟪v, w⟫_ℝ : ℝ) : ℂ) • 1 :=
  ofBasisOps_anticomm iotaB epsB 1 iotaB_epsB v w

/-- Item 2: `ι(v)ι(w) + ι(w)ι(v) = 0`. -/
theorem iota_anticomm (v w : V n) : iota n v * iota n w + iota n w * iota n v = 0 := by
  rw [iota_eq_star, iota_eq_star, ← star_mul, ← star_mul, ← star_add, add_comm,
    eps_anticomm, star_zero]


/-- Item 3: `c₊(v)` is self-adjoint. -/
theorem star_cPlus (v : V n) : star (cPlus n v) = cPlus n v := by
  simp only [cPlus, LinearMap.add_apply, star_add, iota_eq_star, star_star, add_comm]

/-- Item 3: `c₋(v)` is skew-adjoint. -/
theorem star_cMinus (v : V n) : star (cMinus n v) = -cMinus n v := by
  simp only [cMinus, LinearMap.sub_apply, star_sub, iota_eq_star, star_star, neg_sub]

/-- Item 3: `c₊(v)c₊(w) + c₊(w)c₊(v) = 2⟨v, w⟩`. -/
theorem cPlus_anticomm (v w : V n) :
    cPlus n v * cPlus n w + cPlus n w * cPlus n v = ((2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • 1 := by
  simp only [cPlus, LinearMap.add_apply, add_mul, mul_add]
  set a := eps n v; set b := eps n w; set c := iota n v; set d := iota n w
  rw [show a * b + c * b + (a * d + c * d) + (b * a + d * a + (b * c + d * c)) =
    (a * b + b * a) + (c * d + d * c) + (c * b + b * c) + (d * a + a * d) by abel,
    eps_anticomm, iota_anticomm, iota_eps_anticomm, iota_eps_anticomm, real_inner_comm w v,
    zero_add, zero_add, ← add_smul]
  push_cast; ring_nf

/-- Item 3: `c₋(v)c₋(w) + c₋(w)c₋(v) = -2⟨v, w⟩`. -/
theorem cMinus_anticomm (v w : V n) :
    cMinus n v * cMinus n w + cMinus n w * cMinus n v = ((-2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • 1 := by
  simp only [cMinus, LinearMap.sub_apply, sub_mul, mul_sub]
  set a := eps n v; set b := eps n w; set c := iota n v; set d := iota n w
  rw [show a * b - c * b - (a * d - c * d) + (b * a - d * a - (b * c - d * c)) =
    (a * b + b * a) + (c * d + d * c) - (c * b + b * c) - (d * a + a * d) by abel,
    eps_anticomm, iota_anticomm, iota_eps_anticomm, iota_eps_anticomm, real_inner_comm w v,
    zero_add, zero_sub, ← neg_smul, ← sub_smul]
  congr 1; push_cast; ring

/-- Item 3: `c₊(v)c₋(w) + c₋(w)c₊(v) = 0`. -/
theorem cPlus_cMinus_anticomm (v w : V n) :
    cPlus n v * cMinus n w + cMinus n w * cPlus n v = 0 := by
  simp only [cPlus, cMinus, LinearMap.add_apply, LinearMap.sub_apply, add_mul, mul_add,
    sub_mul, mul_sub]
  set a := eps n v; set b := eps n w; set c := iota n v; set d := iota n w
  rw [show a * b + c * b - (a * d + c * d) + (b * a - d * a + (b * c - d * c)) =
    (a * b + b * a) - (c * d + d * c) + (c * b + b * c) - (d * a + a * d) by abel,
    eps_anticomm, iota_anticomm, iota_eps_anticomm, iota_eps_anticomm, real_inner_comm w v]
  simp

/-! ### Grading and degree operators -/

lemma diag_basisVec (d : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    diag d (basisVec I) = d I • basisVec I := by
  ext L; simp only [diag_apply, basisVec_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

lemma star_diag (d : Finset (Fin n) → ℂ) : star (diag d) = diag fun K => conj (d K) := by
  ext x K
  rw [apply_eq_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, diag_basisVec, inner_smul_left, ← apply_eq_inner,
    diag_apply]

lemma diag_mul (d d' : Finset (Fin n) → ℂ) : diag d * diag d' = diag fun K => d K * d' K := by
  ext x K; simp only [mul_apply_eq_comp, diag_apply]; ring

lemma diag_one : diag (fun _ => 1) = (1 : Λ n →L[ℂ] Λ n) := by
  ext x K; simp [diag_apply]

lemma diag_add (d d' : Finset (Fin n) → ℂ) : diag d + diag d' = diag fun K => d K + d' K := by
  ext x K; simp only [add_apply, PiLp.add_apply, diag_apply]; ring

lemma sum_diag {ι : Type*} (s : Finset ι) (d : ι → Finset (Fin n) → ℂ) :
    ∑ j ∈ s, diag (d j) = diag fun K => ∑ j ∈ s, d j K := by
  ext x K
  simp [WithLp.ofLp_sum, Finset.sum_apply, diag_apply, sum_mul]

lemma grading_apply (x : Λ n) (K : Finset (Fin n)) : grading n x K = (-1) ^ #K * x K := rfl

lemma degree_apply (x : Λ n) (K : Finset (Fin n)) : degree n x K = #K * x K := rfl

lemma grading_basisVec (I : Finset (Fin n)) :
    grading n (basisVec I) = ((-1) ^ #I : ℂ) • basisVec I := diag_basisVec _ _

lemma degree_basisVec (I : Finset (Fin n)) :
    degree n (basisVec I) = (#I : ℂ) • basisVec I := diag_basisVec _ _

/-- `γ_Λ` is self-adjoint. -/
theorem grading_isSelfAdjoint : IsSelfAdjoint (grading n) := by
  simp [IsSelfAdjoint, grading, star_diag]

/-- `γ_Λ` is an involution. -/
theorem grading_mul_self : grading n * grading n = 1 := by
  rw [grading, diag_mul, ← diag_one]; congr 1; ext K; rw [← pow_add, ← two_mul, pow_mul]; simp

/-- `γ_Λ` is a unitary. -/
theorem grading_mem_unitary : grading n ∈ unitary (Λ n →L[ℂ] Λ n) := by
  rw [Unitary.mem_iff, grading_isSelfAdjoint.star_eq, grading_mul_self]; simp

/-- `N` is self-adjoint. -/
theorem degree_isSelfAdjoint : IsSelfAdjoint (degree n) := by
  simp [IsSelfAdjoint, degree, star_diag]

lemma grading_mul_epsB (j : Fin n) : grading n * epsB j = -(epsB j * grading n) := by
  ext x K
  simp only [mul_apply_eq_comp, grading_apply, epsB_apply,
    neg_apply, PiLp.neg_apply]
  split_ifs with h
  · rw [← card_erase_add_one h, pow_succ]; ring
  · simp

lemma degree_mul_epsB (j : Fin n) : degree n * epsB j = epsB j * (degree n + 1) := by
  ext x K
  simp only [mul_apply_eq_comp, degree_apply, epsB_apply,
    add_apply, one_apply_eq_self, PiLp.add_apply]
  split_ifs with h
  · rw [← card_erase_add_one h]; push_cast; ring
  · simp

lemma ofBasisOps_anticomm_of (T : Fin n → Λ n →L[ℂ] Λ n) (a : Λ n →L[ℂ] Λ n)
    (h : ∀ j, a * T j = -(T j * a)) (v : V n) : a * ofBasisOps T v = -(ofBasisOps T v * a) := by
  simp only [ofBasisOps_apply, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, h, smul_neg,
    sum_neg_distrib]

lemma ofBasisOps_comm_of (T : Fin n → Λ n →L[ℂ] Λ n) (a b : Λ n →L[ℂ] Λ n)
    (h : ∀ j, a * T j = T j * b) (v : V n) : a * ofBasisOps T v = ofBasisOps T v * b := by
  simp only [ofBasisOps_apply, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, h]

/-- Item 3: `ε(v)` is odd. -/
theorem grading_mul_eps (v : V n) : grading n * eps n v = -(eps n v * grading n) :=
  ofBasisOps_anticomm_of _ _ grading_mul_epsB v

/-- Item 3: `ι(v)` is odd. -/
theorem grading_mul_iota (v : V n) : grading n * iota n v = -(iota n v * grading n) := by
  have := congrArg star (grading_mul_eps v)
  rw [star_mul, star_neg, star_mul, ← iota_eq_star, grading_isSelfAdjoint.star_eq] at this
  rw [this, neg_neg]

/-- Item 3: `c₊(v)` is odd. -/
theorem grading_mul_cPlus (v : V n) : grading n * cPlus n v = -(cPlus n v * grading n) := by
  simp only [cPlus, LinearMap.add_apply, mul_add, add_mul, grading_mul_eps, grading_mul_iota,
    neg_add]

/-- Item 3: `c₋(v)` is odd. -/
theorem grading_mul_cMinus (v : V n) : grading n * cMinus n v = -(cMinus n v * grading n) := by
  simp only [cMinus, LinearMap.sub_apply, mul_sub, sub_mul, grading_mul_eps, grading_mul_iota,
    neg_sub_neg, neg_sub]

/-- `N ε(v) = ε(v) (N + 1)`: `ε(v)` raises the degree by one. -/
theorem degree_mul_eps (v : V n) : degree n * eps n v = eps n v * (degree n + 1) :=
  ofBasisOps_comm_of _ _ _ degree_mul_epsB v

/-! ### Item 4 -/

lemma epsB_mul_iotaB_self (j : Fin n) :
    epsB j * iotaB j = diag fun K => if j ∈ K then 1 else 0 := by
  ext x K
  simp only [mul_apply_eq_comp, epsB_apply, iotaB_apply, diag_apply, mem_erase,
    ne_eq, not_true_eq_false, false_and, ite_false]
  split_ifs with h
  · rw [sgn_erase_self, insert_erase h, ← mul_assoc, sgn_mul_self, one_mul]
  · simp

lemma epsB_mul_self (j : Fin n) : epsB j * epsB j = 0 := by
  ext x K; simp [epsB_apply]

lemma iotaB_mul_self (j : Fin n) : iotaB j * iotaB j = 0 := by
  ext x K; simp [iotaB_apply]

/-- Item 4: `∑ⱼ ε(eⱼ) ι(eⱼ) = N`. -/
theorem sum_eps_mul_iota : ∑ j, eps n (stdVec j) * iota n (stdVec j) = degree n := by
  simp only [eps_stdVec, iota_stdVec, epsB_mul_iotaB_self, sum_diag, degree]
  congr 1; ext K; simp

/-- Item 4: `∑ⱼ c₋(eⱼ) c₊(eⱼ) = 2N - n`. -/
theorem sum_cMinus_mul_cPlus :
    ∑ j, cMinus n (stdVec j) * cPlus n (stdVec j) = (2 : ℂ) • degree n - (n : ℂ) • 1 := by
  have h : ∀ j : Fin n, cMinus n (stdVec j) * cPlus n (stdVec j) =
      (2 : ℂ) • (eps n (stdVec j) * iota n (stdVec j)) - 1 := by
    intro j
    have h1 := iotaB_epsB j j
    simp only [ite_true] at h1
    simp only [cMinus, cPlus, LinearMap.sub_apply, LinearMap.add_apply, eps_stdVec, iota_stdVec,
      sub_mul, mul_add, epsB_mul_self, iotaB_mul_self, sub_zero, two_smul]
    rw [← h1]; abel
  simp only [h, sum_sub_distrib, ← smul_sum, sum_eps_mul_iota, sum_const, card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]


/-! ### Decomposable vectors `u₀ ∧ ⋯ ∧ u_{p-1}` -/

/-- The decomposable vector `u₀ ∧ u₁ ∧ ⋯ ∧ u_{p-1} = ε(u₀) ε(u₁) ⋯ ε(u_{p-1}) 1 ∈ Λ n`. -/
def wedge : {p : ℕ} → (Fin p → V n) → Λ n
  | 0, _ => basisVec ∅
  | _ + 1, u => eps n (u 0) (wedge (Fin.tail u))

lemma wedge_zero (u : Fin 0 → V n) : wedge u = basisVec ∅ := rfl

lemma wedge_succ {p : ℕ} (u : Fin (p + 1) → V n) :
    wedge u = eps n (u 0) (wedge (Fin.tail u)) := rfl

lemma wedge_cons {p : ℕ} (v : V n) (u : Fin p → V n) :
    wedge (Fin.cons v u : Fin (p + 1) → V n) = eps n v (wedge u) := by
  rw [wedge_succ, Fin.cons_zero, Fin.tail_cons]

lemma iota_basisVec_empty (v : V n) : iota n v (basisVec ∅) = 0 := by
  have h : ∀ j : Fin n, iotaB j (basisVec ∅) = 0 := fun j => by
    ext K; simp [iotaB_apply, basisVec_apply]
  simp [iota, ofBasisOps_apply, h]

/-- `N (u₀ ∧ ⋯ ∧ u_{p-1}) = p (u₀ ∧ ⋯ ∧ u_{p-1})`. -/
theorem degree_wedge {p : ℕ} (u : Fin p → V n) : degree n (wedge u) = (p : ℂ) • wedge u := by
  induction p with
  | zero => simp [wedge_zero, degree_basisVec]
  | succ p ih =>
    rw [wedge_succ, ← mul_apply_eq_comp, degree_mul_eps,
      mul_apply_eq_comp, add_apply, ih,
      one_apply_eq_self, ← map_smul]
    congr 1; push_cast; rw [add_smul, one_smul]

/-- `γ_Λ (u₀ ∧ ⋯ ∧ u_{p-1}) = (-1)^p (u₀ ∧ ⋯ ∧ u_{p-1})`. -/
theorem grading_wedge {p : ℕ} (u : Fin p → V n) :
    grading n (wedge u) = ((-1) ^ p : ℂ) • wedge u := by
  induction p with
  | zero => simp [wedge_zero, grading_basisVec]
  | succ p ih =>
    rw [wedge_succ, ← mul_apply_eq_comp, grading_mul_eps,
      neg_apply, mul_apply_eq_comp, ih, map_smul, pow_succ,
      mul_neg_one, neg_smul]

lemma wedge_comp_succ_succAbove {p : ℕ} (u : Fin (p + 2) → V n) (k : Fin (p + 1)) :
    wedge (u ∘ k.succ.succAbove) = eps n (u 0) (wedge (Fin.tail u ∘ k.succAbove)) := by
  rw [wedge_succ]
  congr 2
  funext i; simp [Fin.tail]

/-- Vault `statements/exterior_algebra_relations.md`, item 1: `ι(v)` is the derivation
`ι(v)(u₀ ∧ ⋯ ∧ u_p) = ∑ₖ (-1)^k ⟨v, u_k⟩ u₀ ∧ ⋯ û_k ⋯ ∧ u_p` (indices from `0`). -/
theorem iota_wedge (v : V n) {p : ℕ} (u : Fin (p + 1) → V n) :
    iota n v (wedge u) =
      ∑ k : Fin (p + 1), ((-1) ^ (k : ℕ) * ((⟪v, u k⟫_ℝ : ℝ) : ℂ)) • wedge (u ∘ k.succAbove) := by
  have h := eq_sub_of_add_eq (iota_eps_anticomm v (u 0))
  induction p with
  | zero =>
    rw [wedge_succ, ← mul_apply_eq_comp, h, sub_apply,
      smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, wedge_zero, iota_basisVec_empty, map_zero, sub_zero,
      Fin.sum_univ_one]
    simp [wedge_zero]
  | succ p ih =>
    rw [wedge_succ, ← mul_apply_eq_comp, h, sub_apply,
      smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, ih _ (eq_sub_of_add_eq (iota_eps_anticomm v _)), map_sum,
      Fin.sum_univ_succ (n := p + 1)]
    simp only [wedge_comp_succ_succAbove, map_smul, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero, Fin.val_succ, pow_succ, sub_eq_add_neg, ← sum_neg_distrib, ← neg_smul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    congr 1
    simp [Fin.tail]

/-- `ι(v)` kills the vacuum `1 = e_∅` (the case `p = 0` of `iota_wedge`). -/
theorem iota_wedge_zero (v : V n) (u : Fin 0 → V n) : iota n v (wedge u) = 0 :=
  iota_basisVec_empty v

/-- Vault `statements/exterior_inner_product.md`: the Gram determinant formula
`⟨u₀ ∧ ⋯ ∧ u_{p-1}, w₀ ∧ ⋯ ∧ w_{p-1}⟩ = det(⟨uᵢ, wⱼ⟩)`. -/
theorem inner_wedge {p : ℕ} (w u : Fin p → V n) :
    ⟪wedge w, wedge u⟫_ℂ = (Matrix.of fun i j => ((⟪w i, u j⟫_ℝ : ℝ) : ℂ)).det := by
  induction p with
  | zero => simp [wedge_zero, basisVec]
  | succ p ih =>
    rw [wedge_succ w, ← ContinuousLinearMap.adjoint_inner_right, ← iota_eq_adjoint]
    cases p with
    | zero =>
      rw [iota_wedge, Fin.sum_univ_one, inner_smul_right, Matrix.det_fin_one]
      simp [wedge_zero, basisVec]
    | succ p =>
      rw [iota_wedge, inner_sum, Matrix.det_succ_row_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, ih]
      simp only [mul_assoc]
      rfl

/-- Vault `statements/exterior_inner_product.md`: decomposable vectors of different degrees are
orthogonal. -/
theorem inner_wedge_of_ne {p q : ℕ} (w : Fin p → V n) (u : Fin q → V n) (hpq : p ≠ q) :
    ⟪wedge w, wedge u⟫_ℂ = 0 := by
  have h := ContinuousLinearMap.adjoint_inner_right (degree n) (wedge w) (wedge u)
  rw [← ContinuousLinearMap.star_eq_adjoint, degree_isSelfAdjoint.star_eq, degree_wedge,
    degree_wedge, inner_smul_left, inner_smul_right, Complex.conj_natCast] at h
  have hpq' : (q : ℂ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
  exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self])).resolve_left hpq'

/-- The inner product of two decomposable vectors only depends on the inner products of their
factors. -/
theorem inner_wedge_congr {p q : ℕ} (w w' : Fin p → V n) (u u' : Fin q → V n)
    (h : ∀ i j, ⟪w i, u j⟫_ℝ = ⟪w' i, u' j⟫_ℝ) : ⟪wedge w, wedge u⟫_ℂ = ⟪wedge w', wedge u'⟫_ℂ := by
  by_cases hpq : p = q
  · subst hpq; simp only [inner_wedge, h]
  · rw [inner_wedge_of_ne _ _ hpq, inner_wedge_of_ne _ _ hpq]

/-- For a strictly increasing `f`, `e_{f 0} ∧ ⋯ ∧ e_{f (p-1)} = e_{f(Fin p)}`. -/
theorem wedge_stdVec_of_strictMono {p : ℕ} (f : Fin p → Fin n) (hf : StrictMono f) :
    wedge (stdVec ∘ f) = basisVec (univ.image f) := by
  induction p with
  | zero => simp [wedge_zero]
  | succ p ih =>
    have h := ih (f ∘ Fin.succ) (hf.comp Fin.strictMono_succ)
    rw [wedge_succ]
    change eps n (stdVec (f 0)) (wedge (stdVec ∘ (f ∘ Fin.succ))) = _
    rw [h, eps_stdVec, epsB_basisVec]
    have hnot : f 0 ∉ univ.image (f ∘ Fin.succ) := by
      simp only [mem_image, mem_univ, true_and, Function.comp_apply, not_exists]
      exact fun i => (hf (Fin.succ_pos i)).ne'
    have hsgn : sgn (f 0) (univ.image (f ∘ Fin.succ)) = 1 := by
      rw [sgn, filter_false_of_mem, card_empty, pow_zero]
      simp only [mem_image, mem_univ, true_and, Function.comp_apply, forall_exists_index,
        forall_apply_eq_imp_iff, not_lt]
      exact fun i => (hf (Fin.succ_pos i)).le
    rw [ite_eq_right hnot, hsgn, one_smul]
    congr 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]

/-- The standard frame of the subset `I`: `e_{i₁}, …, e_{i_p}` for `I = {i₁ < ⋯ < i_p}`. -/
def sortedVecs (I : Finset (Fin n)) : Fin #I → V n := stdVec ∘ I.orderEmbOfFin rfl

/-- `e_I = e_{i₁} ∧ ⋯ ∧ e_{i_p}`. -/
theorem basisVec_eq_wedge (I : Finset (Fin n)) : basisVec I = wedge (sortedVecs I) := by
  rw [sortedVecs, wedge_stdVec_of_strictMono _ (I.orderEmbOfFin rfl).strictMono,
    image_orderEmbOfFin_univ]

lemma real_inner_stdVec (i j : Fin n) :
    ⟪stdVec i, stdVec j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j

/-- Vault `statements/exterior_inner_product.md`: for **every** orthonormal basis `b` of `ℝⁿ`,
the vectors `b_I = b_{i₁} ∧ ⋯ ∧ b_{i_p}` form an orthonormal family in `Λ n`. -/
theorem orthonormal_wedge (b : Fin n → V n) (hb : Orthonormal ℝ b) :
    Orthonormal ℂ fun I : Finset (Fin n) => wedge (b ∘ I.orderEmbOfFin rfl) := by
  rw [orthonormal_iff_ite]
  intro I J
  rw [inner_wedge_congr _ (sortedVecs I) _ (sortedVecs J), ← basisVec_eq_wedge,
    ← basisVec_eq_wedge]
  · exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single I J
  · intro i j
    simp only [Function.comp_apply, sortedVecs, real_inner_stdVec, orthonormal_iff_ite.mp hb]

/-- The orthonormal basis `(b_I)_I` of `Λ n` attached to an orthonormal basis `b` of `ℝⁿ`. -/
def wedgeONB (b : Fin n → V n) (hb : Orthonormal ℝ b) :
    OrthonormalBasis (Finset (Fin n)) ℂ (Λ n) :=
  OrthonormalBasis.mk (orthonormal_wedge b hb) (by
    have hcard : Fintype.card (Finset (Fin n)) = Module.finrank ℂ (Λ n) := by simp
    rw [← coe_basisOfOrthonormalOfCardEqFinrank (orthonormal_wedge b hb) hcard,
      (basisOfOrthonormalOfCardEqFinrank (orthonormal_wedge b hb) hcard).span_eq])

lemma wedgeONB_apply (b : Fin n → V n) (hb : Orthonormal ℝ b) (I : Finset (Fin n)) :
    wedgeONB b hb I = wedge (b ∘ I.orderEmbOfFin rfl) := by
  simp [wedgeONB]


/-! ### The induced unitary `Λ(g)` (vault `exterior_algebra_operators`, relations item 5) -/

lemma orthonormal_comp_stdVec (g : V n ≃ₗᵢ[ℝ] V n) : Orthonormal ℝ (g ∘ stdVec) :=
  EuclideanSpace.orthonormal_single.comp_linearIsometryEquiv g

/-- The unitary `Λ(g) : Λ n → Λ n` induced by an orthogonal transformation `g ∈ O(n)`:
it maps `e_I = e_{i₁} ∧ ⋯ ∧ e_{i_p}` to `g e_{i₁} ∧ ⋯ ∧ g e_{i_p}`. -/
def extMap (g : V n ≃ₗᵢ[ℝ] V n) : Λ n ≃ₗᵢ[ℂ] Λ n :=
  (EuclideanSpace.basisFun (Finset (Fin n)) ℂ).equiv
    (wedgeONB (g ∘ stdVec) (orthonormal_comp_stdVec g)) (Equiv.refl _)

/-- `Λ(g)` as a bounded operator. -/
def extMapOp (g : V n ≃ₗᵢ[ℝ] V n) : Λ n →L[ℂ] Λ n := (extMap g : Λ n →L[ℂ] Λ n)

lemma extMapOp_apply (g : V n ≃ₗᵢ[ℝ] V n) (x : Λ n) : extMapOp g x = extMap g x := rfl

theorem extMap_basisVec (g : V n ≃ₗᵢ[ℝ] V n) (I : Finset (Fin n)) :
    extMap g (basisVec I) = wedge (g ∘ sortedVecs I) := by
  have := (EuclideanSpace.basisFun (Finset (Fin n)) ℂ).equiv_apply_basis
    (wedgeONB (g ∘ stdVec) (orthonormal_comp_stdVec g)) (Equiv.refl _) I
  rw [EuclideanSpace.basisFun_apply] at this
  rw [extMap, basisVec, this, wedgeONB_apply]
  rfl

/-- Vault definition: `Λ(g)(u₀ ∧ ⋯ ∧ u_{p-1}) = g u₀ ∧ ⋯ ∧ g u_{p-1}`. -/
theorem extMap_wedge (g : V n ≃ₗᵢ[ℝ] V n) {p : ℕ} (u : Fin p → V n) :
    extMap g (wedge u) = wedge (g ∘ u) := by
  have h : (extMap g).symm (wedge (g ∘ u)) = wedge u := by
    ext K
    rw [apply_eq_inner, apply_eq_inner, ← LinearIsometryEquiv.inner_map_eq_flip,
      extMap_basisVec, basisVec_eq_wedge K]
    exact inner_wedge_congr _ _ _ _ fun i j => by
      simp only [Function.comp_apply, LinearIsometryEquiv.inner_map_map]
  rw [← h, LinearIsometryEquiv.apply_symm_apply]

/-- `Λ(g)` is a unitary. -/
theorem extMapOp_mem_unitary (g : V n ≃ₗᵢ[ℝ] V n) :
    extMapOp g ∈ unitary (Λ n →L[ℂ] Λ n) :=
  (Unitary.linearIsometryEquiv.symm (extMap g)).prop

/-- Functoriality: `Λ(g g') = Λ(g) Λ(g')`. -/
theorem extMap_mul (g g' : V n ≃ₗᵢ[ℝ] V n) : extMap (g * g') = extMap g * extMap g' := by
  apply LinearIsometryEquiv.toContinuousLinearEquiv_injective
  apply ContinuousLinearEquiv.coe_injective
  refine ext_basisVec fun I => ?_
  change extMap (g * g') (basisVec I) = extMap g (extMap g' (basisVec I))
  rw [extMap_basisVec, extMap_basisVec, extMap_wedge]
  rfl

/-- Functoriality: `Λ(1) = 1`. -/
theorem extMap_one : extMap (1 : V n ≃ₗᵢ[ℝ] V n) = 1 := by
  apply LinearIsometryEquiv.toContinuousLinearEquiv_injective
  apply ContinuousLinearEquiv.coe_injective
  refine ext_basisVec fun I => ?_
  change extMap 1 (basisVec I) = basisVec I
  rw [extMap_basisVec, basisVec_eq_wedge]
  rfl

/-- `g ↦ Λ(g)` as a group homomorphism `O(n) → U(Λ n)`. -/
def extMapHom : (V n ≃ₗᵢ[ℝ] V n) →* (Λ n ≃ₗᵢ[ℂ] Λ n) where
  toFun := extMap
  map_one' := extMap_one
  map_mul' := extMap_mul

lemma extMapOp_mul (g g' : V n ≃ₗᵢ[ℝ] V n) : extMapOp (g * g') = extMapOp g * extMapOp g' := by
  ext x : 1; simp [extMapOp_apply, extMap_mul]

lemma extMapOp_one : extMapOp (1 : V n ≃ₗᵢ[ℝ] V n) = 1 := by
  ext x : 1; simp [extMapOp_apply, extMap_one]

/-- `Λ(g)* = Λ(g⁻¹)`. -/
theorem star_extMapOp (g : V n ≃ₗᵢ[ℝ] V n) : star (extMapOp g) = extMapOp g⁻¹ := by
  have hu := extMapOp_mem_unitary g
  calc star (extMapOp g) = star (extMapOp g) * (extMapOp g * extMapOp g⁻¹) := by
        rw [← extMapOp_mul, mul_inv_cancel, extMapOp_one, mul_one]
    _ = extMapOp g⁻¹ := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]

/-- Item 5: `Λ(g) ε(v) = ε(gv) Λ(g)`. -/
theorem extMapOp_mul_eps (g : V n ≃ₗᵢ[ℝ] V n) (v : V n) :
    extMapOp g * eps n v = eps n (g v) * extMapOp g := by
  refine ext_basisVec fun I => ?_
  simp only [mul_apply_eq_comp, extMapOp_apply, basisVec_eq_wedge, ← wedge_cons,
    extMap_wedge, Fin.comp_cons]

/-- Item 5: `Λ(g) ι(v) = ι(gv) Λ(g)`. -/
theorem extMapOp_mul_iota (g : V n ≃ₗᵢ[ℝ] V n) (v : V n) :
    extMapOp g * iota n v = iota n (g v) * extMapOp g := by
  have hu := extMapOp_mem_unitary g
  have h := congrArg star (extMapOp_mul_eps g v)
  rw [star_mul, star_mul, ← iota_eq_star, ← iota_eq_star] at h
  set U := extMapOp g
  -- h : ι(v) U* = U* ι(gv)
  calc U * iota n v = U * iota n v * (star U * U) := by rw [Unitary.star_mul_self_of_mem hu,
        mul_one]
    _ = U * (iota n v * star U) * U := by simp only [mul_assoc]
    _ = U * star U * iota n (g v) * U := by rw [h]; simp only [mul_assoc]
    _ = iota n (g v) * U := by rw [Unitary.mul_star_self_of_mem hu, one_mul]

/-- Item 5: `Λ(g) c₊(v) = c₊(gv) Λ(g)`. -/
theorem extMapOp_mul_cPlus (g : V n ≃ₗᵢ[ℝ] V n) (v : V n) :
    extMapOp g * cPlus n v = cPlus n (g v) * extMapOp g := by
  simp only [cPlus, LinearMap.add_apply, mul_add, add_mul, extMapOp_mul_eps, extMapOp_mul_iota]

/-- Item 5: `Λ(g) c₋(v) = c₋(gv) Λ(g)`. -/
theorem extMapOp_mul_cMinus (g : V n ≃ₗᵢ[ℝ] V n) (v : V n) :
    extMapOp g * cMinus n v = cMinus n (g v) * extMapOp g := by
  simp only [cMinus, LinearMap.sub_apply, mul_sub, sub_mul, extMapOp_mul_eps, extMapOp_mul_iota]

/-- Item 5: `Λ(g) N = N Λ(g)`. -/
theorem extMapOp_mul_degree (g : V n ≃ₗᵢ[ℝ] V n) :
    extMapOp g * degree n = degree n * extMapOp g := by
  refine ext_basisVec fun I => ?_
  simp only [mul_apply_eq_comp, extMapOp_apply, degree_basisVec, map_smul,
    extMap_basisVec, degree_wedge]

/-- Item 5: `Λ(g)` is even, `Λ(g) γ_Λ = γ_Λ Λ(g)`. -/
theorem extMapOp_mul_grading (g : V n ≃ₗᵢ[ℝ] V n) :
    extMapOp g * grading n = grading n * extMapOp g := by
  refine ext_basisVec fun I => ?_
  simp only [mul_apply_eq_comp, extMapOp_apply, grading_basisVec, map_smul,
    extMap_basisVec, grading_wedge]

/-- `(u₀, …, u_{p-1}) ↦ u₀ ∧ ⋯ ∧ u_{p-1}` is continuous. -/
theorem continuous_wedge {p : ℕ} : Continuous fun u : Fin p → V n => wedge u := by
  induction p with
  | zero => exact continuous_const
  | succ p ih =>
    have he : Continuous (eps n) := LinearMap.continuous_of_finiteDimensional _
    exact (he.comp (continuous_apply 0)).clm_apply
      (ih.comp (continuous_pi fun i => continuous_apply i.succ))

/-- Continuity of `g ↦ Λ(g)`: a continuous family of orthogonal transformations (continuous as
bounded operators) gives a continuous family of unitaries `Λ(g x)`. -/
theorem continuous_extMapOp {X : Type*} [TopologicalSpace X] {g : X → V n ≃ₗᵢ[ℝ] V n}
    (hg : Continuous fun x => (g x : V n →L[ℝ] V n)) :
    Continuous fun x => extMapOp (g x) := by
  rw [continuous_clm_apply]
  intro y
  have hy : y = ∑ I, y I • basisVec I := by
    ext K; simp [basisVec_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have : (fun x => extMapOp (g x) y) = fun x => ∑ I, y I • wedge (g x ∘ sortedVecs I) := by
    funext x; conv_lhs => rw [hy]
    simp [extMapOp_apply, extMap_basisVec]
  rw [this]
  refine continuous_finsetSum _ fun I _ => ?_
  have hw : Continuous fun x => wedge (g x ∘ sortedVecs I) :=
    continuous_wedge.comp (continuous_pi fun i => hg.clm_apply continuous_const)
  exact hw.const_smul (y I)


/-! ### The exterior algebra of a sum (vault `statements/exterior_algebra_of_a_sum.md`) -/

/-- Coordinate formula for `ofBasisOps`. -/
lemma ofBasisOps_apply_apply (T : Fin n → Λ n →L[ℂ] Λ n) (v : V n) (x : Λ n)
    (K : Finset (Fin n)) : ofBasisOps T v x K = ∑ j, ((v j : ℝ) : ℂ) * T j x K := by
  simp [ofBasisOps_apply, WithLp.ofLp_sum, Finset.sum_apply]

section Sum

variable {k l : ℕ}

/-- The concrete model of the Hilbert space tensor product `Λ_k ⊗ Λ_l`, with orthonormal basis
`e_I ⊗ e_J = EuclideanSpace.single (I, J) 1`. -/
abbrev ΛTensor (k l : ℕ) : Type := EuclideanSpace ℂ (Finset (Fin k) × Finset (Fin l))

@[simp] lemma castAdd_ne_natAdd (a : Fin k) (b : Fin l) : Fin.castAdd l a ≠ Fin.natAdd k b := by
  intro h
  have h1 := congrArg Fin.val h
  have := a.isLt
  simp at h1
  omega

@[simp] lemma natAdd_ne_castAdd (a : Fin k) (b : Fin l) : Fin.natAdd k b ≠ Fin.castAdd l a :=
  (castAdd_ne_natAdd a b).symm

/-- The subset `I ∪ (k + J) ⊆ {0, …, k + l - 1}`. -/
def joinFinset (I : Finset (Fin k)) (J : Finset (Fin l)) : Finset (Fin (k + l)) :=
  I.map ⟨Fin.castAdd l, Fin.castAdd_injective _ _⟩ ∪ J.map ⟨Fin.natAdd k, Fin.natAdd_injective _ _⟩

@[simp] lemma castAdd_mem_joinFinset (I : Finset (Fin k)) (J : Finset (Fin l)) (a : Fin k) :
    Fin.castAdd l a ∈ joinFinset I J ↔ a ∈ I := by
  simp [joinFinset]

@[simp] lemma natAdd_mem_joinFinset (I : Finset (Fin k)) (J : Finset (Fin l)) (b : Fin l) :
    Fin.natAdd k b ∈ joinFinset I J ↔ b ∈ J := by
  simp [joinFinset]

lemma joinFinset_ext {K K' : Finset (Fin (k + l))}
    (h1 : ∀ a : Fin k, Fin.castAdd l a ∈ K ↔ Fin.castAdd l a ∈ K')
    (h2 : ∀ b : Fin l, Fin.natAdd k b ∈ K ↔ Fin.natAdd k b ∈ K') : K = K' := by
  ext x
  exact Fin.addCases (fun a => h1 a) (fun b => h2 b) x

/-- The bijection `(I, J) ↦ I ∪ (k + J)` between pairs of subsets and subsets of `Fin (k + l)`. -/
def finsetSumEquiv (k l : ℕ) : Finset (Fin k) × Finset (Fin l) ≃ Finset (Fin (k + l)) where
  toFun p := joinFinset p.1 p.2
  invFun K := (K.preimage (Fin.castAdd l) (Fin.castAdd_injective _ _).injOn,
    K.preimage (Fin.natAdd k) (Fin.natAdd_injective _ _).injOn)
  left_inv p := by
    obtain ⟨I, J⟩ := p
    ext a <;> simp
  right_inv K := joinFinset_ext (fun a => by simp) (fun b => by simp)

lemma joinFinset_surjective (K : Finset (Fin (k + l))) : ∃ I J, joinFinset I J = K :=
  ⟨_, _, (finsetSumEquiv k l).apply_symm_apply K⟩

lemma card_joinFinset (I : Finset (Fin k)) (J : Finset (Fin l)) :
    #(joinFinset I J) = #I + #J := by
  rw [joinFinset, card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  intro x hx hx'
  simp only [mem_map] at hx hx'
  obtain ⟨a, _, rfl⟩ := hx
  obtain ⟨b, _, he⟩ := hx'
  exact natAdd_ne_castAdd a b he

lemma joinFinset_erase_castAdd (I : Finset (Fin k)) (J : Finset (Fin l)) (a : Fin k) :
    (joinFinset I J).erase (Fin.castAdd l a) = joinFinset (I.erase a) J :=
  joinFinset_ext (fun a' => by simp) (fun b => by simp)

lemma joinFinset_erase_natAdd (I : Finset (Fin k)) (J : Finset (Fin l)) (b : Fin l) :
    (joinFinset I J).erase (Fin.natAdd k b) = joinFinset I (J.erase b) :=
  joinFinset_ext (fun a => by simp) (fun b' => by simp)

lemma joinFinset_insert_castAdd (I : Finset (Fin k)) (J : Finset (Fin l)) (a : Fin k) :
    insert (Fin.castAdd l a) (joinFinset I J) = joinFinset (insert a I) J :=
  joinFinset_ext (fun a' => by simp) (fun b => by simp)

lemma joinFinset_insert_natAdd (I : Finset (Fin k)) (J : Finset (Fin l)) (b : Fin l) :
    insert (Fin.natAdd k b) (joinFinset I J) = joinFinset I (insert b J) :=
  joinFinset_ext (fun a => by simp) (fun b' => by simp)

lemma sgn_castAdd_joinFinset (I : Finset (Fin k)) (J : Finset (Fin l)) (a : Fin k) :
    sgn (Fin.castAdd l a) (joinFinset I J) = sgn a I := by
  have : (joinFinset I J).filter (· < Fin.castAdd l a) = joinFinset (I.filter (· < a)) ∅ :=
    joinFinset_ext (fun a' => by simp only [mem_filter, castAdd_mem_joinFinset, Fin.lt_def,
        Fin.val_castAdd])
      (fun b => by
        have := a.isLt
        simp only [mem_filter, natAdd_mem_joinFinset, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd, notMem_empty, iff_false, not_and]
        omega)
  rw [sgn, sgn, this, card_joinFinset, card_empty, add_zero]

lemma sgn_natAdd_joinFinset (I : Finset (Fin k)) (J : Finset (Fin l)) (b : Fin l) :
    sgn (Fin.natAdd k b) (joinFinset I J) = (-1) ^ #I * sgn b J := by
  have : (joinFinset I J).filter (· < Fin.natAdd k b) = joinFinset I (J.filter (· < b)) :=
    joinFinset_ext (fun a => by
        have := a.isLt
        simp only [mem_filter, castAdd_mem_joinFinset, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd]
        exact and_iff_left (by omega))
      (fun b' => by
        simp only [mem_filter, natAdd_mem_joinFinset, Fin.lt_def,
        Fin.val_natAdd]
        exact and_congr_right fun _ => by omega)
  rw [sgn, sgn, this, card_joinFinset, pow_add]

/-- The unitary `j : Λ_k ⊗ Λ_l → Λ_{k+l}`, `e_I ⊗ e_J ↦ e_{I ∪ (k + J)} = e_I ∧ e_{k+J}`. -/
def sumMap (k l : ℕ) : ΛTensor k l ≃ₗᵢ[ℂ] Λ (k + l) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finsetSumEquiv k l)

/-- `j` as a bounded operator. -/
def sumOp (k l : ℕ) : ΛTensor k l →L[ℂ] Λ (k + l) := (sumMap k l : ΛTensor k l →L[ℂ] Λ (k + l))

/-- `j⁻¹ = j*` as a bounded operator. -/
def sumOpInv (k l : ℕ) : Λ (k + l) →L[ℂ] ΛTensor k l :=
  ((sumMap k l).symm : Λ (k + l) →L[ℂ] ΛTensor k l)

lemma sumMap_apply_joinFinset (z : ΛTensor k l) (I : Finset (Fin k)) (J : Finset (Fin l)) :
    sumMap k l z (joinFinset I J) = z (I, J) := by
  simp only [sumMap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  exact congrArg z.ofLp ((finsetSumEquiv k l).symm_apply_apply (I, J))

/-- `j(e_I ⊗ e_J) = e_{I ∪ (k + J)}`. -/
theorem sumMap_single (I : Finset (Fin k)) (J : Finset (Fin l)) :
    sumMap k l (EuclideanSpace.single (I, J) 1) = basisVec (joinFinset I J) := by
  rw [sumMap, EuclideanSpace.piLpCongrLeft_single]; rfl

/-- The vector `(x, y) ∈ ℝ^{k+l}` built from `x ∈ ℝᵏ` and `y ∈ ℝˡ` (`Fin.append`). -/
def appendVec (x : V k) (y : V l) : V (k + l) := WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

@[simp] lemma appendVec_castAdd (x : V k) (y : V l) (a : Fin k) :
    appendVec x y (Fin.castAdd l a) = x a := Fin.append_left _ _ _

@[simp] lemma appendVec_natAdd (x : V k) (y : V l) (b : Fin l) :
    appendVec x y (Fin.natAdd k b) = y b := Fin.append_right _ _ _

/-- The first `k` coordinates `x` of `(x, y) ∈ ℝ^{k+l}`. -/
def splitL (z : V (k + l)) : V k := WithLp.toLp 2 fun i => z (Fin.castAdd l i)

/-- The last `l` coordinates `y` of `(x, y) ∈ ℝ^{k+l}`. -/
def splitR (z : V (k + l)) : V l := WithLp.toLp 2 fun j => z (Fin.natAdd k j)

@[simp] lemma splitL_appendVec (x : V k) (y : V l) : splitL (appendVec x y) = x := by
  ext i; simp [splitL]

@[simp] lemma splitR_appendVec (x : V k) (y : V l) : splitR (appendVec x y) = y := by
  ext i; simp [splitR]

@[simp] lemma appendVec_split (z : V (k + l)) : appendVec (splitL z) (splitR z) = z := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [splitL]
  · simp [splitR]

variable (k l) in
/-- `ℝ^{k+l} ≅ ℝᵏ × ℝˡ`, `z ↦ (x, y)`, with inverse `(x, y) ↦ appendVec x y`. -/
def splitEquiv : V (k + l) ≃L[ℝ] V k × V l :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (splitL z, splitR z)
      invFun := fun p => appendVec p.1 p.2
      map_add' := fun z w => Prod.ext (by ext i; simp [splitL]) (by ext i; simp [splitR])
      map_smul' := fun c z => Prod.ext (by ext i; simp [splitL]) (by ext i; simp [splitR])
      left_inv := appendVec_split
      right_inv := fun p => Prod.ext (splitL_appendVec _ _) (splitR_appendVec _ _) }

@[simp] lemma splitEquiv_apply (z : V (k + l)) : splitEquiv k l z = (splitL z, splitR z) := rfl

lemma splitEquiv_appendVec (x : V k) (y : V l) : splitEquiv k l (appendVec x y) = (x, y) := by
  simp

variable (k l) in
/-- The homeomorphism `ℝᵏ × ℝˡ ≅ ℝ^{k+l}`, `(x, y) ↦ appendVec x y`. -/
def appendHomeomorph : V k × V l ≃ₜ V (k + l) := (splitEquiv k l).symm.toHomeomorph

@[simp] lemma appendHomeomorph_apply (p : V k × V l) :
    appendHomeomorph k l p = appendVec p.1 p.2 := rfl

/-- The slice `z(·, J) ∈ Λ_k` of `z ∈ Λ_k ⊗ Λ_l`. -/
def sliceLeft (J : Finset (Fin l)) : ΛTensor k l →L[ℂ] Λ k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun I => z (I, J)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The slice `z(I, ·) ∈ Λ_l` of `z ∈ Λ_k ⊗ Λ_l`. -/
def sliceRight (I : Finset (Fin k)) : ΛTensor k l →L[ℂ] Λ l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun J => z (I, J)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] lemma sliceLeft_apply (J : Finset (Fin l)) (z : ΛTensor k l) (I : Finset (Fin k)) :
    sliceLeft J z I = z (I, J) := rfl

@[simp] lemma sliceRight_apply (I : Finset (Fin k)) (z : ΛTensor k l) (J : Finset (Fin l)) :
    sliceRight I z J = z (I, J) := rfl

/-- The operator `X ⊗ 1` on `Λ_k ⊗ Λ_l`: `(X ⊗ 1)(e_I ⊗ e_J) = X e_I ⊗ e_J`. -/
def opTensorOne (X : Λ k →L[ℂ] Λ k) : ΛTensor k l →L[ℂ] ΛTensor k l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun p => X (sliceLeft p.2 z) p.1
      map_add' := fun z w => by ext p; simp
      map_smul' := fun c z => by ext p; simp }

/-- The operator `1 ⊗ Y` on `Λ_k ⊗ Λ_l` (no Koszul sign): `(1 ⊗ Y)(e_I ⊗ e_J) = e_I ⊗ Y e_J`.
The graded tensor `1 ⊗̂ Y` of an odd `Y` is `(γ_Λ ⊗ 1)(1 ⊗ Y)`. -/
def oneTensorOp (Y : Λ l →L[ℂ] Λ l) : ΛTensor k l →L[ℂ] ΛTensor k l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun p => Y (sliceRight p.1 z) p.2
      map_add' := fun z w => by ext p; simp
      map_smul' := fun c z => by ext p; simp }

lemma opTensorOne_apply (X : Λ k →L[ℂ] Λ k) (z : ΛTensor k l) (I J) :
    opTensorOne X z (I, J) = X (sliceLeft J z) I := rfl

lemma oneTensorOp_apply (Y : Λ l →L[ℂ] Λ l) (z : ΛTensor k l) (I J) :
    oneTensorOp Y z (I, J) = Y (sliceRight I z) J := rfl

/-- The graded tensor product `1 ⊗̂ Y = γ_Λ ⊗ Y` of the identity with an odd operator `Y`:
`(1 ⊗̂ Y)(e_I ⊗ e_J) = (-1)^{|I|} e_I ⊗ Y e_J` (Koszul sign). -/
def gradedOneTensorOp (Y : Λ l →L[ℂ] Λ l) : ΛTensor k l →L[ℂ] ΛTensor k l :=
  opTensorOne (grading k) * oneTensorOp Y

lemma gradedOneTensorOp_apply (Y : Λ l →L[ℂ] Λ l) (z : ΛTensor k l) (I J) :
    gradedOneTensorOp Y z (I, J) = (-1) ^ #I * Y (sliceRight I z) J := rfl

/-- The simple tensor `a ⊗ b ∈ Λ_k ⊗ Λ_l`, `(a ⊗ b)(I, J) = a_I b_J`. -/
def tmul (a : Λ k) (b : Λ l) : ΛTensor k l := WithLp.toLp 2 fun p => a p.1 * b p.2

lemma tmul_apply (a : Λ k) (b : Λ l) (I J) : tmul a b (I, J) = a I * b J := rfl

/-- `e_I ⊗ e_J` is the basis vector indexed by `(I, J)`. -/
lemma tmul_basisVec (I : Finset (Fin k)) (J : Finset (Fin l)) :
    tmul (basisVec I) (basisVec J) = EuclideanSpace.single (I, J) 1 := by
  ext p
  obtain ⟨I', J'⟩ := p
  simp only [tmul_apply, basisVec_apply, PiLp.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma sliceLeft_tmul (a : Λ k) (b : Λ l) (J : Finset (Fin l)) :
    sliceLeft J (tmul a b) = b J • a := by
  ext I; simp [tmul_apply, mul_comm]

lemma sliceRight_tmul (a : Λ k) (b : Λ l) (I : Finset (Fin k)) :
    sliceRight I (tmul a b) = a I • b := by
  ext J; simp [tmul_apply]

/-- `(X ⊗ 1)(a ⊗ b) = X a ⊗ b`. -/
theorem opTensorOne_tmul (X : Λ k →L[ℂ] Λ k) (a : Λ k) (b : Λ l) :
    opTensorOne X (tmul a b) = tmul (X a) b := by
  ext p; obtain ⟨I, J⟩ := p
  rw [opTensorOne_apply, sliceLeft_tmul, map_smul, PiLp.smul_apply, tmul_apply, smul_eq_mul,
    mul_comm]

/-- `(1 ⊗ Y)(a ⊗ b) = a ⊗ Y b`. -/
theorem oneTensorOp_tmul (Y : Λ l →L[ℂ] Λ l) (a : Λ k) (b : Λ l) :
    oneTensorOp Y (tmul a b) = tmul a (Y b) := by
  ext p; obtain ⟨I, J⟩ := p
  rw [oneTensorOp_apply, sliceRight_tmul, map_smul, PiLp.smul_apply, tmul_apply, smul_eq_mul]

/-- Koszul sign: `(1 ⊗̂ Y)(a ⊗ b) = γ_Λ a ⊗ Y b`, i.e.
`(1 ⊗̂ Y)(e_I ⊗ e_J) = (-1)^{|I|} e_I ⊗ Y e_J`. -/
theorem gradedOneTensorOp_tmul (Y : Λ l →L[ℂ] Λ l) (a : Λ k) (b : Λ l) :
    gradedOneTensorOp Y (tmul a b) = tmul (grading k a) (Y b) := by
  rw [gradedOneTensorOp, mul_apply_eq_comp, oneTensorOp_tmul,
    opTensorOne_tmul]

lemma sumOp_conj_ext {T : Λ (k + l) →L[ℂ] Λ (k + l)} {S : ΛTensor k l →L[ℂ] ΛTensor k l}
    (h : ∀ z I J, T (sumMap k l z) (joinFinset I J) = S z (I, J)) :
    sumOpInv k l ∘L T ∘L sumOp k l = S := by
  ext z p
  obtain ⟨I, J⟩ := p
  simp only [ContinuousLinearMap.comp_apply, sumOpInv, sumOp]
  rw [← sumMap_apply_joinFinset, ← h]
  simp

/-- `j` is unitary: `j⁻¹ = j*`. -/
theorem sumOpInv_eq_adjoint : sumOpInv k l = ContinuousLinearMap.adjoint (sumOp k l) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  exact LinearIsometryEquiv.inner_map_eq_flip (sumMap k l).symm x y

/-- The increasing enumeration of `I ∪ (k + J)`: first the elements of `I`, then those of
`k + J`. -/
def joinEnum (I : Finset (Fin k)) (J : Finset (Fin l)) : Fin (#I + #J) → Fin (k + l) :=
  Fin.append (Fin.castAdd l ∘ I.orderEmbOfFin rfl) (Fin.natAdd k ∘ J.orderEmbOfFin rfl)

lemma joinEnum_strictMono (I : Finset (Fin k)) (J : Finset (Fin l)) :
    StrictMono (joinEnum I J) := by
  intro i j hij
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b =>
      simp only [joinEnum, Fin.append_left, Function.comp_apply]
      rw [Fin.lt_def] at hij ⊢
      simp only [Fin.val_castAdd] at hij ⊢
      exact Fin.lt_def.mp ((I.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hij))
    | right b =>
      simp only [joinEnum, Fin.append_left, Fin.append_right, Function.comp_apply]
      rw [Fin.lt_def]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      have := (I.orderEmbOfFin rfl a).isLt
      omega
  | right a =>
    induction j using Fin.addCases with
    | left b =>
      rw [Fin.lt_def] at hij
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hij
      have := b.isLt
      omega
    | right b =>
      simp only [joinEnum, Fin.append_right, Function.comp_apply]
      rw [Fin.lt_def] at hij ⊢
      simp only [Fin.val_natAdd] at hij ⊢
      have := Fin.lt_def.mp ((J.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr
        (show (a : ℕ) < b by omega)))
      omega

lemma image_joinEnum (I : Finset (Fin k)) (J : Finset (Fin l)) :
    univ.image (joinEnum I J) = joinFinset I J := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    induction i using Fin.addCases with
    | left a => simp [joinEnum, orderEmbOfFin_mem]
    | right b => simp [joinEnum, orderEmbOfFin_mem]
  · rw [card_joinFinset, card_image_of_injective _ (joinEnum_strictMono I J).injective,
      card_univ, Fintype.card_fin]

/-- `e_{I ∪ (k + J)} = e_I ∧ e_{k+J}`: it is the wedge of the concatenation of the standard
frames `e_{i₁}, …, e_{i_p}` of `I` and `e_{k+j₁}, …, e_{k+j_q}` of `k + J`. -/
theorem basisVec_joinFinset_eq_wedge (I : Finset (Fin k)) (J : Finset (Fin l)) :
    basisVec (joinFinset I J) = wedge (Fin.append (stdVec ∘ Fin.castAdd l ∘ I.orderEmbOfFin rfl)
      (stdVec ∘ Fin.natAdd k ∘ J.orderEmbOfFin rfl)) := by
  have h : Fin.append (stdVec ∘ Fin.castAdd l ∘ I.orderEmbOfFin rfl)
      (stdVec ∘ Fin.natAdd k ∘ J.orderEmbOfFin rfl) = stdVec ∘ joinEnum I J := by
    funext i
    induction i using Fin.addCases with
    | left a => simp [joinEnum]
    | right b => simp [joinEnum]
  rw [h, wedge_stdVec_of_strictMono _ (joinEnum_strictMono I J), image_joinEnum]

/-- Vault: `j(e_I ⊗ e_J) = e_I ∧ e_{k+J}`. -/
theorem sumMap_single_eq_wedge (I : Finset (Fin k)) (J : Finset (Fin l)) :
    sumMap k l (EuclideanSpace.single (I, J) 1) =
      wedge (Fin.append (stdVec ∘ Fin.castAdd l ∘ I.orderEmbOfFin rfl)
        (stdVec ∘ Fin.natAdd k ∘ J.orderEmbOfFin rfl)) := by
  rw [sumMap_single, basisVec_joinFinset_eq_wedge]

/-- `j⁻¹ ε(x, y) j = ε(x) ⊗ 1 + 1 ⊗̂ ε(y)`. -/
theorem sumOp_conj_eps (x : V k) (y : V l) :
    sumOpInv k l ∘L eps (k + l) (appendVec x y) ∘L sumOp k l =
      opTensorOne (eps k x) + gradedOneTensorOp (eps l y) := by
  refine sumOp_conj_ext fun z I J => ?_
  simp only [eps, ofBasisOps_apply_apply, Fin.sum_univ_add, appendVec_castAdd, appendVec_natAdd,
    add_apply, PiLp.add_apply, opTensorOne_apply, gradedOneTensorOp_apply,
    epsB_apply, castAdd_mem_joinFinset, natAdd_mem_joinFinset, sgn_castAdd_joinFinset,
    sgn_natAdd_joinFinset, joinFinset_erase_castAdd, joinFinset_erase_natAdd,
    sumMap_apply_joinFinset, sliceLeft_apply, sliceRight_apply, mul_sum]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

/-- `j⁻¹ ι(x, y) j = ι(x) ⊗ 1 + 1 ⊗̂ ι(y)`. -/
theorem sumOp_conj_iota (x : V k) (y : V l) :
    sumOpInv k l ∘L iota (k + l) (appendVec x y) ∘L sumOp k l =
      opTensorOne (iota k x) + gradedOneTensorOp (iota l y) := by
  refine sumOp_conj_ext fun z I J => ?_
  simp only [iota, ofBasisOps_apply_apply, Fin.sum_univ_add, appendVec_castAdd,
    appendVec_natAdd, add_apply, PiLp.add_apply, opTensorOne_apply,
    gradedOneTensorOp_apply, iotaB_apply, castAdd_mem_joinFinset, natAdd_mem_joinFinset,
    sgn_castAdd_joinFinset, sgn_natAdd_joinFinset, joinFinset_insert_castAdd,
    joinFinset_insert_natAdd, sumMap_apply_joinFinset, sliceLeft_apply, sliceRight_apply,
    mul_sum]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma comp_add_comp {T T' : Λ (k + l) →L[ℂ] Λ (k + l)} :
    sumOpInv k l ∘L (T + T') ∘L sumOp k l =
      sumOpInv k l ∘L T ∘L sumOp k l + sumOpInv k l ∘L T' ∘L sumOp k l := by
  simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

lemma comp_sub_comp {T T' : Λ (k + l) →L[ℂ] Λ (k + l)} :
    sumOpInv k l ∘L (T - T') ∘L sumOp k l =
      sumOpInv k l ∘L T ∘L sumOp k l - sumOpInv k l ∘L T' ∘L sumOp k l := by
  simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

lemma gradedOneTensorOp_add (Y Y' : Λ l →L[ℂ] Λ l) :
    gradedOneTensorOp (k := k) (Y + Y') = gradedOneTensorOp Y + gradedOneTensorOp Y' := by
  ext z p; obtain ⟨I, J⟩ := p
  simp only [add_apply, PiLp.add_apply, gradedOneTensorOp_apply]; ring

lemma gradedOneTensorOp_sub (Y Y' : Λ l →L[ℂ] Λ l) :
    gradedOneTensorOp (k := k) (Y - Y') = gradedOneTensorOp Y - gradedOneTensorOp Y' := by
  ext z p; obtain ⟨I, J⟩ := p
  simp only [sub_apply, PiLp.sub_apply, gradedOneTensorOp_apply]; ring

lemma opTensorOne_add (X X' : Λ k →L[ℂ] Λ k) :
    opTensorOne (l := l) (X + X') = opTensorOne X + opTensorOne X' := by
  ext z p; obtain ⟨I, J⟩ := p
  simp only [add_apply, PiLp.add_apply, opTensorOne_apply]

lemma opTensorOne_sub (X X' : Λ k →L[ℂ] Λ k) :
    opTensorOne (l := l) (X - X') = opTensorOne X - opTensorOne X' := by
  ext z p; obtain ⟨I, J⟩ := p
  simp only [sub_apply, PiLp.sub_apply, opTensorOne_apply]

/-- `j⁻¹ c₊(x, y) j = c₊(x) ⊗ 1 + 1 ⊗̂ c₊(y)`. -/
theorem sumOp_conj_cPlus (x : V k) (y : V l) :
    sumOpInv k l ∘L cPlus (k + l) (appendVec x y) ∘L sumOp k l =
      opTensorOne (cPlus k x) + gradedOneTensorOp (cPlus l y) := by
  simp only [cPlus, LinearMap.add_apply, comp_add_comp, sumOp_conj_eps, sumOp_conj_iota,
    opTensorOne_add, gradedOneTensorOp_add]
  abel

/-- `j⁻¹ c₋(x, y) j = c₋(x) ⊗ 1 + 1 ⊗̂ c₋(y)`. -/
theorem sumOp_conj_cMinus (x : V k) (y : V l) :
    sumOpInv k l ∘L cMinus (k + l) (appendVec x y) ∘L sumOp k l =
      opTensorOne (cMinus k x) + gradedOneTensorOp (cMinus l y) := by
  simp only [cMinus, LinearMap.sub_apply, comp_sub_comp, sumOp_conj_eps, sumOp_conj_iota,
    opTensorOne_sub, gradedOneTensorOp_sub]
  abel

/-- `j⁻¹ N j = N ⊗ 1 + 1 ⊗ N`. -/
theorem sumOp_conj_degree :
    sumOpInv k l ∘L degree (k + l) ∘L sumOp k l =
      opTensorOne (degree k) + oneTensorOp (degree l) := by
  refine sumOp_conj_ext fun z I J => ?_
  simp only [degree_apply, card_joinFinset, sumMap_apply_joinFinset,
    add_apply, PiLp.add_apply, opTensorOne_apply, oneTensorOp_apply,
    sliceLeft_apply, sliceRight_apply]
  push_cast; ring

/-- `j` is even: `j⁻¹ γ_Λ j = γ_Λ ⊗ γ_Λ`. -/
theorem sumOp_conj_grading :
    sumOpInv k l ∘L grading (k + l) ∘L sumOp k l =
      opTensorOne (grading k) * oneTensorOp (grading l) := by
  refine sumOp_conj_ext fun z I J => ?_
  simp only [grading_apply, card_joinFinset, sumMap_apply_joinFinset,
    mul_apply_eq_comp, opTensorOne_apply, oneTensorOp_apply,
    sliceLeft_apply, sliceRight_apply, pow_add, mul_assoc]

end Sum

end IndexTheory.Analysis.Exterior
