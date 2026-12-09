/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.StandardModule
public import IndexTheory.Real.Concordances

@[expose] public section

/-!
# Real Kasparov stabilization

Vault: `statements/graded_kasparov_stabilization.md`,
`proofs/graded_kasparov_stabilization_proof.md` (Real versions: "the proof splits multiplier
generators into homogeneous (and Real) parts").

* `Adjointable.realConj_absOp`: for Real `s`, `|s| = (s⋆ s)^{1/2}` is Real, since `τ |s| τ` is a
  positive square root of `s⋆ s` (as `γ |s| γ` in the plain `grading_absOp`). Hence the polar
  unitary of a Real `s` is Real (`isReal_polarUnitary`).
* `Stabilization.isReal_op`: the operator `s = ∑ λ_p (g_p i_p⋆, 2⁻ⁿ i_p i_p⋆)` is Real for Real
  coordinates and Real generators; so the stabilization unitary is Real.
* `realGen m`: Real generators `(m + τ m τ)/2`, `(m - τ m τ)/2i` spanning what the `m` span.
* `exists_isReal_stabilization`: for Real standard coordinates on `H` and `E` countably generated
  in the multiplier module, there is a Real even unitary `E ⊕ H → H`.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj MulOpposite Adjointable

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule A H] [RealHilbertModule A H]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G] [CompleteSpace G]
  [GradedHilbertModule A G] [RealHilbertModule A G]

/-! ### Real maps -/

lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.smul_of_conj_eq {t : 𝓛[A](H, G)}
    (ht : t.IsReal) {c : ℂ} (hc : (starRingEnd ℂ) c = c) : (c • t).IsReal := fun x => by
  change c • t _ = realOp (A := A) (c • t x)
  rw [ht, (realOp (A := A)).map_smulₛₗ, hc]

lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.gradingConjMap {t : 𝓛[A](H, G)}
    (ht : t.IsReal) : (gradingConjMap t).IsReal := fun x => by
  rw [gradingConjMap_apply, gradingConjMap_apply, ← RealHilbertModule.realOp_gradingOp, ht,
    RealHilbertModule.realOp_gradingOp]

lemma degreeSign_conj (d : Bool) : (starRingEnd ℂ) (degreeSign d) = degreeSign d := by
  cases d <;> simp [degreeSign]

lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.homogeneousPart {t : 𝓛[A](H, G)}
    (ht : t.IsReal) (d : Bool) : (homogeneousPart d t).IsReal :=
  (ht.add (ht.gradingConjMap.smul_of_conj_eq (degreeSign_conj d))).smul_of_conj_eq
    (by rw [map_inv₀, map_ofNat])

/-! ### The polar decomposition of a Real map -/

section Polar

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

lemma realConj_adj_comp {s : 𝓛[A](H, G)} (hs : s.IsReal) : realConj (s.adj.comp s) = s.adj.comp s :=
  Adjointable.ext fun x => by
    rw [realConj_adjointable_apply, comp_apply, comp_apply, hs, hs.adj,
      RealHilbertModule.realOp_realOp]

/-- `|s|` is Real for Real `s`: `τ |s| τ` is a positive square root of `s⋆ s`. -/
lemma realConj_absOp {s : 𝓛[A](H, G)} (hs : s.IsReal) : realConj (absOp s) = absOp s :=
  (CFC.sqrt_unique (by
      rw [← realConj_mul]
      exact (congrArg realConj (absOp_mul_self s)).trans (realConj_adj_comp hs))
    (realConj_nonneg (CFC.sqrt_nonneg (s.adj.comp s)))).symm

lemma isReal_absOp {s : 𝓛[A](H, G)} (hs : s.IsReal) : (absOp s).IsReal := fun x => by
  have h := congrArg (fun T : 𝓛[A](H) => T (realOp (A := A) x)) (realConj_absOp hs)
  simp only [realConj_adjointable_apply, RealHilbertModule.realOp_realOp] at h
  exact h.symm

end Polar

/-- The polar unitary of a Real map is Real. -/
lemma isReal_polarUnitary {s : 𝓛[A](H, G)} (hs : s.IsReal) (hd : DenseRange s)
    (hd' : DenseRange s.adj) (he : s.IsEvenMap) : (polarUnitary s hd hd' he).IsReal := fun u => by
  change polarIsometry s hd hd' (realOp (A := A) u) = realOp (A := A) (polarIsometry s hd hd' u)
  refine (denseRange_absOp hd hd').induction_on u
    (isClosed_eq ((polarIsometry s hd hd').continuous.comp continuous_realOp)
      (continuous_realOp.comp (polarIsometry s hd hd').continuous)) fun x => ?_
  rw [← isReal_absOp hs, polarIsometry_absOp, polarIsometry_absOp, hs]

/-! ### The stabilization operator -/

namespace Stabilization

open HilbertModules.Stabilization

variable (c : StandardCoordinates A H) (m : ℕ → 𝓛[A](A, E))

lemma weight_conj (p : Bool × ℕ) : (starRingEnd ℂ) (weight m p) = weight m p := by
  simp [weight, map_inv₀, map_ofNat]

lemma isReal_summand (hc : c.IsReal) (hm : ∀ n, (m n).IsReal) (p : Bool × ℕ) :
    (summand c m p).IsReal :=
  ((isReal_inl.comp (((hm _).homogeneousPart _).comp (hc p).adj)).add
    ((isReal_inr.comp ((hc p).comp (hc p).adj)).smul_of_conj_eq
      (by rw [map_pow, map_inv₀, map_ofNat]))).smul_of_conj_eq (weight_conj m p)

lemma isReal_op (hc : c.IsReal) (hm : ∀ n, (m n).IsReal) : (op c m).IsReal := fun x => by
  have h1 := hasSum_op_apply c m (realOp (A := A) x)
  have h2 := (hasSum_op_apply c m x).map (realOp (A := A) : (E ⊕[A] H) →ₗ⋆[ℂ] (E ⊕[A] H))
    continuous_realOp
  have hfun : (fun p => summand c m p (realOp (A := A) x)) =
      (realOp (A := A) : (E ⊕[A] H) →ₗ⋆[ℂ] (E ⊕[A] H)) ∘ fun p => summand c m p x :=
    funext fun p => isReal_summand c m hc hm p x
  rw [hfun] at h1
  exact h1.unique h2

/-- The stabilization unitary of Real coordinates and Real generators is Real. -/
lemma isReal_unitary (hc : c.IsReal) (hm : ∀ n, (m n).IsReal)
    (hd : Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => m q.1 q.2) : Set E)) :
    (unitary c m hd).IsReal :=
  (isReal_polarUnitary (isReal_op c m hc hm) _ _ _).symm

end Stabilization

/-! ### Real generators -/

section Generators

/-- `τ t τ` for an adjointable map `t : H → G`, with adjoint `τ t⋆ τ`. -/
def realConjMap (t : 𝓛[A](H, G)) : 𝓛[A](H, G) :=
  ⟨fun x => realOp (A := A) (t (realOp (A := A) x)),
    fun y => realOp (A := A) (t.adjoint (realOp (A := A) y)), fun x y => by
      rw [hinner_realOp_left, Adjointable.hinner_adjoint, hinner_realOp_left, realConj_realConj]⟩

@[simp] lemma realConjMap_apply (t : 𝓛[A](H, G)) (x : H) :
    realConjMap t x = realOp (A := A) (t (realOp (A := A) x)) := rfl

/-- The Real part `(t + τ t τ)/2`. -/
def realPartMap (t : 𝓛[A](H, G)) : 𝓛[A](H, G) := (2⁻¹ : ℂ) • (t + realConjMap t)

/-- The imaginary part `(t - τ t τ)/2i`. -/
def imagPartMap (t : 𝓛[A](H, G)) : 𝓛[A](H, G) := (-(Complex.I / 2)) • (t - realConjMap t)

lemma isReal_realPartMap (t : 𝓛[A](H, G)) : (realPartMap t).IsReal := fun x => by
  change (2⁻¹ : ℂ) • (t _ + realOp (A := A) (t (realOp (A := A) (realOp (A := A) x)))) =
    realOp (A := A) ((2⁻¹ : ℂ) • (t x + realOp (A := A) (t (realOp (A := A) x))))
  rw [RealHilbertModule.realOp_realOp, (realOp (A := A)).map_smulₛₗ, _root_.map_add,
    RealHilbertModule.realOp_realOp, add_comm]
  congr 1
  rw [map_inv₀, map_ofNat]

lemma isReal_imagPartMap (t : 𝓛[A](H, G)) : (imagPartMap t).IsReal := fun x => by
  change (-(Complex.I / 2)) • (t _ - realOp (A := A) (t (realOp (A := A) (realOp (A := A) x)))) =
    realOp (A := A) ((-(Complex.I / 2)) • (t x - realOp (A := A) (t (realOp (A := A) x))))
  rw [RealHilbertModule.realOp_realOp, (realOp (A := A)).map_smulₛₗ, _root_.map_sub,
    RealHilbertModule.realOp_realOp, ← neg_sub, smul_neg, ← neg_smul]
  congr 1
  rw [_root_.map_neg, map_div₀, Complex.conj_I, map_ofNat]
  ring

lemma realPartMap_add_imagPartMap (t : 𝓛[A](H, G)) (x : H) :
    realPartMap t x + Complex.I • imagPartMap t x = t x := by
  change (2⁻¹ : ℂ) • (t x + realConjMap t x) +
    Complex.I • ((-(Complex.I / 2)) • (t x - realConjMap t x)) = t x
  rw [smul_smul, show Complex.I * -(Complex.I / 2) = 2⁻¹ by
    field_simp; rw [Complex.I_sq]; ring, ← smul_add]
  rw [add_add_sub_cancel, ← two_smul ℂ (t x), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The Real generators `m'_{2n} = Re m_n`, `m'_{2n+1} = Im m_n`. -/
def realGen (m : ℕ → 𝓛[A](A, E)) (n : ℕ) : 𝓛[A](A, E) :=
  if n % 2 = 0 then realPartMap (m (n / 2)) else imagPartMap (m (n / 2))

lemma isReal_realGen (m : ℕ → 𝓛[A](A, E)) (n : ℕ) : (realGen m n).IsReal := by
  unfold realGen; split_ifs
  · exact isReal_realPartMap _
  · exact isReal_imagPartMap _

lemma dense_realGen {m : ℕ → 𝓛[A](A, E)}
    (hd : Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => m q.1 q.2) : Set E)) :
    Dense (Submodule.span ℂ (Set.range fun q : ℕ × A => realGen m q.1 q.2) : Set E) := by
  refine hd.mono (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨n, a⟩, rfl⟩
  have h0 : realGen m (2 * n) a = realPartMap (m n) a := by simp [realGen]
  have h1 : realGen m (2 * n + 1) a = imagPartMap (m n) a := by
    simp [realGen, Nat.add_mod, show (2 * n + 1) / 2 = n by omega]
  change m n a ∈ _
  rw [← realPartMap_add_imagPartMap (m n) a, ← h0, ← h1]
  exact add_mem (Submodule.subset_span ⟨(2 * n, a), rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(2 * n + 1, a), rfl⟩))

end Generators

/-- **Real Kasparov stabilization** (vault `graded_kasparov_stabilization`, Real version): for
Real standard coordinates on `H` and `E` countably generated in the multiplier module, there is
a Real even unitary `E ⊕ H → H`. -/
theorem exists_isReal_stabilization (c : StandardCoordinates A H) (hc : c.IsReal)
    (hE : CountablyGeneratedInMultiplier A E) :
    ∃ U : EvenUnitary A (E ⊕[A] H) H, U.IsReal := by
  obtain ⟨m, hm⟩ := hE
  exact ⟨_, Stabilization.isReal_unitary c (realGen m) hc (isReal_realGen m) (dense_realGen hm)⟩

end IndexTheory.Real
