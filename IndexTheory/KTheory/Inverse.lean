/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Concordances
public import IndexTheory.KTheory.Comultiplication

@[expose] public section

/-!
# Inverses in `K(A)`: `(E, φ) ⊕ (Eᵒᵖ, φ ∘ ε_𝒮) ∼ (0, 0)`

Vault: `proofs/k_group_is_abelian_group_proof.md` (inverses),
`statements/scalar_clifford_homomorphisms.md`, `statements/graded_sum_properties.md`,
`statements/homotopy_gives_concordance.md`.

Let `G = E ⊕ Eᵒᵖ` and `Φ = φ ⊕ φ ∘ ε_𝒮`, viewed in the unital graded C⋆-algebra `𝓛_A(G)`. The
flip `X(e, e') = (e', e)` is an odd self-adjoint unitary graded-commuting with `Φ(𝒮)`:
`Φ(h) X = X Φ(ε h)`. Hence the scalar Clifford homomorphisms `ψ_s(f) = f₀(s) + f₁(s) X` have images
graded-commuting with `Φ(𝒮)`, and the graded sums `χ_s = Φ ⋆ ψ_s = m_{Φ,ψ_s} ∘ Δ`
(`KTheory/Comultiplication.lean`) are defined. By `graded_sum_properties`:

* `χ_s(𝒮) ⊆ 𝒦_A(G)` (part 5), since all `Φ(a) ψ_s(b)` lie in the ideal `𝒦_A(G)`;
* `χ₀ = Φ ⋆ ε = Φ` (part 4, `ψ₀(f) = f(0) · 1`);
* `s ↦ χ_s(f)` is norm-continuous (part 6) and tends to `0` as `s → ∞` (part 7), since
  `Φ(a) ψ_s(b) → 0`.

Reparametrising by `s = t / (1 - t)` and putting `0` at `t = 1` gives a fixed-carrier homotopy from
`Φ` to `0`, hence `(G, Φ) ∼ (G, 0) ∼ (0, 0)` by `homotopy_gives_concordance`.
-/

open scoped RightActions CStarAlgebra Topology

open Filter

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite SpectralAlgebra

universe u

local notation "I" => unitInterval

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- The inclusion `𝒦_A(E) → 𝓛_A(E)` as a graded ⋆-homomorphism. -/
def compactsIncl (E : GHilb A) : 𝒦[A](E) →⋆ᵍ 𝓛[A](E) where
  toNonUnitalStarAlgHom := NonUnitalStarSubalgebraClass.subtype (𝒦[A](E))
  map_grading' _ := rfl

namespace Cycle

variable (x : Cycle A)

/-! ### The flip `X` on `E ⊕ Eᵒᵖ` -/

/-- The flip `X(e, e') = (e', e)` on `G = E ⊕ Eᵒᵖ`; `X⋆ = X`. -/
def flip : 𝓛[A]((x.sum x.neg).E) :=
  ⟨fun v => HilbertModules.DirectSum.mk (A := A) v.2 v.1,
    fun v => HilbertModules.DirectSum.mk (A := A) v.2 v.1, fun v w => by
      change ⟪v.2, w.1⟫_[A] + ⟪v.1, w.2⟫_[A] = ⟪v.1, w.2⟫_[A] + ⟪v.2, w.1⟫_[A]
      rw [add_comm]⟩

lemma flip_apply (v : (x.sum x.neg).E) :
    x.flip v = HilbertModules.DirectSum.mk (A := A) v.2 v.1 := rfl

lemma flip_mul_flip : x.flip * x.flip = 1 := by
  ext v; rfl

lemma star_flip : star x.flip = x.flip := by
  ext v; rfl

/-- `X` is odd: `γ X γ = -X` for `γ = γ_E ⊕ (-γ_E)`. -/
lemma grading_flip : grading x.flip = -x.flip := by
  ext v
  refine HilbertModules.DirectSum.ext (A := A) ?_ ?_
  · change gradingOp (A := A) (E := x.E.carrier) (-gradingOp (A := A) (E := x.E.carrier) v.2) =
      -(v.2 : x.E.carrier)
    rw [map_neg]
    exact congrArg Neg.neg (GradedHilbertModule.gradingOp_gradingOp (A := A) (E := x.E.carrier) v.2)
  · change -gradingOp (A := A) (gradingOp (A := A) v.1) = -v.1
    rw [GradedHilbertModule.gradingOp_gradingOp]

/-- `X` graded-commutes with `Φ(𝒮)`: `Φ(h) X = X Φ(ε h)`. -/
lemma op_mul_flip (h : 𝒮) :
    (x.sum x.neg).op h * x.flip = x.flip * (x.sum x.neg).op (grading h) := by
  ext v
  refine HilbertModules.DirectSum.ext (A := A) ?_ ?_
  · change x.op h (v.2 : x.E.carrier) = x.op (grading (grading h)) (v.2 : x.E.carrier)
    rw [Grading.grading_grading]
  · rfl

/-! ### The graded sums `χ_s = Φ ⋆ ψ_s` -/

/-- `Φ = φ ⊕ φ ∘ ε_𝒮` as a graded ⋆-homomorphism into `𝓛_A(G)`. -/
def bigPhi : 𝒮 →⋆ᵍ 𝓛[A]((x.sum x.neg).E) := (compactsIncl _).comp (x.sum x.neg).φ

@[simp] lemma bigPhi_apply (f : 𝒮) : x.bigPhi f = (x.sum x.neg).op f := rfl

/-- The scalar Clifford homomorphism `ψ_s(f) = f₀(s) + f₁(s) X` for the flip `X`. -/
def psi (s : ℝ) : 𝒮 →⋆ᵍ 𝓛[A]((x.sum x.neg).E) :=
  scalarClifford x.flip x.flip_mul_flip x.star_flip x.grading_flip s

omit [PartialOrder A] [StarOrderedRing A] in
lemma oddPart_of_isEven {b : 𝒮} (hb : IsEven b) (s : ℝ) : oddPart b s = 0 := by
  have := congrArg (fun f : 𝒮 => f s) hb
  simp only [SpectralAlgebra.grading_apply] at this
  simp [oddPart, this]

omit [PartialOrder A] [StarOrderedRing A] in
lemma evenPart_of_isOdd {b : 𝒮} (hb : IsOdd b) (s : ℝ) : evenPart b s = 0 := by
  have := congrArg (fun f : 𝒮 => f s) hb
  simp only [SpectralAlgebra.grading_apply, SpectralAlgebra.neg_apply] at this
  simp [evenPart, this]

/-- `Φ(𝒮)` and `ψ_s(𝒮)` graded-commute, since `X` graded-commutes with `Φ(𝒮)`. -/
lemma gradedCommute_psi (s : ℝ) : GradedHom.GradedCommute x.bigPhi (x.psi s) where
  even_left a b ha := by
    have hX : x.bigPhi a * x.flip = x.flip * x.bigPhi a := by
      rw [bigPhi_apply, x.op_mul_flip, ha]
    simp only [psi, scalarClifford_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hX]
  even_right _ _ hb := by
    simp [psi, scalarClifford_apply, oddPart_of_isEven hb]
  odd_odd a b ha hb := by
    have hX : x.bigPhi a * x.flip = -(x.flip * x.bigPhi a) := by
      rw [bigPhi_apply, x.op_mul_flip, ha]
      change x.flip * x.bigPhi (-a) = _
      rw [map_neg, mul_neg]; rfl
    simp only [psi, scalarClifford_apply, evenPart_of_isOdd hb, zero_smul, zero_add,
      smul_mul_assoc, mul_smul_comm, hX, smul_neg, neg_neg]

/-- `χ_s = Φ ⋆ ψ_s` in `𝓛_A(G)`. -/
def chiL (s : ℝ) : 𝒮 →⋆ᵍ 𝓛[A]((x.sum x.neg).E) :=
  gradedSum x.bigPhi (x.psi s) (x.gradedCommute_psi s)

/-- `χ_s(f) ∈ 𝒦_A(G)` (vault `graded_sum_properties`, part 5). -/
lemma chiL_mem (s : ℝ) (f : 𝒮) : x.chiL s f ∈ 𝒦[A]((x.sum x.neg).E) :=
  gradedSum_mem _ _ _ (𝒦[A]((x.sum x.neg).E)).toNonUnitalStarSubalgebra
    (ClosedStarIdeal.isClosed _)
    (fun a _ => (𝒦[A]((x.sum x.neg).E)).mul_mem_right ((x.sum x.neg).φ a).2 _) f

/-- `χ_s` as a graded ⋆-homomorphism into `𝒦_A(G)`. -/
def chi (s : ℝ) : 𝒮 →⋆ᵍ 𝒦[A]((x.sum x.neg).E) where
  toNonUnitalStarAlgHom := NonUnitalStarAlgHom.codRestrict (x.chiL s).toNonUnitalStarAlgHom
    (𝒦[A]((x.sum x.neg).E)).toNonUnitalStarSubalgebra (x.chiL_mem s)
  map_grading' f := Subtype.ext ((x.chiL s).map_grading f)

@[simp] lemma coe_chi_apply (s : ℝ) (f : 𝒮) :
    ((x.chi s f : 𝒦[A]((x.sum x.neg).E)) : 𝓛[A]((x.sum x.neg).E)) = x.chiL s f := rfl

/-- `χ₀ = Φ ⋆ ε = Φ` (vault `graded_sum_properties`, part 4). -/
lemma chi_zero : x.chi 0 = (x.sum x.neg).φ := by
  have key : ∀ (ψ' : 𝒮 →⋆ᵍ 𝓛[A]((x.sum x.neg).E)) (_ : ψ' = counit)
      (h' : GradedHom.GradedCommute x.bigPhi ψ'), gradedSum x.bigPhi ψ' h' = x.bigPhi := by
    rintro ψ' rfl h'; exact gradedSum_counit x.bigPhi
  have h := key (x.psi 0) scalarClifford_zero (x.gradedCommute_psi 0)
  ext f : 1
  apply Subtype.ext
  rw [coe_chi_apply, chiL, h]; rfl

lemma continuous_chiL (f : 𝒮) : Continuous fun s => x.chiL s f :=
  continuous_gradedSum_family (fun _ => x.bigPhi) x.psi x.gradedCommute_psi
    (fun _ b => continuous_const.mul (continuous_scalarClifford b)) f

/-- `χ_s(f) → 0` as `s → ∞` (vault `graded_sum_properties`, part 7). -/
lemma tendsto_chiL (f : 𝒮) : Tendsto (fun s => x.chiL s f) atTop (𝓝 0) :=
  tendsto_gradedSum_family (fun _ => x.bigPhi) x.psi x.gradedCommute_psi
    (fun a b => by
      have := (tendsto_scalarClifford (X := x.flip) (hX1 := x.flip_mul_flip) (hXs := x.star_flip)
        (hXo := x.grading_flip) b).const_mul (x.bigPhi a)
      rw [mul_zero] at this
      exact this) f

/-! ### The homotopy from `Φ` to `0` -/

/-- The reparametrisation `s = t / (1 - t)` of `[0, 1)` onto `[0, ∞)`. -/
def reparam (t : I) : ℝ := (t : ℝ) / (1 - t)

/-- The fixed-carrier homotopy `t ↦ χ_{t/(1-t)}` for `t < 1`, `0` at `t = 1`. -/
def chiFamilyFun (t : I) : 𝒮 →⋆ᵍ 𝒦[A]((x.sum x.neg).E) :=
  if (t : ℝ) = 1 then 0 else x.chi (reparam t)

lemma continuous_chiFamily (f : 𝒮) :
    Continuous fun t => ((x.chiFamilyFun t f : 𝒦[A]((x.sum x.neg).E)) :
      𝓛[A]((x.sum x.neg).E)) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : ℝ) = 1
  · -- at `t = 1`: decay of `χ_s(f)` as `s → ∞`
    have hval : ((x.chiFamilyFun t f : 𝒦[A]((x.sum x.neg).E)) : 𝓛[A]((x.sum x.neg).E)) = 0 := by
      simp [chiFamilyFun, ht]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp (x.tendsto_chiL f) ε hε
    have hnhds : {t' : I | max S 0 / (1 + max S 0) < (t' : ℝ)} ∈ 𝓝 t := by
      refine (isOpen_lt continuous_const continuous_subtype_val).mem_nhds ?_
      change max S 0 / (1 + max S 0) < (t : ℝ)
      rw [ht, div_lt_one (by positivity)]; linarith
    filter_upwards [hnhds] with t' ht'
    by_cases h1 : (t' : ℝ) = 1
    · have h0 : ((x.chiFamilyFun t' f : 𝒦[A]((x.sum x.neg).E)) : 𝓛[A]((x.sum x.neg).E)) = 0 := by
        simp [chiFamilyFun, h1]
      rw [h0, dist_self]; exact hε
    · have hlt : (t' : ℝ) < 1 := lt_of_le_of_ne t'.2.2 h1
      have hpos : 0 < 1 - (t' : ℝ) := by linarith
      have hreparam : S ≤ reparam t' := by
        rw [reparam, le_div_iff₀ hpos]
        have : max S 0 < (t' : ℝ) * (1 + max S 0) := by
          rwa [div_lt_iff₀ (by positivity)] at ht'
        nlinarith [le_max_left S 0, le_max_right S 0]
      simp only [chiFamilyFun, h1, ↓reduceIte, coe_chi_apply]
      exact hS _ hreparam
  · -- for `t < 1` the family is `χ_{t/(1-t)}` near `t`
    have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
    have hnhds : {t' : I | (t' : ℝ) < 1} ∈ 𝓝 t :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt
    have hcont : ContinuousAt (fun t' : I => x.chiL (reparam t') f) t := by
      refine (x.continuous_chiL f).continuousAt.comp ?_
      exact (continuous_subtype_val.continuousAt).div
        (continuous_const.sub continuous_subtype_val).continuousAt (by simpa [sub_eq_zero] using
          (Ne.symm ht))
    refine hcont.congr ?_
    filter_upwards [hnhds] with t' ht'
    simp [chiFamilyFun, ht'.ne]

/-- The homotopy `t ↦ χ_{t/(1-t)}`, `1 ↦ 0`, from `Φ` to `0`. -/
def chiFamily : HomFamily 𝒮 A (x.sum x.neg).E := ⟨x.chiFamilyFun, x.continuous_chiFamily⟩

lemma chiFamily_zero : x.chiFamily.toFun 0 = (x.sum x.neg).φ := by
  change x.chiFamilyFun 0 = _
  simp [chiFamilyFun, reparam, chi_zero]

lemma chiFamily_one : x.chiFamily.toFun 1 = 0 := by
  change x.chiFamilyFun 1 = _
  simp [chiFamilyFun]

/-- `(E, 0) ∼ (0, 0)`: `(0, 0) ∼ (0, 0) ⊕ (E, 0) ≅ (E, 0) ⊕ (0, 0) ≅ (E, 0)`. -/
lemma Equiv.zeroOn_zero (E : GHilb A) : Cycle.Equiv (zeroOn E) (zero A) :=
  (((Equiv.zeroSummand (zero A) E).trans (.of_iso (sum_comm_iso _ _))).trans
    (.of_iso (sum_zero_iso _))).symm

/-- Vault `k_group_is_abelian_group`, item 3: `(E, φ) ⊕ (Eᵒᵖ, φ ∘ ε_𝒮) ∼ (0, 0)`. -/
theorem sum_neg_equiv_zero : Cycle.Equiv (x.sum x.neg) (zero A) := by
  have h := Equiv.of_homFamily x.chiFamily
  rw [x.chiFamily_zero, x.chiFamily_one] at h
  exact h.trans (Equiv.zeroOn_zero _)

end Cycle

end IndexTheory.KTheory

end
