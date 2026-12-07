/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Cfc
public import IndexTheory.Real.FunctionAlgebras
public import IndexTheory.KTheory.SpectralPathLifting
public import IndexTheory.Real.Suspension

@[expose] public section

/-!
# The Real Cayley correspondence and Real path lifting

Vault: `definitions/cayley_elements.md`, `statements/cayley_correspondence.md`,
`statements/spectral_homomorphism_path_lifting.md`, `statements/cayley_symmetrization.md`
(Real versions).

A graded ⋆-homomorphism `φ : 𝒮 → D` into a Real algebra is Real iff its quasi-Cayley element
`r = φ(κ - 1)` satisfies `τ(r) = r⋆` (`IsRealCayley`): `τ_𝒮(κ - 1) = (κ - 1)⋆`, and conversely
`τ(cfcₙ (Gc f) r) = cfcₙ (z ↦ conj Gc f (conj z)) (r⋆) = cfcₙ (conj ∘ Gc f) r = cfcₙ (Gc f̄) r`
(`realConj_cfcₙ`, `cfcₙ_comp_star`).

**Real lifting step** (`exists_isRealCayley_lift`). The plain step lifts `R'` to
`stepLift R (symLog R k₀)` for any self-adjoint lift `k₀` of the logarithm `k` of
`(1 + Q R)⋆ (1 + R')` (`isQuasiCayley_lift_spec`). For Real `R`, `R'`, the logarithm satisfies
`τ(k) = (1 + Q R) k (1 + Q R)⋆` (`τ` is conjugate-linear, so it reverses the sign of
`arg(1 + ·)` compared with `ε`). A lift is first `τ`-symmetrized,
`k₀' = (k₀ + (1 + R)⋆ τ(k₀) (1 + R))/2`; the plain `ε`-symmetrization keeps this property, and
then `τ(R₁) = R₁⋆` follows as `ε(R₁) = R₁⋆` does in the plain proof.

**Real path lifting** (`exists_lift_path_realHom`): the plain induction
`exists_quasiCayley_path_lift`, with the property `IsRealCayley` and the Real step.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

variable {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]

/-- The Real Cayley condition `τ(r) = r⋆`. -/
def IsRealCayley (r : D) : Prop := realConj r = star r

lemma isRealCayley_map {E : Type*} [NonUnitalCStarAlgebra E] [Grading E] [RealStructure E]
    {r : D} (hr : IsRealCayley r) (φ : D →⋆ᵍ E) (hφ : φ.IsReal) : IsRealCayley (φ r) := by
  rw [IsRealCayley, ← hφ, hr, map_star]

/-- The quasi-Cayley element of a Real homomorphism satisfies `τ(r) = r⋆`. -/
lemma isRealCayley_apply_cayley {φ : 𝒮 →⋆ᵍ D} (hφ : φ.IsReal) : IsRealCayley (φ cayley) := by
  rw [IsRealCayley, ← hφ, realConj_spectral, map_star]

/-- Vault `cayley_correspondence` (Real version): the homomorphism `φ_r` of a quasi-Cayley
element with `τ(r) = r⋆` is Real. -/
theorem isReal_homOfQuasiCayley {r : D} (hr : IsQuasiCayley r) (hτ : IsRealCayley r) :
    (homOfQuasiCayley r hr).IsReal := fun f => by
  have hn := hr.isStarNormal
  have hcont := hr.continuousOn_Gc f
  rw [homOfQuasiCayley_apply, homOfQuasiCayley_apply, realConj_spectral,
    realConj_cfcₙ (Gc f) r hcont (Gc_zero f) hn, hτ]
  have hstar : ContinuousOn (fun z => star (Gc f (star z))) (star '' quasispectrum ℂ r) := by
    refine continuous_star.comp_continuousOn ((continuousOn_Gc f).comp
      continuous_star.continuousOn ?_)
    rintro _ ⟨z, hz, rfl⟩
    rw [star_star]
    exact hr.quasispectrum_subset hz
  rw [← cfcₙ_comp_star (fun z => star (Gc f (star z))) r hstar (by simp) hn]
  simp only [star_star]
  exact congrArg (fun g => cfcₙ g r) (funext fun z => Gc_star f z)

/-! ### Algebra with `τ` -/

lemma realConj_qconjFun (r x : D) :
    realConj (qconjFun r x) = qconjFun (realConj r) (realConj x) := by
  simp only [qconjFun, realConj_add, realConj_mul, realConj_star]

lemma IsRealCayley.realConj_star {r : D} (hr : IsRealCayley r) : realConj (star r) = r := by
  rw [IndexTheory.Real.realConj_star, hr, star_star]

lemma _root_.IndexTheory.KTheory.IsQuasiUnitary.realConj {r : D} (hr : IsQuasiUnitary r) :
    IsQuasiUnitary (realConj r) :=
  ⟨by rw [← realConj_star, ← realConj_mul, ← realConj_add, ← realConj_add, hr.star_mul,
      realConj_zero],
    by rw [← realConj_star, ← realConj_mul, ← realConj_add, ← realConj_add, hr.mul_star,
      realConj_zero]⟩

/-! ### The Real lifting step -/

section Step

variable {D' E : Type*} [NonUnitalCStarAlgebra D'] [Grading D'] [RealStructure D']
  [NonUnitalCStarAlgebra E] [Grading E] [RealStructure E]

/-- `τ(k) = (1 + S) k (1 + S)⋆` for the logarithm `k` of `(1 + S)⋆ (1 + R')`, with `S`, `R'`
Real-Cayley. -/
lemma realConj_stepLog {S R' : D} (hS : IsQuasiCayley S) (hSτ : IsRealCayley S)
    (hR' : IsQuasiCayley R') (hR'τ : IsRealCayley R') (hnorm : ‖R' - S‖ < 2 / 3) :
    realConj (stepLog S R') = qconjFun S (stepLog S R') := by
  have hsu := hS.isQuasiUnitary
  have hqu := isQuasiUnitary_stepQuot hsu hR'.isQuasiUnitary
  have hq2 := norm_stepQuot_lt hsu hnorm
  -- `τ(q) = (1 + S) q⋆ (1 + S)⋆`
  have hτq : realConj (stepQuot S R') = qconjFun S (star (stepQuot S R')) := by
    rw [stepQuot, realConj_add, realConj_add, realConj_mul, realConj_star, hSτ, star_star, hR'τ]
    exact grading_step_aux hsu R'
  have hτqu : IsQuasiUnitary (realConj (stepQuot S R')) := hqu.realConj
  have hτq2 : ‖realConj (stepQuot S R')‖ < 2 := by rw [norm_realConj]; exact hq2
  rw [stepLog, realConj_cfcₙ argFun _ (hqu.continuousOn_argFun hq2) argFun_zero hqu.isStarNormal]
  have hc : cfcₙ (fun z => star (argFun (star z))) (realConj (stepQuot S R')) =
      cfcₙ (fun z => -argFun z) (realConj (stepQuot S R')) :=
    cfcₙ_congr fun z hz => by
      rw [star_argFun, argFun_star (hτqu.one_add_mem_slitPlane hτq2 hz)]
  rw [hc, cfcₙ_neg argFun _, hτq, cfcₙ_argFun_qconjFun_star hsu hqu hq2, neg_neg]

/-- **Real lifting step.** As `exists_isQuasiCayley_lift`, for Real `Q`, `e` and Real-Cayley `R`,
`R'`: the lift can be chosen Real-Cayley. -/
theorem exists_isRealCayley_lift (Q : D →⋆ᵍ D') (hQ : Q.IsReal) (e : D →⋆ᵍ E) (he : e.IsReal)
    {E' : Type*} [NonUnitalCStarAlgebra E'] [Grading E'] (e' : D' →⋆ᵍ E')
    (H : ∀ k : D', IsSelfAdjoint k → e' k = 0 →
      ∃ k₀ : D, IsSelfAdjoint k₀ ∧ Q k₀ = k ∧ e k₀ = 0)
    {R : D} (hR : IsQuasiCayley R) (hRτ : IsRealCayley R) {R' : D'} (hR' : IsQuasiCayley R')
    (hR'τ : IsRealCayley R') (hnorm : ‖R' - Q R‖ < 2 / 3) (he' : e' R' = e' (Q R)) :
    ∃ R₁ : D, IsQuasiCayley R₁ ∧ IsRealCayley R₁ ∧ Q R₁ = R' ∧ e R₁ = e R := by
  have hRu := hR.isQuasiUnitary
  have hs : IsQuasiCayley (Q R) := hR.map Q
  have hsτ : IsRealCayley (Q R) := isRealCayley_map hRτ Q hQ
  obtain ⟨k₀, hk₀, hQk₀, hek₀⟩ := H (stepLog (Q R) R') isSelfAdjoint_stepLog
    (map_stepLog_eq_zero e' hs.isQuasiUnitary hR'.isQuasiUnitary hnorm he')
  have hτk := realConj_stepLog hs hsτ hR' hR'τ hnorm
  -- the `τ`-symmetrized lift
  obtain ⟨k₁, hk₁_def⟩ : ∃ k₁ : D, k₁ = (2⁻¹ : ℂ) • (k₀ + qconjFun (star R) (realConj k₀)) :=
    ⟨_, rfl⟩
  have h2 : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  have hk₁ : IsSelfAdjoint k₁ := by
    rw [isSelfAdjoint_iff, hk₁_def, star_smul, star_add, star_qconjFun, ← realConj_star,
      hk₀.star_eq]
    congr 1
  have hQk₁ : Q k₁ = stepLog (Q R) R' := by
    rw [hk₁_def, map_smul, map_add, map_qconjFun, map_star, hQ k₀, hQk₀, hτk,
      hs.isQuasiUnitary.qconjFun_star_qconjFun, ← two_smul ℂ (stepLog (Q R) R'),
      inv_smul_smul₀ two_ne_zero]
  have hek₁ : e k₁ = 0 := by
    rw [hk₁_def, map_smul, map_add, map_qconjFun, he k₀, hek₀, realConj_zero, qconjFun_zero,
      add_zero, smul_zero]
  have hτk₁ : realConj k₁ = qconjFun R k₁ := by
    rw [hk₁_def, realConj_smul, h2, realConj_add, realConj_qconjFun, hRτ.realConj_star,
      realConj_realConj, qconjFun_smul, qconjFun_add, hRu.qconjFun_qconjFun_star, add_comm]
  -- the plain symmetrization keeps the `τ`-property
  have hkh := isSelfAdjoint_symLog (R := R) hk₁
  have hτkh : realConj (symLog R k₁) = qconjFun R (symLog R k₁) := by
    rw [symLog, realConj_smul, h2, realConj_sub, realConj_qconjFun, realConj_grading, hτk₁,
      map_qconjFun, hR.grading_eq, hRτ.realConj_star, qconjFun_smul, qconjFun_sub]
  obtain ⟨hR₁, hQR₁, heR₁⟩ := isQuasiCayley_lift_spec Q e hR hR' hnorm hk₁ hQk₁ hek₁
  refine ⟨_, hR₁, ?_, hQR₁, heR₁⟩
  -- `τ(ê) = (1 + R) ê⋆ (1 + R)⋆`
  have hτeh : realConj (cfcₙ expFun (symLog R k₁)) =
      qconjFun R (star (cfcₙ expFun (symLog R k₁))) := by
    have hkhn := hkh.isStarNormal
    rw [realConj_cfcₙ expFun _ continuous_expFun.continuousOn expFun_zero hkhn]
    have hc : cfcₙ (fun z => star (expFun (star z))) (realConj (symLog R k₁)) =
        cfcₙ (fun z => expFun (-z)) (realConj (symLog R k₁)) := by
      have hτsa : IsSelfAdjoint (realConj (symLog R k₁)) := by
        rw [isSelfAdjoint_iff, ← realConj_star, hkh.star_eq]
      refine cfcₙ_congr fun z hz => ?_
      obtain ⟨t, rfl⟩ := hτsa.exists_ofReal_of_mem_quasispectrum hz
      rw [Complex.star_def, Complex.conj_ofReal]
      exact star_expFun_ofReal t
    have hτsa : IsSelfAdjoint (realConj (symLog R k₁)) := by
      rw [isSelfAdjoint_iff, ← realConj_star, hkh.star_eq]
    rw [hc, cfcₙ_comp_neg expFun _ continuous_expFun.continuousOn expFun_zero
      hτsa.isStarNormal, hτkh, cfcₙ_expFun_neg_qconjFun hRu hkh]
  change realConj (stepLift R (symLog R k₁)) = star (stepLift R (symLog R k₁))
  rw [stepLift, realConj_add, realConj_add, realConj_mul, hRτ, hτeh, symm_step_aux hRu,
    star_add, star_add, star_mul]
  abel

end Step

/-! ### Real path lifting -/

section PathLifting

universe u

variable {D D' : Type u} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]
  [NonUnitalCStarAlgebra D'] [Grading D'] [RealStructure D']

/-- Vault `spectral_homomorphism_path_lifting` (Real version): a path `(ψ_s)` of Real
homomorphisms `𝒮 → D'` lifts along a Real surjection `Q : D → D'` to a path of Real
homomorphisms starting at a given Real lift `φ` of `ψ_0`. -/
theorem exists_lift_path_realHom (Q : D →⋆ᵍ D') (hQr : Q.IsReal) (hQ : Function.Surjective Q)
    (ψ : unitInterval → 𝒮 →⋆ᵍ D') (hψ : ∀ f, Continuous fun s => ψ s f)
    (hψr : ∀ s, (ψ s).IsReal) (φ : 𝒮 →⋆ᵍ D) (hφr : φ.IsReal) (h0 : Q.comp φ = ψ 0) :
    ∃ Φ : unitInterval → 𝒮 →⋆ᵍ D, (∀ f, Continuous fun s => Φ s f) ∧ Φ 0 = φ ∧
      (∀ s, Q.comp (Φ s) = ψ s) ∧ ∀ s, (Φ s).IsReal := by
  obtain ⟨R, hR, hRτ, hQR, hR0⟩ := exists_quasiCayley_path_lift Q ψ hψ φ h0 IsRealCayley
    IsRealCayley (isRealCayley_apply_cayley hφr) (fun s => isRealCayley_apply_cayley (hψr s))
    fun R hR hpR R' hR' hpR' hnorm he => by
      obtain ⟨R₁, hR₁, hR₁τ, hQR₁, heR₁⟩ := exists_isRealCayley_lift (IntervalAlgebra.map Q)
        (fun f => ContinuousMap.ext fun t => hQr (f t)) (ev 0) (fun _ => rfl) (ev 0)
        (fun k hk hk0 => exists_selfAdjoint_path_lift Q hQ k hk hk0) hR
        (ContinuousMap.ext fun t => hpR t) hR' (ContinuousMap.ext fun t => hpR' t) hnorm he
      exact ⟨R₁, hR₁, fun t => congrArg (fun F : C(unitInterval, D) => F t) hR₁τ, hQR₁, heR₁⟩
  obtain ⟨hc, h0', hQ'⟩ := homOfQuasiCayley_path_spec Q ψ φ R hR hQR hR0
  exact ⟨fun s => homOfQuasiCayley (R s) (hR s), hc, h0', hQ',
    fun s => isReal_homOfQuasiCayley (hR s) (hRτ s)⟩

end PathLifting

end IndexTheory.Real
