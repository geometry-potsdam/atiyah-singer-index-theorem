/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.AsymptoticAlgebra
public import IndexTheory.Real.EssentialEmbedding
public import IndexTheory.KTheory.CayleyClass
public import IndexTheory.Real.FunctionAlgebras

@[expose] public section

/-!
# Real Cayley lifts and Real Cayley classes

Vault: `statements/cayley_lift_theorem.md`, `definitions/cayley_class.md`,
`statements/cayley_symmetrization.md` (Real versions).

* `realConj_cfcₙ_real`: `τ(f(a)) = f(τ a)` for real-valued `f` and self-adjoint `a`.
* `exists_isRealCayley_mk_eq`: a quasi-Cayley element `w ∈ 𝔄 D` with `τ(w) = w⋆` lifts to a
  quasi-Cayley `r ∈ C_b(T, D)` with `τ(r) = r⋆`. As in the plain proof, a lift is symmetrized
  (here over `ε` and `τ`), shifted in time and normalized; the normalization is the plain
  `normalize_spec`, applied once with `σ = ε` and once with `σ = τ`.
* Real lifts of Real homomorphisms `𝒮 → 𝔄 D` (`exists_isRealLift`).
-/

open scoped BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj Filter Topology

/-! ### The real functional calculus and `τ` -/

section RealCfc

variable {E : Type*} [NonUnitalCStarAlgebra E] [Grading E] [RealStructure E]

/-- `τ(f(a)) = f(τ a)` for a continuous real-valued `f` with `f 0 = 0` and self-adjoint `a`. -/
lemma realConj_cfcₙ_real (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) {a : E}
    (ha : IsSelfAdjoint a) : realConj (cfcₙ f a) = cfcₙ f (realConj a) := by
  have hτa : IsSelfAdjoint (realConj a) := by
    rw [IsSelfAdjoint, ← realConj_star, ha.star_eq]
  rw [cfcₙ_real_eq_complex f ha, cfcₙ_real_eq_complex f hτa,
    realConj_cfcₙ _ a (by fun_prop) (by simp [hf0]) ha.isStarNormal]
  congr 1
  funext z
  simp [Complex.conj_ofReal]

end RealCfc

/-! ### Real lifts -/

section Lifts

variable {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]

/-- A Real quasi-Cayley element of `𝔄 D` has a Real quasi-Cayley lift in `C_b(T, D)` (vault
`cayley_lift_theorem`, item 1, Real version). -/
theorem exists_isRealCayley_mk_eq {w : 𝔄 D} (hw : IsQuasiCayley w) (hwτ : IsRealCayley w) :
    ∃ r : Ray →ᵇ D, IsQuasiCayley r ∧ IsRealCayley r ∧ AsymptoticAlgebra.mk D r = w := by
  obtain ⟨y₀, hy₀⟩ := AsymptoticAlgebra.mk_surjective (D := D) w
  have hτ : ∀ x : Ray →ᵇ D, realConj (grading x) = grading (realConj x) := realConj_grading
  -- symmetrize over `ε` and `τ`
  obtain ⟨y₁, hy₁_def⟩ : ∃ y₁ : Ray →ᵇ D, y₁ = (1 / 4 : ℂ) • (y₀ + star (grading y₀) +
      star (realConj y₀) + grading (realConj y₀)) := ⟨_, rfl⟩
  have hh : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by
    rw [map_div₀, map_one, map_ofNat]
  have hy₁g : grading y₁ = star y₁ := by
    rw [hy₁_def, map_smul, map_add, map_add, map_add, map_star, map_star, Grading.grading_grading,
      Grading.grading_grading, star_smul, star_add, star_add, star_add, star_star, star_star,
      ← map_star grading (realConj y₀), Complex.star_def, hh]
    congr 1; abel
  have hy₁τ : realConj y₁ = star y₁ := by
    rw [hy₁_def, realConj_smul, realConj_add, realConj_add, realConj_add, realConj_star,
      realConj_star, hτ, hτ, realConj_realConj, star_smul, star_add, star_add, star_add,
      star_star, ← map_star grading (realConj y₀), star_star, Complex.star_def, hh]
    congr 1
    rw [← realConj_star]
    abel
  have hgw : grading w = star w := hw.grading_eq
  have hy₁w : AsymptoticAlgebra.mk D y₁ = w := by
    have e1 : AsymptoticAlgebra.mk D (star (grading y₀)) = w := by
      rw [map_star, (AsymptoticAlgebra.mk D).map_grading, hy₀, hgw, star_star]
    have e2 : AsymptoticAlgebra.mk D (star (realConj y₀)) = w := by
      rw [map_star, ← realConj_asymptoticMk, hy₀, hwτ, star_star]
    have e3 : AsymptoticAlgebra.mk D (grading (realConj y₀)) = w := by
      rw [(AsymptoticAlgebra.mk D).map_grading, ← realConj_asymptoticMk, hy₀, hwτ, map_star, hgw,
        star_star]
    rw [hy₁_def, map_smul, map_add, map_add, map_add, hy₀, e1, e2, e3,
      show w + w + w + w = (4 : ℂ) • w by rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]; module,
      smul_smul]
    norm_num
  -- the unitarity defect tends to zero; shift
  have hp₁ : AsymptoticAlgebra.mk D (star y₁ * y₁ + y₁ + star y₁) = 0 := by
    rw [map_add, map_add, map_mul, map_star, hy₁w]; exact hw.star_mul
  have hev : ∀ᶠ t in atTop, ‖(star y₁ * y₁ + y₁ + star y₁) t‖ ≤ 1 / 2 :=
    (AsymptoticAlgebra.mk_eq_zero_iff.1 hp₁).eventually (eventually_le_nhds (by norm_num))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hev
  obtain ⟨y, hy_def⟩ : ∃ y : Ray →ᵇ D, y = y₁.compContinuous (rayMax t₀) := ⟨_, rfl⟩
  have hy_apply : ∀ t, y t = y₁ (max t t₀) := fun t => by rw [hy_def]; rfl
  have hyg : grading y = star y := by
    ext t
    change grading (y t) = star (y t)
    rw [hy_apply]
    exact DFunLike.congr_fun hy₁g (max t t₀)
  have hyτ : realConj y = star y := by
    ext t
    change realConj (y t) = star (y t)
    rw [hy_apply]
    exact DFunLike.congr_fun hy₁τ (max t t₀)
  have hyw : AsymptoticAlgebra.mk D y = w := by
    rw [← hy₁w, AsymptoticAlgebra.mk_eq_mk_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hy_apply, max_eq_left ht, sub_self, norm_zero]
  have hpn : ‖star y * y + y + star y‖ ≤ 1 / 2 := by
    refine (BoundedContinuousFunction.norm_le (by norm_num)).2 fun t => ?_
    change ‖star (y t) * y t + y t + star (y t)‖ ≤ 1 / 2
    rw [hy_apply]
    exact ht₀ (max t t₀) (le_max_right _ _)
  have hpw : AsymptoticAlgebra.mk D (star y * y + y + star y) = 0 := by
    rw [map_add, map_add, map_mul, map_star, hyw]; exact hw.star_mul
  have hpsa : IsSelfAdjoint (star y * y + y + star y) := by
    rw [IsSelfAdjoint, star_add, star_add, star_mul, star_star]; abel
  -- normalize, with `σ = ε` and `σ = τ`
  obtain ⟨hcu, hcg⟩ := normalize_spec grading (map_add grading) (map_mul grading)
    (map_zero grading) (map_star grading) hyg
    ((grading : (Ray →ᵇ D) →⋆ₙₐ[ℂ] (Ray →ᵇ D)).map_cfcₙ invSqrtFun _ (hφ := continuous_grading)
      (hφa := hpsa.map (grading : (Ray →ᵇ D) →⋆ₙₐ[ℂ] (Ray →ᵇ D)))) hpn
  obtain ⟨-, hcτ⟩ := normalize_spec realConj realConj_add realConj_mul realConj_zero realConj_star
    hyτ (realConj_cfcₙ_real invSqrtFun continuous_invSqrtFun invSqrtFun_zero hpsa) hpn
  refine ⟨_, ⟨hcu.star_mul, hcu.mul_star, hcg⟩, hcτ, ?_⟩
  have hk : AsymptoticAlgebra.mk D (cfcₙ invSqrtFun (star y * y + y + star y)) = 0 := by
    have h := (AsymptoticAlgebra.mk D).toNonUnitalStarAlgHom.map_cfcₙ invSqrtFun
      (star y * y + y + star y) (hφ := (AsymptoticAlgebra.mk D).continuous)
      (hφa := hpsa.map (AsymptoticAlgebra.mk D).toNonUnitalStarAlgHom)
    refine h.trans ?_
    change cfcₙ invSqrtFun (AsymptoticAlgebra.mk D (star y * y + y + star y)) = 0
    rw [hpw]
    exact cfcₙ_apply_zero
  rw [map_add, map_add, map_mul, hk, mul_zero, add_zero, add_zero, hyw]

/-- A Real graded ⋆-homomorphism `𝒮 → 𝔄 D` has a Real lift (vault `cayley_lift_theorem`, item 1,
Real version). -/
theorem exists_isRealLift {χ : 𝒮 →⋆ᵍ 𝔄 D} (hχ : χ.IsReal) :
    ∃ χt : 𝒮 →⋆ᵍ (Ray →ᵇ D), IsLift χt χ ∧ χt.IsReal := by
  have hw : IsQuasiCayley (χ cayley) := isQuasiCayley_cayley.map χ
  obtain ⟨r, hr, hrτ, hrw⟩ := exists_isRealCayley_mk_eq hw (isRealCayley_apply_cayley hχ)
  refine ⟨homOfQuasiCayley r hr, ?_, isReal_homOfQuasiCayley hr hrτ⟩
  change (AsymptoticAlgebra.mk D).comp (homOfQuasiCayley r hr) = χ
  rw [comp_homOfQuasiCayley, homOfQuasiCayley_congr hrw (hr.map _) hw]
  exact homOfQuasiCayley_map_cayley χ

end Lifts

/-! ### Real homotopies of lifts -/

section Homotopy

variable {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]

/-- Real version of `IsLift.eventually_homotopic`: two Real lifts of `χ` are, for all large `t`,
joined by a homotopy of Real homomorphisms `𝒮 → D`. -/
theorem _root_.IndexTheory.KTheory.IsLift.eventually_realHomotopic {χ : 𝒮 →⋆ᵍ 𝔄 D}
    {χt χt' : 𝒮 →⋆ᵍ (Ray →ᵇ D)}
    (h : IsLift χt χ) (h' : IsLift χt' χ) (hr : χt.IsReal) (hr' : χt'.IsReal) :
    ∀ᶠ t in atTop, ∃ η : unitInterval → 𝒮 →⋆ᵍ D, (∀ f, Continuous fun r => η r f) ∧
      (∀ r, (η r).IsReal) ∧
      η 0 = (BoundedPath.eval t).comp χt ∧ η 1 = (BoundedPath.eval t).comp χt' := by
  have hmk : AsymptoticAlgebra.mk D (χt cayley) = AsymptoticAlgebra.mk D (χt' cayley) :=
    (DFunLike.congr_fun h cayley).trans (DFunLike.congr_fun h' cayley).symm
  have hev := (AsymptoticAlgebra.mk_eq_mk_iff.1 hmk).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 2 / 3 by norm_num))
  filter_upwards [hev] with t ht
  have hreal : ∀ ψ : 𝒮 →⋆ᵍ (Ray →ᵇ D), ψ.IsReal →
      IsRealCayley (((BoundedPath.eval t).comp ψ) cayley) := fun ψ hψ =>
    isRealCayley_apply_cayley ((isReal_boundedPathEval t).comp hψ)
  have ha : IsQuasiCayley (((BoundedPath.eval t).comp χt) cayley) := isQuasiCayley_cayley.map _
  have hb : IsQuasiCayley (((BoundedPath.eval t).comp χt') cayley) := isQuasiCayley_cayley.map _
  have haτ := hreal χt hr
  have hbτ := hreal χt' hr'
  obtain ⟨a, ha_def⟩ : ∃ a : D, a = ((BoundedPath.eval t).comp χt) cayley := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : D, b = ((BoundedPath.eval t).comp χt') cayley := ⟨_, rfl⟩
  rw [← ha_def] at ha haτ
  rw [← hb_def] at hb hbτ
  have hab : ‖b - a‖ < 2 / 3 := by rw [norm_sub_rev, ha_def, hb_def]; exact ht
  have hR : IsQuasiCayley (ContinuousMap.const unitInterval a) :=
    isQuasiCayley_path fun _ => ha
  have hRτ : IsRealCayley (ContinuousMap.const unitInterval a) :=
    ContinuousMap.ext fun _ => congrArg (fun x : D => x) haτ
  obtain ⟨R₁, hR₁, hR₁τ, hR₁1, hR₁0⟩ := exists_isRealCayley_lift
    (ev 1 : C(unitInterval, D) →⋆ᵍ D) (isReal_ev 1) (ev 0 : C(unitInterval, D) →⋆ᵍ D)
    (isReal_ev 0) (0 : D →⋆ᵍ D)
    (fun k hk _ => ⟨⟨fun s => ((s : ℝ) : ℂ) • k, by fun_prop⟩,
      ContinuousMap.ext fun s => by
        change star (((s : ℝ) : ℂ) • k) = ((s : ℝ) : ℂ) • k
        rw [star_smul, hk.star_eq, Complex.star_def, Complex.conj_ofReal],
      by change (((1 : unitInterval) : ℝ) : ℂ) • k = k; simp,
      by change (((0 : unitInterval) : ℝ) : ℂ) • k = 0; simp⟩)
    hR hRτ hb hbτ hab rfl
  refine ⟨fun s => (ev s).comp (homOfQuasiCayley R₁ hR₁),
    fun f => (homOfQuasiCayley R₁ hR₁ f).continuous,
    fun s => (isReal_ev s).comp (isReal_homOfQuasiCayley hR₁ hR₁τ), ?_, ?_⟩
  · change (ev 0).comp (homOfQuasiCayley R₁ hR₁) = _
    rw [comp_homOfQuasiCayley, homOfQuasiCayley_congr (hR₁0.trans ha_def) (hR₁.map _)
      (isQuasiCayley_cayley.map _)]
    exact homOfQuasiCayley_map_cayley _
  · change (ev 1).comp (homOfQuasiCayley R₁ hR₁) = _
    rw [comp_homOfQuasiCayley, homOfQuasiCayley_congr (hR₁1.trans hb_def) (hR₁.map _)
      (isQuasiCayley_cayley.map _)]
    exact homOfQuasiCayley_map_cayley _

end Homotopy


/-! ### The compact-parameter map -/

section Nu

variable {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]

/-- The compact-parameter map `ν : C([0,1], 𝔄 D) → 𝔄 C([0,1], D)` is Real: both sides of
`ν(τ x) = τ ν(x)` are continuous and conjugate-linear in `x`, and they agree on the spanning
elements `g · [R]` (`nu_smul_const`). -/
theorem isReal_nu : (nu D).IsReal := fun x => by
  refine closure_minimal (t := {y | nu D (realConj y) = realConj (nu D y)}) (fun y hy => ?_)
    (isClosed_eq ((nu D).continuous.comp continuous_realConj)
      (continuous_realConj.comp (nu D).continuous)) (dense_span_smul_const (D := D) x)
  refine Submodule.span_induction (p := fun y _ => nu D (realConj y) = realConj (nu D y))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨g, R⟩, rfl⟩
    have h1 : realConj (g • ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D R)) =
        (⟨fun s => (starRingEnd ℂ) (g s), by fun_prop⟩ : C(unitInterval, ℂ)) •
          ContinuousMap.const unitInterval (AsymptoticAlgebra.mk D (realConj R)) :=
      ContinuousMap.ext fun s => realConj_smul (g s) _
    rw [h1, nu_smul_const, nu_smul_const, realConj_asymptoticMk]
    congr 1
    ext t s
    exact (realConj_smul (g s) (R t)).symm
  · rw [realConj_zero, map_zero, realConj_zero]
  · intro a b _ _ ha hb
    rw [realConj_add, map_add, map_add, realConj_add, ha, hb]
  · intro c a _ ha
    rw [realConj_smul, map_smul, map_smul, realConj_smul, ha]

/-- Real version of `exists_assemble`: a path of Real homomorphisms `C → 𝔄 D` assembles to a
Real homomorphism `C → 𝔄 C([0,1], D)`. -/
theorem exists_assemble_real {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] [RealStructure C]
    (χ : unitInterval → C →⋆ᵍ 𝔄 D) (hχ : ∀ c, Continuous fun s => χ s c)
    (hr : ∀ s, (χ s).IsReal) :
    ∃ χ' : C →⋆ᵍ 𝔄 C(unitInterval, D), χ'.IsReal ∧
      ∀ s, (AsymptoticAlgebra.map (ev s)).comp χ' = χ s := by
  let ψ : C →⋆ᵍ C(unitInterval, 𝔄 D) :=
    { toFun := fun c => ⟨fun s => χ s c, hχ c⟩
      map_smul' := fun a c => by ext s; exact map_smul (χ s) a c
      map_zero' := by ext s; exact map_zero (χ s)
      map_add' := fun c c' => by ext s; exact map_add (χ s) c c'
      map_mul' := fun c c' => by ext s; exact map_mul (χ s) c c'
      map_star' := fun c => by ext s; exact map_star (χ s) c
      map_grading' := fun c => by ext s; exact (χ s).map_grading c }
  have hψ : ψ.IsReal := fun c => ContinuousMap.ext fun s => hr s c
  refine ⟨(nu D).comp ψ, isReal_nu.comp hψ, fun s => GradedHom.ext fun c => ?_⟩
  exact DFunLike.congr_fun (map_ev_comp_nu s) (ψ c)

end Nu

/-! ### Real Cayley classes -/

section CayleyClass

universe u

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]

/-- The Real cycle `(F, ev_t ∘ χ̃)` of a Real lift. -/
def rliftCycle (F : RGHilb B) {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))} (hχt : χt.IsReal) (t : Ray) :
    RCycle B :=
  ⟨F, (BoundedPath.eval t).comp χt, (isReal_boundedPathEval t).comp hχt⟩

@[simp] lemma toCycle_rliftCycle (F : RGHilb B) {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))}
    (hχt : χt.IsReal) (t : Ray) : (rliftCycle F hχt t).toCycle = liftCycle F.toGHilb χt t :=
  rfl

theorem rliftCycle_equiv_time (F : RGHilb B) {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))}
    (hχt : χt.IsReal) (t t' : Ray) :
    RCycle.Equiv (rliftCycle F hχt t) (rliftCycle F hχt t') :=
  RCycle.Equiv.of_homFamily (H := F)
    ⟨fun s => (BoundedPath.eval (raySegment t t' s)).comp χt, fun f =>
      continuous_subtype_val.comp ((χt f).continuous.comp (continuous_raySegment t t'))⟩
    (fun s => (isReal_boundedPathEval _).comp hχt)
    (by change (BoundedPath.eval (raySegment t t' 0)).comp χt = _; rw [raySegment_zero])
    (by change (BoundedPath.eval (raySegment t t' 1)).comp χt = _; rw [raySegment_one]) _ _

theorem rliftCycle_equiv (F : RGHilb B) {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](F)}
    {χt χt' : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))} (h : IsLift χt χ) (h' : IsLift χt' χ)
    (hr : χt.IsReal) (hr' : χt'.IsReal) (t t' : Ray) :
    RCycle.Equiv (rliftCycle F hr t) (rliftCycle F hr' t') := by
  obtain ⟨T, η, hη, hηr, hη0, hη1⟩ := (h.eventually_realHomotopic h' hr hr').exists
  have key : RCycle.Equiv (rliftCycle F hr T) (rliftCycle F hr' T) :=
    RCycle.Equiv.of_homFamily (H := F) ⟨η, fun f => continuous_subtype_val.comp (hη f)⟩ hηr
      hη0 hη1 _ _
  exact ((rliftCycle_equiv_time F hr t T).trans key).trans (rliftCycle_equiv_time F hr' T t')

/-- The **Real Cayley class** `[F, χ]_𝔄 ∈ KR(B)` of a Real `χ : 𝒮 → 𝔄 𝒦_B(F)`. -/
def rcayleyClass (F : RGHilb B) {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](F)} (hχ : χ.IsReal) : KR B :=
  KR.mk (rliftCycle F (exists_isRealLift hχ).choose_spec.2 ⟨1, Set.mem_Ici.2 le_rfl⟩)

/-- The Real Cayley class is computed by any Real lift at any time. -/
theorem rcayleyClass_eq (F : RGHilb B) {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](F)} (hχ : χ.IsReal)
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))} (h : IsLift χt χ) (hr : χt.IsReal) (t : Ray) :
    rcayleyClass F hχ = KR.mk (rliftCycle F hr t) :=
  KR.mk_eq_mk.2 (rliftCycle_equiv F (exists_isRealLift hχ).choose_spec.1 h _ hr _ t)

/-- `KR → K` sends Real Cayley classes to Cayley classes. -/
theorem forget_rcayleyClass (F : RGHilb B) {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](F)} (hχ : χ.IsReal) :
    KR.forget (rcayleyClass F hχ) = cayleyClass F.toGHilb χ :=
  (cayleyClass_eq (exists_isRealLift hχ).choose_spec.1 _).symm

theorem rcayleyClass_ofHomFamily (F : RGHilb B) (χ : Ray → 𝒮 →⋆ᵍ 𝒦[B](F))
    (hχ : ∀ f, Continuous fun t => χ t f) (hr : ∀ t, (χ t).IsReal) (t : Ray) :
    rcayleyClass F (isReal_asymptoticOfHomFamily hχ hr) = KR.mk ⟨F, χ t, hr t⟩ :=
  rcayleyClass_eq F _ (isLift_ofHomFamily χ hχ) (isReal_boundedPathOfHomFamily hχ hr) t

theorem rcayleyClass_const (G : RGHilb B) {φ : 𝒮 →⋆ᵍ 𝒦[B](G)} (hφ : φ.IsReal) :
    rcayleyClass G (isReal_asymptoticConst.comp hφ) = KR.mk ⟨G, φ, hφ⟩ :=
  rcayleyClass_ofHomFamily G (fun _ => φ) (fun _ => continuous_const) (fun _ => hφ)
    ⟨1, Set.mem_Ici.2 le_rfl⟩

theorem rcayleyClass_zero (G : RGHilb B) :
    rcayleyClass G (χ := 0) (fun _ => realConj_zero.symm) = 0 := by
  have h : IsLift (0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](G))) 0 :=
    GradedHom.ext fun _ => map_zero (AsymptoticAlgebra.mk 𝒦[B](G))
  exact (rcayleyClass_eq G _ h (fun _ => realConj_zero.symm) ⟨1, Set.mem_Ici.2 le_rfl⟩).trans
    (KR.mk_eq_mk.2 (RCycle.Equiv.zeroOn_zero G))

/-- Invariance of the Real Cayley class under Real even isometries of the carrier. -/
theorem rcayleyClass_embCompacts {G G' : RGHilb B} {j : EvenIsometry B G G'} (hj : j.IsReal)
    {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)} (hχ : χ.IsReal) :
    rcayleyClass G' ((isReal_asymptoticMap (isReal_embCompacts hj)).comp hχ) =
      rcayleyClass G hχ := by
  obtain ⟨χt, hχt, hr⟩ := exists_isRealLift hχ
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  rw [rcayleyClass_eq G' _ (hχt.map j.embCompacts)
    ((isReal_boundedPathMap (isReal_embCompacts hj)).comp hr) t, rcayleyClass_eq G hχ hχt hr t]
  exact KR.mk_eq_mk.2 (RCycle.EssEmb.equiv (r := rliftCycle G hr t) ⟨j, hj, fun _ => rfl⟩
    (RCycle.EssEmb.refl _))

/-- Homotopy invariance of the Real Cayley class, for a path of Real homomorphisms. -/
theorem rcayleyClass_eq_of_homotopy (G : RGHilb B) (χ : unitInterval → 𝒮 →⋆ᵍ 𝔄 𝒦[B](G))
    (hχ : ∀ f, Continuous fun s => χ s f) (hr : ∀ s, (χ s).IsReal) :
    rcayleyClass G (hr 0) = rcayleyClass G (hr 1) := by
  obtain ⟨χ', hχ'r, hχ'⟩ := exists_assemble_real χ hχ hr
  obtain ⟨Θ, hΘ, hΘr⟩ := exists_isRealLift hχ'r
  have hs : ∀ s, IsLift ((BoundedPath.map (ev s)).comp Θ) (χ s) := fun s =>
    hχ' s ▸ hΘ.map (ev s)
  have hsr : ∀ s, ((BoundedPath.map (ev s)).comp Θ).IsReal := fun s =>
    (isReal_boundedPathMap (isReal_ev s)).comp hΘr
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  rw [rcayleyClass_eq G (hr 0) (hs 0) (hsr 0) t, rcayleyClass_eq G (hr 1) (hs 1) (hsr 1) t]
  exact KR.mk_eq_mk.2 (RCycle.Equiv.of_homFamily (H := G)
    ⟨fun s => (BoundedPath.eval t).comp ((BoundedPath.map (ev s)).comp Θ), fun f =>
      continuous_subtype_val.comp (Θ f t).continuous⟩
    (fun s => (isReal_boundedPathEval t).comp (hsr s)) rfl rfl _ _)

/-- Additivity of the Real Cayley class. -/
theorem rcayleyClass_add {G G' : RGHilb B} {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)} {χ' : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G')}
    {σ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G.sum G')} (hχ : χ.IsReal) (hχ' : χ'.IsReal) (hσ : σ.IsReal)
    (h : ∀ f, σ f = AsymptoticAlgebra.map (EvenIsometry.inl B G G').embCompacts (χ f) +
      AsymptoticAlgebra.map (EvenIsometry.inr B G G').embCompacts (χ' f)) :
    rcayleyClass (G.sum G') hσ = rcayleyClass G hχ + rcayleyClass G' hχ' := by
  obtain ⟨χt, hχt, hr⟩ := exists_isRealLift hχ
  obtain ⟨χt', hχt', hr'⟩ := exists_isRealLift hχ'
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  have hc : ∀ f, Continuous fun s : Ray =>
      ((BoundedPath.eval s).comp χt).directSum ((BoundedPath.eval s).comp χt') f := fun f => by
    simp only [directSum_eq_add]
    exact ((EvenIsometry.inl B G G').embCompacts.continuous.comp (χt f).continuous).add
      ((EvenIsometry.inr B G G').embCompacts.continuous.comp (χt' f).continuous)
  have hstr : ∀ s : Ray, (((BoundedPath.eval s).comp χt).directSum
      ((BoundedPath.eval s).comp χt')).IsReal := fun s =>
    isReal_directSum ((isReal_boundedPathEval s).comp hr) ((isReal_boundedPathEval s).comp hr')
  have hσl : IsLift (BoundedPath.ofHomFamily (fun s : Ray =>
      ((BoundedPath.eval s).comp χt).directSum ((BoundedPath.eval s).comp χt')) hc) σ :=
    GradedHom.ext fun f => by
      have e1 : AsymptoticAlgebra.map (EvenIsometry.inl B G G').embCompacts (χ f) =
          AsymptoticAlgebra.mk _ (BoundedPath.map (EvenIsometry.inl B G G').embCompacts (χt f)) :=
        (congrArg _ (DFunLike.congr_fun hχt f).symm).trans (AsymptoticAlgebra.map_mk _ _)
      have e2 : AsymptoticAlgebra.map (EvenIsometry.inr B G G').embCompacts (χ' f) =
          AsymptoticAlgebra.mk _ (BoundedPath.map (EvenIsometry.inr B G G').embCompacts (χt' f)) :=
        (congrArg _ (DFunLike.congr_fun hχt' f).symm).trans (AsymptoticAlgebra.map_mk _ _)
      have e3 : BoundedPath.ofHomFamily (fun s : Ray =>
          ((BoundedPath.eval s).comp χt).directSum ((BoundedPath.eval s).comp χt')) hc f =
          BoundedPath.map (EvenIsometry.inl B G G').embCompacts (χt f) +
            BoundedPath.map (EvenIsometry.inr B G G').embCompacts (χt' f) :=
        BoundedContinuousFunction.ext fun s => directSum_eq_add _ _ f
      refine (congrArg (AsymptoticAlgebra.mk 𝒦[B](G.sum G')) e3).trans ?_
      refine (map_add (AsymptoticAlgebra.mk 𝒦[B](G.sum G')) _ _).trans ?_
      refine (congrArg₂ (· + ·) e1.symm e2.symm).trans (h f).symm
  rw [rcayleyClass_eq (G.sum G') hσ hσl (isReal_boundedPathOfHomFamily hc hstr) t,
    rcayleyClass_eq G hχ hχt hr t, rcayleyClass_eq G' hχ' hχt' hr' t, KR.mk_add_mk]
  rfl

end CayleyClass

end IndexTheory.Real
