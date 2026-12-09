/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.EssentialEmbedding
public import IndexTheory.Real.QuasiCayley
public import IndexTheory.Real.Contractible
public import IndexTheory.KTheory.KernelLifting

@[expose] public section

/-!
# Half-exactness of `KR`

Vault: `statements/half_exactness_of_spectral_k_theory.md`,
`proofs/half_exactness_of_spectral_k_theory_proof.md` (Real version).

The plain proof (`KTheory/KernelLifting.lean`) lifts the chain of moves from `π_* x` to `0`
one move at a time. Its witnesses are all Real for Real data:

* the isometry `j ⊗ 1` of a Real `j` (`isReal_tensor`), hence pushforwards of Real essential
  embeddings (`RCycle.EssEmb.pushforward`);
* the coordinatewise map `Ĥ_A → Ĥ_B` of a Real `π`, hence `π_*(Ĥ_A, 0) ≅ (Ĥ_B, 0)` is Real;
* the coordinates of `C(I, Ĥ_B)`, and the evaluations `𝒦_{B[0,1]}(C(I, H)) → 𝒦_B(H)`;
* the standard path of a Real concordance (Real Kasparov stabilization of its Real support);
* the lift of a path of Real homomorphisms (`exists_lift_path_realHom`);
* the ideal module `N_π(E)` over `ker π`.

The glue (the induction over moves) is replayed for Real cycles.
-/

open scoped RightActions CStarAlgebra unitInterval

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj InteriorTensor

universe u

/-! ### `j ⊗ 1` -/

section Tensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {E₀ E F : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul Aᵐᵒᵖ E₀] [CStarModule Aᵐᵒᵖ E₀]
  [CompleteSpace E₀] [GradedHilbertModule A E₀] [RealHilbertModule A E₀]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F] [RealHilbertModule B F]

/-- `j ⊗ 1` is Real for Real `j`. -/
lemma isReal_tensor (ι : A →⋆ᵍ 𝓛[B](F)) [ι.IsRealHom] {j : EvenIsometry A E₀ E}
    (hj : j.IsReal) : (EvenIsometry.tensor ι j).IsReal :=
  InteriorTensor.realOp_comm_of_tmul ι (EvenIsometry.tensor ι j).toLinearMap
    (EvenIsometry.tensor ι j).continuous fun x y => by
      change EvenIsometry.tensor ι j _ = realOp (A := B) (EvenIsometry.tensor ι j _)
      rw [EvenIsometry.tensor_tmul, EvenIsometry.tensor_tmul, hj, realOp_tmul]

end Tensor

variable {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B]

/-- If `r ≼ z` (Real) then `ψ_* r ≼ ψ_* z` (Real), by `j ⊗ 1`. -/
lemma RCycle.EssEmb.pushforward (ψ : A →⋆ᵍ B) [ψ.IsRealHom] {r z : RCycle A}
    (h : r.EssEmb z) : (r.pushforward ψ).EssEmb (z.pushforward ψ) := by
  obtain ⟨j, hjr, hj⟩ := h
  exact ⟨_, isReal_tensor _ hjr, Cycle.eq_embCompacts_tensor (r := r.toCycle) (z := z.toCycle) ψ hj⟩

/-! ### The standard module -/

/-- The bundled Real standard module. -/
abbrev RGHilb.standard (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] [RealStructure A] : RGHilb A :=
  RGHilb.of (StandardModule A)

lemma isReal_standardModuleMap {π : A →⋆ᵍ B} (hπ : π.IsReal) (u : StandardModule A) :
    StandardModule.map π (realOp (A := A) u) = realOp (A := B) (StandardModule.map π u) := by
  induction u using HilbertCompletion.induction_on with
  | hP =>
    exact isClosed_eq ((StandardModule.map π).continuous.comp continuous_realOp)
      (continuous_realOp.comp (StandardModule.map π).continuous)
  | h x =>
    rw [realOp_toCompl, StandardModule.map_toCompl, StandardModule.map_toCompl, realOp_toCompl]
    exact congrArg _ (PreStandardModule.ext fun i => hπ (x i))

/-- Vault `pushforward_along_surjections`, item 3 (Real version): `π_*(Ĥ_A, 0) ≅ (Ĥ_B, 0)` is
Real. -/
def standardPushforwardRIso (π : A →⋆ᵍ B) [hπr : π.IsRealHom] (hπ : Function.Surjective π) :
    ((RCycle.zeroOn (RGHilb.standard A)).pushforward π).RIso
      (RCycle.zeroOn (RGHilb.standard B)) :=
  ⟨StandardModule.pushforwardIso π hπ, Real.InteriorTensor.isReal_of_tmul _
    (StandardModule.map π) (fun ξ b => Cycle.pushforwardIso_tmul π
      (Cycle.zeroOn (GHilb.of (StandardModule A))) (Cycle.zeroOn (GHilb.of (StandardModule B)))
      (StandardModule.map π).toLinearMap (StandardModule.hinner_map π)
      (StandardModule.gradingOp_map π) (StandardModule.dense_span_map_smul_op π hπ)
      (fun _ _ => map_zero _) ξ b)
    (isReal_standardModuleMap hπr.out)⟩

/-! ### Interval modules -/

section Interval

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [SMul Aᵐᵒᵖ H₁] [CStarModule Aᵐᵒᵖ H₁]
  [CompleteSpace H₁] [GradedHilbertModule A H₁] [RealHilbertModule A H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [SMul Aᵐᵒᵖ H₂] [CStarModule Aᵐᵒᵖ H₂]
  [CompleteSpace H₂] [GradedHilbertModule A H₂] [RealHilbertModule A H₂]

lemma _root_.IndexTheory.HilbertModules.Adjointable.IsReal.interval {T : 𝓛[A](H₁, H₂)}
    (hT : T.IsReal) : T.interval.IsReal := fun ξ => ContinuousMap.ext fun s => hT (ξ s)

lemma _root_.IndexTheory.HilbertModules.StandardCoordinates.IsReal.interval
    {c : StandardCoordinates A H₂} (hc : c.IsReal) : c.interval.IsReal := fun p =>
  (hc p).interval

lemma realConj_pointwise (τ : C(unitInterval, 𝓛[A](H₂))) :
    realConj (pointwise τ) = pointwise ⟨fun s => realConj (τ s),
      continuous_realConj.comp τ.continuous⟩ :=
  Adjointable.ext fun _ => ContinuousMap.ext fun _ => rfl

/-- The evaluation `𝒦_{A[0,1]}(C(unitInterval, H)) → 𝒦_A(H)` at `s` is Real. -/
lemma isReal_evalCompacts (s : unitInterval) : (evalCompacts (A := A) (H := H₂) s).IsReal :=
  fun T => Subtype.ext <| by
    have h : familyOf (realConj T) =
        ⟨fun s => realConj (familyOf T s), continuous_realConj.comp (familyOf T).continuous⟩ :=
      pointwise_injective <| by
        rw [pointwise_familyOf, ← realConj_pointwise, pointwise_familyOf]
        rfl
    exact congrArg (fun τ : C(unitInterval, 𝓛[A](H₂)) => τ s) h

lemma isReal_ofHom {Θ : 𝒮 →⋆ᵍ 𝒦[C(unitInterval, A)](C(unitInterval, H₂))} (hΘ : Θ.IsReal)
    (s : unitInterval) : ((HomFamily.ofHom Θ).toFun s).IsReal :=
  (isReal_evalCompacts s).comp hΘ

end Interval

/-! ### The standard path of a Real concordance -/

/-- The standard path of a Real concordance (Real version of `Concordance.exists_standard_path`):
a path of Real homomorphisms on `Ĥ_B` and nondegenerate Real cycles essentially embedded (through
Real isometries) in the endpoints and in the ends of the path. -/
theorem RConcordance.exists_standard_path (c : RConcordance B) :
    ∃ (χ : HomFamily 𝒮 B (StandardModule B)) (hχ : ∀ s, (χ.toFun s).IsReal) (r₀ r₁ : RCycle B),
      r₀.toCycle.Nondegenerate ∧ r₁.toCycle.Nondegenerate ∧
      r₀.EssEmb (c.endpoint 0) ∧ r₀.EssEmb ⟨RGHilb.standard B, χ.toFun 0, hχ 0⟩ ∧
      r₁.EssEmb (c.endpoint 1) ∧ r₁.EssEmb ⟨RGHilb.standard B, χ.toFun 1, hχ 1⟩ := by
  have hr := c.red_nondegenerate
  let : RealHilbertModule C(unitInterval, B) (Cycle.red c.toCycle).E := c.red.E.instReal
  obtain ⟨U, hU⟩ := exists_isReal_stabilization (E := (Cycle.red c.toCycle).E)
    (StandardModule.coordinates B).interval StandardModule.isReal_coordinates.interval
    (Cycle.countablyGenerated_red c.toCycle).inMultiplier
  let j : EvenIsometry (C(unitInterval, B)) (Cycle.red c.toCycle).E
      C(unitInterval, StandardModule B) :=
    U.toIsometry.comp (EvenIsometry.inl (C(unitInterval, B)) (Cycle.red c.toCycle).E
      C(unitInterval, StandardModule B))
  have hj : j.IsReal := hU.toIsometry.comp isReal_isometry_inl
  have hΘ : (j.embCompacts.comp c.red.φ).IsReal := (isReal_embCompacts hj).comp c.red.isReal
  let χ : HomFamily 𝒮 B (StandardModule B) := HomFamily.ofHom (j.embCompacts.comp c.red.φ)
  have hχ : ∀ s, (χ.toFun s).IsReal := isReal_ofHom hΘ
  have hd : c.red.EssEmb (RCycle.homFamilyConcordance (H := RGHilb.standard B) χ hχ) :=
    ⟨j, hj, fun f =>
      congrArg (fun Θ : 𝒮 →⋆ᵍ 𝒦[C(unitInterval, B)](C(unitInterval, StandardModule B)) => Θ f)
      (HomFamily.toHom_ofHom (j.embCompacts.comp c.red.φ))⟩
  exact ⟨χ, hχ, c.red.pushforward (ev 0), c.red.pushforward (ev 1),
    hr.pushforward _, hr.pushforward _, c.red_essEmb.pushforward _,
    (hd.pushforward (ev 0)).trans
      (RCycle.RIso.essEmb (RCycle.homFamilyEndpointIso (H := RGHilb.standard B) χ hχ 0)),
    c.red_essEmb.pushforward _,
    (hd.pushforward (ev 1)).trans
      (RCycle.RIso.essEmb (RCycle.homFamilyEndpointIso (H := RGHilb.standard B) χ hχ 1))⟩

/-! ### Lifting a path of Real homomorphisms -/

set_option maxHeartbeats 800000 in
-- the final Real isomorphism unifies the carriers of the transported cycle
/-- Real version of `exists_lift_homFamily`. -/
theorem exists_lift_realHomFamily (π : A →⋆ᵍ B) [hπr : π.IsRealHom]
    (hπ : Function.Surjective π) (x' : RCycle A)
    (χ : HomFamily 𝒮 B ((x'.pushforward π).E ⊕[B] StandardModule B))
    (hχ : ∀ s, (χ.toFun s).IsReal)
    (h0 : χ.toFun 0 = (x'.pushforward π).φ.directSum (0 : 𝒮 →⋆ᵍ 𝒦[B](StandardModule B))) :
    ∃ x'' : RCycle A, RCycle.Equiv x'' x' ∧ Nonempty ((x''.pushforward π).RIso
      ⟨(x'.pushforward π).E.sum (RGHilb.standard B), χ.toFun 1, hχ 1⟩) := by
  let x₀ : RCycle A := x'.sum (RCycle.zeroOn (RGHilb.standard A))
  have i : (x₀.pushforward π).RIso
      ((x'.pushforward π).sum (RCycle.zeroOn (RGHilb.standard B))) :=
    (RCycle.RIso.pushforwardSum π x' _).trans
      (RCycle.RIso.sumCongr (RCycle.RIso.refl _) (standardPushforwardRIso π hπ))
  let ψ : unitInterval → 𝒮 →⋆ᵍ 𝒦[B]((x₀.pushforward π).E) := fun s =>
    i.symm.U.toIsometry.embCompacts.comp (χ.toFun s)
  have hψr : ∀ s, (ψ s).IsReal := fun s =>
    (isReal_embCompacts i.symm.isReal.toIsometry).comp (hχ s)
  have hψ : ∀ f, Continuous fun s => ψ s f := fun f =>
    i.symm.U.toIsometry.embCompacts.continuous.comp
      (continuous_induced_rng.2 (χ.continuous_apply f))
  have hQ0 : (pushforwardCompacts π x₀.E).comp x₀.φ = ψ 0 := GradedHom.ext fun f => by
    change (x₀.toCycle.pushforward π).φ f = i.symm.U.toIsometry.embCompacts (χ.toFun 0 f)
    rw [h0]
    exact i.toIso.symm.φ_eq f
  have hQr : (pushforwardCompacts π x₀.E).IsReal :=
    isReal_pushforwardHom π (φ := GradedHom.id 𝒦[A](x₀.E)) GradedHom.isReal_id
  obtain ⟨Φ, hΦc, hΦ0, hΦ, hΦr⟩ := exists_lift_path_realHom (pushforwardCompacts π x₀.E) hQr
    (surjective_pushforwardCompacts π hπ) ψ hψ hψr x₀.φ x₀.isReal hQ0
  refine ⟨⟨x₀.E, Φ 1, hΦr 1⟩, ?_, ⟨⟨⟨i.U, fun f e => ?_⟩, i.isReal⟩⟩⟩
  · have hfam : RCycle.Equiv ⟨x₀.E, x₀.φ, x₀.isReal⟩ ⟨x₀.E, Φ 1, hΦr 1⟩ :=
      RCycle.Equiv.of_homFamily (H := x₀.E) ⟨Φ, fun f => continuous_subtype_val.comp (hΦc f)⟩
        hΦr hΦ0 rfl x₀.isReal (hΦr 1)
    exact hfam.symm.trans (RCycle.Equiv.zeroSummand x' _).symm
  · have h1 : ((⟨x₀.E.toGHilb, Φ 1⟩ : KTheory.Cycle A).pushforward π).op f =
        (i.symm.U.toIsometry.embCompacts (χ.toFun 1 f) : 𝓛[B]((x₀.pushforward π).E)) :=
      congrArg (fun Θ : 𝒮 →⋆ᵍ 𝒦[B]((x₀.pushforward π).E) =>
        ((Θ f : 𝒦[B]((x₀.pushforward π).E)) : 𝓛[B]((x₀.pushforward π).E))) (hΦ 1)
    have h2 := EvenIsometry.embCompacts_apply i.symm.U.toIsometry (χ.toFun 1 f) (i.U e)
    have h3 : i.symm.U.toIsometry (i.U e) = e := i.U.symm_apply_apply e
    rw [h3] at h2
    change (KTheory.Cycle.op ⟨(x'.pushforward π).E.toGHilb.sum (GHilb.of (StandardModule B)),
      χ.toFun 1⟩ f) (i.U e) = i.U (((⟨x₀.E.toGHilb, Φ 1⟩ : KTheory.Cycle A).pushforward π).op f e)
    rw [h1]
    exact ((congrArg i.U h2).trans (i.U.apply_symm_apply _)).symm

/-! ### The ideal module -/

section Ideal

variable (π : A →⋆ᵍ B) [hπ : π.IsRealHom] (E : Type u)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]

/-- `N_π(E)` is `τ`-invariant. -/
lemma realOp_mem_nullSubmodule (e : E) (he : e ∈ (nullSubmodule π E).toSubmodule) :
    realOp (A := A) e ∈ (nullSubmodule π E).toSubmodule := fun b => by
  have h := realOp_tmul (A := A) (B := B) (leftMulHom.comp π) e (realConj b)
  rw [he, map_zero, realOp_self, realConj_realConj] at h
  exact h.symm

/-- The Real structure of `N_π(E)` as a Hilbert `A`-module. -/
@[instance_reducible]
def nullRealHilbertModule : RealHilbertModule A (nullSubmodule π E).toSubmodule :=
  RealHilbertModule.submodule _ (realOp_mem_nullSubmodule π E)

/-- `N_π(E)` is a Real graded Hilbert `ker π`-module, with the Real structure of `E`. -/
instance instRealHilbertModuleIdealModule : RealHilbertModule (Kernel π) (IdealModule π E) :=
  letI := nullRealHilbertModule π E
  RealHilbertModule.ofRealOp
    { toFun := fun x => (realOp (A := A) x.val : (nullSubmodule π E).toSubmodule)
      map_add' := fun x y => map_add (realOp (A := A)) x.val y.val
      map_smul' := fun c x => (realOp (A := A)).map_smulₛₗ c x.val }
    (fun x => RealHilbertModule.realOp_realOp (A := A) x.val)
    (fun x c => by
      change realOp (A := A) (x.val <• Kernel.incl π c) =
        realOp (A := A) x.val <• Kernel.incl π (realConj c)
      rw [RealHilbertModule.realOp_smul_op]; rfl)
    (fun x y => GradedSubalgebra.incl_injective <| by
      change ⟪realOp (A := A) x.val, realOp (A := A) y.val⟫_[A] =
        realConj (Kernel.incl π (IdealModule.innerJ x y))
      rw [RealHilbertModule.hinner_realOp]; rfl)
    (fun x => RealHilbertModule.realOp_gradingOp (A := A) x.val)

lemma isReal_compactsHom :
    letI := nullRealHilbertModule π E
    (IdealModule.compactsHom (π := π) (E := E)).IsReal := by
  let := nullRealHilbertModule π E
  exact fun T => Subtype.ext (Adjointable.ext fun _ => rfl)

end Ideal

/-- Real version of `exists_kernel_of_pushforward_op_eq_zero`: a Real cycle `(E', φ')` over `A`
with `φ'(f) ⊗ 1 = 0` for all `f` comes from `ker π`. -/
theorem KR.exists_kernel_of_pushforward_op_eq_zero (π : A →⋆ᵍʳ B)
    (x' : RCycle A) (h : ∀ f, (x'.toCycle.pushforward π.toGradedHom).op f = 0) :
    ∃ w : KR (Kernel π.toGradedHom), KR.map (RGradedHom.kernelIncl π) w = KR.mk x' := by
  obtain ⟨π, hπr⟩ := π
  have : π.IsRealHom := ⟨hπr⟩
  have hN : ∀ f e, x'.toCycle.op f e ∈ (nullSubmodule π x'.E).toSubmodule := fun f e b => by
    have := congrArg (fun T : 𝓛[B]((x'.toCycle.pushforward π).E) =>
      T (tmul (leftMulHom.comp π) e b)) (h f)
    exact (tensorOne_tmul _ _ _ _).symm.trans this
  let z := x'.restrict (nullSubmodule π x'.E) hN (realOp_mem_nullSubmodule π x'.E)
  let := nullRealHilbertModule π x'.E
  let w : RCycle (Kernel π) := ⟨RGHilb.of (IdealModule π x'.E),
    IdealModule.compactsHom.comp z.φ, (isReal_compactsHom π x'.E).comp z.isReal⟩
  have i : (w.pushforward (Kernel.incl π)).RIso z :=
    ⟨Cycle.pushforwardIso (Kernel.incl π) w.toCycle z.toCycle
      (LinearMap.id : (nullSubmodule π x'.E).toSubmodule →ₗ[ℂ] _)
      (fun _ _ => rfl) (fun _ => rfl)
      (dense_span_smul_op_of_surjective fun x => ⟨x, rfl⟩) (fun _ _ => rfl),
     Real.InteriorTensor.isReal_of_tmul _ (fun x : IdealModule π x'.E => x.val)
      (fun ξ b => Cycle.pushforwardIso_tmul (Kernel.incl π) w.toCycle z.toCycle
        (LinearMap.id : (nullSubmodule π x'.E).toSubmodule →ₗ[ℂ] _)
        (fun _ _ => rfl) (fun _ => rfl)
        (dense_span_smul_op_of_surjective fun x => ⟨x, rfl⟩) (fun _ _ => rfl) ξ b)
      fun _ => rfl⟩
  exact ⟨KR.mk w, (KR.mk_eq_mk.2 (.of_iso i)).trans
    (KR.mk_eq_mk.2 (x'.restrict_equiv _ hN _))⟩

/-! ### Liftable Real cycles -/

lemma RCycle.mk_congr {E : RGHilb B} {φ φ' : 𝒮 →⋆ᵍ 𝒦[B](E)} (h : φ = φ') (hr : φ.IsReal)
    (hr' : φ'.IsReal) : (⟨E, φ, hr⟩ : RCycle B) = ⟨E, φ', hr'⟩ := by
  subst h; rfl

/-- Real version of `Liftable`: a Real cycle `x' ∼ x` over `A` and a nondegenerate Real cycle `r`
over `B`, Real-essentially embedded in `π_* x'` and in `y`. -/
def RLiftable (π : A →⋆ᵍ B) [π.IsRealHom] (x : RCycle A) (y : RCycle B) : Prop :=
  ∃ (x' : RCycle A) (r : RCycle B), RCycle.Equiv x' x ∧ r.toCycle.Nondegenerate ∧
    r.EssEmb (x'.pushforward π) ∧ r.EssEmb y

variable {π : A →⋆ᵍ B} [π.IsRealHom] {x : RCycle A} {y y' : RCycle B}

lemma rliftable_pushforward (π : A →⋆ᵍ B) [π.IsRealHom] (x : RCycle A) :
    RLiftable π x (x.pushforward π) :=
  ⟨x, (x.pushforward π).red, .refl x, RCycle.red_nondegenerate _, RCycle.red_essEmb _,
    RCycle.red_essEmb _⟩

lemma RLiftable.of_iso (h : RLiftable π x y) (i : y.RIso y') : RLiftable π x y' := by
  obtain ⟨x', r, hx', hr, h1, h2⟩ := h
  exact ⟨x', r, hx', hr, h1, h2.trans (RCycle.RIso.essEmb i)⟩

lemma isReal_homFamily_trans {H : RGHilb B} (χ₁ χ₂ : HomFamily 𝒮 B H)
    (h : χ₁.toFun 1 = χ₂.toFun 0) (h₁ : ∀ s, (χ₁.toFun s).IsReal)
    (h₂ : ∀ s, (χ₂.toFun s).IsReal) (s : unitInterval) : ((χ₁.trans χ₂ h).toFun s).IsReal := by
  change (if (s : ℝ) ≤ 1 / 2 then _ else _ : 𝒮 →⋆ᵍ 𝒦[B](H)).IsReal
  split_ifs
  · exact h₁ _
  · exact h₂ _

/-- Real liftability is transported along a path of Real homomorphisms on `Ĥ_B`. -/
lemma rliftable_of_standard_path (hπ : Function.Surjective π)
    (χ : HomFamily 𝒮 B (StandardModule B)) (hχ : ∀ s, (χ.toFun s).IsReal) (r₀ r₁ : RCycle B)
    (hr₀ : r₀.toCycle.Nondegenerate) (hr₁ : r₁.toCycle.Nondegenerate) (h₀ : r₀.EssEmb y)
    (h₀' : r₀.EssEmb ⟨RGHilb.standard B, χ.toFun 0, hχ 0⟩) (h₁ : r₁.EssEmb y')
    (h₁' : r₁.EssEmb ⟨RGHilb.standard B, χ.toFun 1, hχ 1⟩) (h : RLiftable π x y) :
    RLiftable π x y' := by
  obtain ⟨x', r, hx', hr, h1, h2⟩ := h
  obtain ⟨i⟩ := RCycle.EssEmb.iso_of_nondegenerate hr hr₀ h2 h₀
  obtain ⟨j₁, hj₁r, hj₁⟩ := h1
  obtain ⟨j₂, hj₂r, hj₂⟩ := (RCycle.RIso.essEmb i).trans h₀'
  -- rotate `(φ' ⊗ 1) ⊕ 0` to `0 ⊕ χ₀`, then follow `0 ⊕ χ_s`
  let χ₁ := Cycle.rotHomFamily r.toCycle (E₁ := (x'.pushforward π).E.toGHilb)
    (E₂ := GHilb.of (StandardModule B)) j₁ j₂
  have hχ₁ : ∀ s, (χ₁.toFun s).IsReal := RCycle.isReal_rotHomFamily (E₁ := (x'.pushforward π).E)
    (E₂ := RGHilb.standard B) hj₁r hj₂r
  have h10 := Cycle.rotHomFamily_zero (r := r.toCycle) (z₁ := (x'.pushforward π).toCycle)
    (z₂ := ⟨GHilb.of (StandardModule B), χ.toFun 0⟩) hj₁ j₂
  have h11 := Cycle.rotHomFamily_one (r := r.toCycle) (z₁ := (x'.pushforward π).toCycle)
    (z₂ := ⟨GHilb.of (StandardModule B), χ.toFun 0⟩) j₁ hj₂
  have hχz : ∀ s, ((χ.zeroDirectSum ((x'.pushforward π).E)).toFun s).IsReal := fun s =>
    isReal_directSum (fun _ => realConj_zero.symm) (hχ s)
  have hχ₂ := isReal_homFamily_trans (H := (x'.pushforward π).E.sum (RGHilb.standard B)) χ₁
    (χ.zeroDirectSum _) h11 hχ₁ hχz
  obtain ⟨x'', hx'', ⟨i''⟩⟩ := exists_lift_realHomFamily π hπ x'
    (χ₁.trans (χ.zeroDirectSum _) h11) hχ₂ ((HomFamily.trans_zero _ _ _).trans h10)
  have h4 : r₁.EssEmb ⟨(x'.pushforward π).E.sum (RGHilb.standard B),
      (χ₁.trans (χ.zeroDirectSum _) h11).toFun 1, hχ₂ 1⟩ := by
    rw [RCycle.mk_congr (HomFamily.trans_one χ₁ (χ.zeroDirectSum _) h11) _ (hχz 1)]
    exact h₁'.trans (RCycle.essEmb_zero_directSum _ _)
  exact ⟨x'', r₁, hx''.trans hx', hr₁, h4.trans (RCycle.RIso.essEmb i''.symm), h₁⟩

lemma rliftable_iff_of_move (hπ : Function.Surjective π) (h : RCycle.Move y y') :
    RLiftable π x y ↔ RLiftable π x y' := by
  cases h with
  | iso i =>
    obtain ⟨i⟩ := i
    exact ⟨fun h => h.of_iso i, fun h => h.of_iso i.symm⟩
  | concordance c =>
    obtain ⟨χ, hχ, r₀, r₁, hr₀, hr₁, h₀, h₀', h₁, h₁'⟩ := c.exists_standard_path
    have hχs : ∀ s, (χ.symm.toFun s).IsReal := fun s => hχ _
    refine ⟨rliftable_of_standard_path hπ χ hχ r₀ r₁ hr₀ hr₁ h₀ h₀' h₁ h₁',
      rliftable_of_standard_path hπ χ.symm hχs r₁ r₀ hr₁ hr₀ h₁ ?_ h₀ ?_⟩
    · rw [RCycle.mk_congr (HomFamily.symm_zero χ) _ (hχ 1)]; exact h₁'
    · rw [RCycle.mk_congr (HomFamily.symm_one χ) _ (hχ 0)]; exact h₀'

lemma rliftable_iff_of_equiv (hπ : Function.Surjective π) (h : RCycle.Equiv y y') :
    RLiftable π x y ↔ RLiftable π x y' := by
  induction h with
  | rel y y' h => exact rliftable_iff_of_move hπ h
  | refl y => exact Iff.rfl
  | symm y y' _ ih => exact ih.symm
  | trans y y' y'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### The theorem -/

/-- Real version of `K.exists_kernel_of_map_eq_zero`: for a Real surjection `π : A → B`, every
class in `KR(A)` killed by `π_*` comes from `ker π`. -/
theorem KR.exists_kernel_of_map_eq_zero (π : A →⋆ᵍʳ B)
    (hπ : Function.Surjective π) (x : KR A) (hx : KR.map π x = 0) :
    ∃ y : KR (Kernel π.toGradedHom), KR.map (RGradedHom.kernelIncl π) y = x := by
  obtain ⟨π, hπr⟩ := π
  have : π.IsRealHom := ⟨hπr⟩
  induction x using KR.ind with | h x => ?_
  have hE : RCycle.Equiv (x.pushforward π) (RCycle.zero B) := KR.mk_eq_mk.1 hx
  obtain ⟨x', r, hx', -, h1, h2⟩ :=
    (rliftable_iff_of_equiv hπ hE).1 (rliftable_pushforward π x)
  obtain ⟨j, -, hj⟩ := h1
  have h0 : ∀ f, (x'.toCycle.pushforward π).op f = 0 := fun f => by
    change ((x'.pushforward π).φ f : 𝓛[B]((x'.pushforward π).E)) = 0
    rw [hj, Cycle.op_eq_zero_of_essEmb_zero h2.toCycle, _root_.map_zero]
    rfl
  obtain ⟨w, hw⟩ := KR.exists_kernel_of_pushforward_op_eq_zero ⟨π, hπr⟩ x' h0
  exact ⟨w, hw.trans (KR.mk_eq_mk.2 hx')⟩

/-- Vault `half_exactness_of_spectral_k_theory` (Real version): for a short exact sequence
`0 → J → A → B → 0` of Real graded C⋆-algebras, `KR(J) → KR(A) → KR(B)` is exact at `KR(A)`. -/
theorem KR.half_exact {J : Type u} [NonUnitalCStarAlgebra J] [PartialOrder J]
    [StarOrderedRing J] [Grading J] [RealStructure J] {ι : J →⋆ᵍʳ A} {π : A →⋆ᵍʳ B}
    (h : ShortExact ι.toGradedHom π.toGradedHom) :
    Function.Exact (KR.map ι) (KR.map π) := fun x => by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := KR.exists_kernel_of_map_eq_zero π h.surjective x hx
    exact ⟨KR.map (h.rkernelLift ι.isReal) y, by
      rw [← KR.map_comp_apply, KR.map_congr (ψ' := RGradedHom.kernelIncl π) h.comp_kernelLift]⟩
  · rintro ⟨y, rfl⟩
    rw [← KR.map_comp_apply, KR.map_congr (ψ' := 0) h.comp_eq_zero, KR.map_zero]
    rfl

end IndexTheory.Real
