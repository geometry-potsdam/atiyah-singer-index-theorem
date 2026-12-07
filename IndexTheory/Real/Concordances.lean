/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Cycles
public import IndexTheory.KTheory.Concordances

@[expose] public section

/-!
# Equivalence of Real cycles: isomorphisms, concordances, direct sums

Vault: `definitions/cycle_equivalence.md`, `statements/homotopy_gives_concordance.md`,
`statements/zero_summand_equivalence.md`, `statements/direct_sum_respects_equivalence.md`
(Real versions).

All witnesses are the plain ones (`KTheory/Equivalence.lean`, `KTheory/Concordances.lean`), read
on Real cycles via `RCycle.toCycle`; only their Realness is proved here.

* The canonical even unitaries `refl`, `symm`, `trans`, `sumMap`, `sumComm`, `sumAssoc`,
  `sumZero` are Real (for Real inputs), giving the Real isomorphisms `RCycle.RIso.*`.
* `InteriorTensor.isReal_of_tmul`: a unitary `ξ ⊗ b ↦ j(ξ) b` (such as the abstract
  evaluation unitary `pushUnitary`) is Real when `j` commutes with the Real structures. This
  makes all endpoint isomorphisms Real.
* `C(I, H)` is a Real Hilbert `A[0,1]`-module (pointwise `τ_H`), and `Φ = M_{φ_s}` is Real when
  every `φ_s` is (`HomFamily.isReal_toHom`); the cone `C₀((0,1], E')` is a Real submodule.
* `RCycle.Equiv.of_homFamily`, `RCycle.Equiv.zeroSummand`, `RCycle.Equiv.sum`.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj Relation MulOpposite

universe u

local notation "I" => unitInterval

/-! ### Realness of the canonical even unitaries -/

section Unitaries

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {E F G E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F] [RealHilbertModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [GradedHilbertModule A G] [RealHilbertModule A G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [GradedHilbertModule A E'] [RealHilbertModule A E']
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Aᵐᵒᵖ F'] [CStarModule Aᵐᵒᵖ F']
  [GradedHilbertModule A F'] [RealHilbertModule A F']

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.isReal_refl :
    (EvenUnitary.refl A E).IsReal := fun _ => rfl

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.IsReal.trans {U : EvenUnitary A E F}
    {V : EvenUnitary A F G} (hU : U.IsReal) (hV : V.IsReal) : (U.trans V).IsReal := fun e => by
  rw [EvenUnitary.trans_apply, EvenUnitary.trans_apply, hU, hV]

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.IsReal.symm {U : EvenUnitary A E F}
    (hU : U.IsReal) : U.symm.IsReal := fun f =>
  U.injective (by rw [EvenUnitary.apply_symm_apply, hU, EvenUnitary.apply_symm_apply])

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.IsReal.sumMap {U : EvenUnitary A E E'}
    {V : EvenUnitary A F F'} (hU : U.IsReal) (hV : V.IsReal) : (U.sumMap V).IsReal := fun x => by
  change HilbertModules.DirectSum.mk (A := A) (U (realOp (A := A) x.1)) (V (realOp (A := A) x.2)) =
    HilbertModules.DirectSum.mk (A := A) (realOp (A := A) (U x.1)) (realOp (A := A) (V x.2))
  rw [hU, hV]

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.isReal_sumComm :
    (EvenUnitary.sumComm A E F).IsReal := fun _ => rfl

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.isReal_sumAssoc :
    (EvenUnitary.sumAssoc A E F G).IsReal := fun _ => rfl

lemma _root_.IndexTheory.HilbertModules.EvenUnitary.isReal_sumZero :
    (EvenUnitary.sumZero A E).IsReal := fun _ => rfl

end Unitaries

/-! ### The abstract evaluation unitary -/

section Push

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule B G] [RealHilbertModule B G]
variable {ψ : A →⋆ᵍ B} [ψ.IsRealHom]
variable {M : Type*}
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] [CompleteSpace M]
  [GradedHilbertModule A M] [RealHilbertModule A M]

/-- An even unitary `U : M ⊗_ψ B ≅ G` with `U (ξ ⊗ b) = j(ξ) b` (e.g. the abstract evaluation
unitary `InteriorTensor.pushUnitary`) is Real if `j ∘ τ_M = τ_G ∘ j`. -/
lemma InteriorTensor.isReal_of_tmul (U : EvenUnitary B (M ⊗_[leftMulHom.comp ψ] B) G)
    (j : M → G) (hU : ∀ ξ b, U (InteriorTensor.tmul (leftMulHom.comp ψ) ξ b) = j ξ <• b)
    (hjr : ∀ ξ, j (realOp (A := A) ξ) = realOp (A := B) (j ξ)) : U.IsReal :=
  InteriorTensor.realOp_comm_of_tmul (leftMulHom.comp ψ) U.toLinearMap U.toIsometry.continuous
    fun ξ b => by
      change U _ = realOp (A := B) (U _)
      rw [hU, hU, hjr, realOp_self, RealHilbertModule.realOp_smul_op]

end Push

/-! ### Interval modules -/

section Interval

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]
  [GradedHilbertModule A H] [RealHilbertModule A H]

/-- The pointwise Real structure `(τ ξ)(s) = τ_H (ξ s)` on `C(I, H)`. -/
def intervalRealOp : C(I, H) →ₗ⋆[ℂ] C(I, H) where
  toFun ξ := ⟨fun s => realOp (A := A) (ξ s), continuous_realOp.comp ξ.continuous⟩
  map_add' ξ η := ContinuousMap.ext fun s => map_add (realOp (A := A)) (ξ s) (η s)
  map_smul' c ξ := ContinuousMap.ext fun s => (realOp (A := A)).map_smulₛₗ c (ξ s)

/-- `C(I, H)` is a Real graded Hilbert `A[0,1]`-module, with the pointwise Real structure. -/
instance instRealHilbertModuleInterval : RealHilbertModule (C(I, A)) C(I, H) :=
  RealHilbertModule.ofRealOp (intervalRealOp (A := A))
    (fun ξ => ContinuousMap.ext fun s => RealHilbertModule.realOp_realOp (A := A) (ξ s))
    (fun ξ b => ContinuousMap.ext fun s => RealHilbertModule.realOp_smul_op (A := A) (ξ s) (b s))
    (fun ξ η => ContinuousMap.ext fun s => RealHilbertModule.hinner_realOp (A := A) (ξ s) (η s))
    (fun ξ => ContinuousMap.ext fun s => RealHilbertModule.realOp_gradingOp (A := A) (ξ s))

@[simp] lemma realOp_interval_apply (ξ : C(I, H)) (s : I) :
    realOp (A := C(I, A)) ξ s = realOp (A := A) (ξ s) := rfl

variable [CompleteSpace H] {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] [RealStructure C]

/-- `Φ = M_{s ↦ φ_s}` is Real if every `φ_s` is. -/
lemma _root_.IndexTheory.KTheory.HomFamily.isReal_toHom (φ : HomFamily C A H)
    (hφ : ∀ s, (φ.toFun s).IsReal) : φ.toHom.IsReal := fun f =>
  Subtype.ext <| Adjointable.ext fun ξ => ContinuousMap.ext fun s => by
    change (φ.toFun s (realConj f) : 𝓛[A](H)) (ξ s) =
      realOp (A := A) ((φ.toFun s f : 𝓛[A](H)) (realOp (A := A) (ξ s)))
    rw [hφ s f]; rfl

end Interval

/-! ### Real submodules and the cone -/

section Submodule

variable {B G : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B] [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
  [GradedHilbertModule B G] [RealHilbertModule B G]

/-- A closed graded submodule invariant under `τ` is a Real Hilbert module. Not an instance. -/
@[instance_reducible]
def RealHilbertModule.submodule (S : HilbertSubmodule B G)
    (hS : ∀ x ∈ S.toSubmodule, realOp (A := B) x ∈ S.toSubmodule) :
    RealHilbertModule B S.toSubmodule :=
  RealHilbertModule.ofRealOp
    { toFun := fun x => ⟨realOp (A := B) (x : G), hS x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (realOp (A := B)) (x : G) y)
      map_smul' := fun c x => Subtype.ext ((realOp (A := B)).map_smulₛₗ c (x : G)) }
    (fun x => Subtype.ext (RealHilbertModule.realOp_realOp (A := B) (x : G)))
    (fun x b => Subtype.ext (RealHilbertModule.realOp_smul_op (A := B) (x : G) b))
    (fun x y => RealHilbertModule.hinner_realOp (A := B) (x : G) (y : G))
    (fun x => Subtype.ext (RealHilbertModule.realOp_gradingOp (A := B) (x : G)))

end Submodule

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

lemma realOp_mem_cone {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H]
    [CStarModule Aᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule A H] [RealHilbertModule A H]
    (η : C(I, H)) (h : η ∈ (cone A H).toSubmodule) :
    realOp (A := C(I, A)) η ∈ (cone A H).toSubmodule := by
  change realOp (A := A) (η 0) = 0
  rw [show η 0 = 0 from h, map_zero]

namespace RGHilb

/-- `C(I, H)` as a bundled Real module over `A[0,1]`. -/
abbrev interval (H : RGHilb A) : RGHilb C(I, A) := RGHilb.of C(I, H)

/-- The Real cone `C₀((0,1], E')`. -/
def cone (E' : RGHilb A) : RGHilb C(I, A) where
  toGHilb := E'.toGHilb.cone
  instReal := RealHilbertModule.submodule (KTheory.cone A E') (realOp_mem_cone (A := A))

end RGHilb

/-! ### Real isomorphisms -/

namespace RCycle

/-- The zero cycle `(E, 0)` on a Real module. -/
def zeroOn (E : RGHilb A) : RCycle A := ⟨E, 0, fun _ => realConj_zero.symm⟩

@[simp] lemma toCycle_zeroOn (E : RGHilb A) : (zeroOn E).toCycle = Cycle.zeroOn E.toGHilb := rfl

namespace RIso

variable {x y z w : RCycle A}

/-- The identity. -/
def refl (x : RCycle A) : x.RIso x := ⟨Cycle.Iso.refl _, EvenUnitary.isReal_refl⟩

/-- The inverse. -/
def symm (i : x.RIso y) : y.RIso x := ⟨i.toIso.symm, i.isReal.symm⟩

/-- The composition. -/
def trans (i : x.RIso y) (j : y.RIso z) : x.RIso z :=
  ⟨i.toIso.trans j.toIso, i.isReal.trans j.isReal⟩

/-- `x ≅ z` and `y ≅ w` give `x ⊕ y ≅ z ⊕ w`. -/
def sumCongr (i : x.RIso z) (j : y.RIso w) : (x.sum y).RIso (z.sum w) :=
  ⟨i.toIso.sumCongr j.toIso, i.isReal.sumMap j.isReal⟩

/-- `x ⊕ y ≅ y ⊕ x`. -/
def sumComm (x y : RCycle A) : (x.sum y).RIso (y.sum x) :=
  ⟨Cycle.Iso.sumComm x.toCycle y.toCycle, EvenUnitary.isReal_sumComm⟩

/-- `(x ⊕ y) ⊕ z ≅ x ⊕ (y ⊕ z)`. -/
def sumAssoc (x y z : RCycle A) : ((x.sum y).sum z).RIso (x.sum (y.sum z)) :=
  ⟨Cycle.Iso.sumAssoc x.toCycle y.toCycle z.toCycle, EvenUnitary.isReal_sumAssoc⟩

/-- `x ⊕ (0, 0) ≅ x`. -/
def sumZero (x : RCycle A) : (x.sum (zero A)).RIso x :=
  ⟨Cycle.Iso.sumZero x.toCycle, EvenUnitary.isReal_sumZero⟩

/-- `ψ_*(x ⊕ y) ≅ ψ_* x ⊕ ψ_* y`. -/
def pushforwardSum {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Grading B] [RealStructure B] (ψ : A →⋆ᵍ B) [ψ.IsRealHom] (x y : RCycle A) :
    ((x.sum y).pushforward ψ).RIso ((x.pushforward ψ).sum (y.pushforward ψ)) :=
  ⟨Cycle.Iso.pushforwardSum ψ x.toCycle y.toCycle, InteriorTensor.isReal_sumUnitary _⟩

end RIso

/-! ### The equivalence relation -/

lemma Equiv.refl (x : RCycle A) : RCycle.Equiv x x := EqvGen.refl x

lemma Equiv.symm {x y : RCycle A} (h : RCycle.Equiv x y) : RCycle.Equiv y x := EqvGen.symm _ _ h

lemma Equiv.trans {x y z : RCycle A} (h : RCycle.Equiv x y) (h' : RCycle.Equiv y z) :
    RCycle.Equiv x z :=
  EqvGen.trans _ _ _ h h'

lemma Equiv.of_iso {x y : RCycle A} (i : x.RIso y) : RCycle.Equiv x y := EqvGen.rel _ _ (.iso ⟨i⟩)

lemma Equiv.endpoints (c : RConcordance A) : RCycle.Equiv (c.endpoint 0) (c.endpoint 1) :=
  EqvGen.rel _ _ (.concordance c)

/-- A Real concordance whose endpoints are Real-isomorphic to `x` and `y` gives `x ∼ y`. -/
lemma Equiv.of_concordance {x y : RCycle A} (c : RConcordance A) (i₀ : (c.endpoint 0).RIso x)
    (i₁ : (c.endpoint 1).RIso y) : RCycle.Equiv x y :=
  ((Equiv.of_iso i₀).symm.trans (Equiv.endpoints c)).trans (Equiv.of_iso i₁)

/-! ### Homotopies give concordances -/

/-- The Real concordance `(C(I, H), Φ)` of a homotopy of Real homomorphisms. -/
def homFamilyConcordance {H : RGHilb A} (φ : HomFamily 𝒮 A H) (hφ : ∀ s, (φ.toFun s).IsReal) :
    RConcordance A :=
  ⟨H.interval, φ.toHom, φ.isReal_toHom hφ⟩

/-- `(ev_t)_* (C(I, H), Φ) ≅ (H, φ_t)` is Real. -/
def homFamilyEndpointIso {H : RGHilb A} (φ : HomFamily 𝒮 A H) (hφ : ∀ s, (φ.toFun s).IsReal)
    (t : I) : ((homFamilyConcordance φ hφ).endpoint t).RIso ⟨H, φ.toFun t, hφ t⟩ :=
  letI : RealHilbertModule C(I, A) φ.concordance.E := (homFamilyConcordance φ hφ).E.instReal
  ⟨φ.endpointIso t, Real.InteriorTensor.isReal_of_tmul _ (fun ξ : C(I, H) => ξ t)
    (φ.endpointIso_tmul t) fun _ => rfl⟩

/-- Vault `homotopy_gives_concordance` (Real version): a homotopy `(φ_s)` of Real homomorphisms
gives `(H, φ₀) ∼ (H, φ₁)`. The endpoints are given as equations, so that the `isReal` fields of the
cycles are arbitrary. -/
theorem Equiv.of_homFamily {H : RGHilb A} (φ : HomFamily 𝒮 A H) (hφ : ∀ s, (φ.toFun s).IsReal)
    {φ₀ φ₁ : 𝒮 →⋆ᵍ 𝒦[A](H)} (h₀ : φ.toFun 0 = φ₀) (h₁ : φ.toFun 1 = φ₁) (hr₀ : φ₀.IsReal)
    (hr₁ : φ₁.IsReal) : RCycle.Equiv ⟨H, φ₀, hr₀⟩ ⟨H, φ₁, hr₁⟩ := by
  subst h₀ h₁
  exact .of_concordance (homFamilyConcordance φ hφ) (homFamilyEndpointIso φ hφ 0)
    (homFamilyEndpointIso φ hφ 1)

/-- The constant Real concordance of `y`. -/
abbrev constConcordance (y : RCycle A) : RConcordance A :=
  homFamilyConcordance (HomFamily.const y.φ) fun _ => y.isReal

/-- The endpoints of the constant concordance of `y` are Real-isomorphic to `y`. -/
def constConcordanceIso (y : RCycle A) (t : I) : (y.constConcordance.endpoint t).RIso y :=
  homFamilyEndpointIso (HomFamily.const y.φ) (fun _ => y.isReal) t

/-! ### Zero summands -/

/-- The Real cone concordance `(C(I, E) ⊕ C₀((0,1], E'), M_φ ⊕ 0)`. -/
def coneConcordance (x : RCycle A) (E' : RGHilb A) : RConcordance A :=
  ⟨x.E.interval.sum E'.cone, (HomFamily.const x.φ).toHom.directSum 0,
    isReal_directSum ((HomFamily.const x.φ).isReal_toHom fun _ => x.isReal)
      fun _ => realConj_zero.symm⟩

/-- `(ev₀)_*` of the cone concordance is Real-isomorphic to `x`. -/
def coneConcordanceIso₀ (x : RCycle A) (E' : RGHilb A) :
    ((x.coneConcordance E').endpoint 0).RIso x :=
  letI : RealHilbertModule C(I, A) (x.toCycle.coneConcordance E'.toGHilb).E :=
    (x.coneConcordance E').E.instReal
  ⟨x.toCycle.coneConcordanceIso₀ E'.toGHilb, Real.InteriorTensor.isReal_of_tmul _
    (coneEval₀ x.E.toGHilb E'.toGHilb) (x.toCycle.coneConcordanceIso₀_tmul E'.toGHilb) fun _ => rfl⟩

/-- `(ev₁)_*` of the cone concordance is Real-isomorphic to `x ⊕ (E', 0)`. -/
def coneConcordanceIso₁ (x : RCycle A) (E' : RGHilb A) :
    ((x.coneConcordance E').endpoint 1).RIso (x.sum (zeroOn E')) :=
  letI : RealHilbertModule C(I, A) (x.toCycle.coneConcordance E'.toGHilb).E :=
    (x.coneConcordance E').E.instReal
  letI : RealHilbertModule A (x.toCycle.sum (Cycle.zeroOn E'.toGHilb)).E :=
    (x.sum (zeroOn E')).E.instReal
  ⟨x.toCycle.coneConcordanceIso₁ E'.toGHilb, Real.InteriorTensor.isReal_of_tmul _
    (coneEval₁ x.E.toGHilb E'.toGHilb) (x.toCycle.coneConcordanceIso₁_tmul E'.toGHilb) fun _ => rfl⟩

/-- Vault `zero_summand_equivalence` (Real version): `(E, φ) ∼ (E ⊕ E', φ ⊕ 0)`. -/
lemma Equiv.zeroSummand (x : RCycle A) (E' : RGHilb A) : RCycle.Equiv x (x.sum (zeroOn E')) :=
  .of_concordance (x.coneConcordance E') (x.coneConcordanceIso₀ E') (x.coneConcordanceIso₁ E')

/-! ### Direct sums respect equivalence -/

lemma Equiv.sum_left_of_move {x x' : RCycle A} (h : RCycle.Move x x') (y : RCycle A) :
    RCycle.Equiv (x.sum y) (x'.sum y) := by
  cases h with
  | iso i =>
    obtain ⟨i⟩ := i
    exact .of_iso (i.sumCongr (RIso.refl y))
  | concordance c =>
    exact .of_concordance (c.sum y.constConcordance)
      ((RIso.pushforwardSum (ev 0) c y.constConcordance).trans
        ((RIso.refl _).sumCongr (y.constConcordanceIso 0)))
      ((RIso.pushforwardSum (ev 1) c y.constConcordance).trans
        ((RIso.refl _).sumCongr (y.constConcordanceIso 1)))

lemma Equiv.sum_left {x x' : RCycle A} (h : RCycle.Equiv x x') (y : RCycle A) :
    RCycle.Equiv (x.sum y) (x'.sum y) := by
  induction h with
  | rel x x' h => exact sum_left_of_move h y
  | refl x => exact .refl _
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Vault `direct_sum_respects_equivalence` (Real version). -/
lemma Equiv.sum {x x' y y' : RCycle A} (hx : RCycle.Equiv x x') (hy : RCycle.Equiv y y') :
    RCycle.Equiv (x.sum y) (x'.sum y') :=
  ((((Equiv.sum_left hx y).trans (.of_iso (RIso.sumComm x' y))).trans
    (Equiv.sum_left hy x')).trans (.of_iso (RIso.sumComm y' x')))

end RCycle

end IndexTheory.Real
