/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Contractible
public import IndexTheory.KTheory.MappingCone
public import IndexTheory.KTheory.ExactChase

@[expose] public section

/-!
# The exact sequences of a mapping cone

Vault: `statements/mapping_cone_exactness.md`, `statements/mapping_cone_excision.md`,
`statements/mapping_cone_puppe_sequence.md`.

For a graded ⋆-homomorphism `ψ : A → B` the sequence
`K(SA) → K(SB) → K(C_ψ) → K(A) → K(B)` is exact at `K(SB)`, `K(C_ψ)` and `K(A)`
(`MappingCone.exact_map_suspension_map_j`, `MappingCone.exact_map_j_map_p`,
`MappingCone.exact_map_p_map`), and for a short exact sequence `0 → J → A → B → 0` the kernel
inclusion `e : J → C_π` induces a bijection on `K` (`ShortExact.bijective_map_kernelInclusion`).

Everything here is derived, as in the vault, from three properties of `K`: functoriality and
homotopy invariance (`K.map_comp`, `K.map_eq_of_homotopic`), half-exactness (`K.half_exact`) and
`K.map_zero`. The auxiliary short exact sequences are

* `MappingCone.shortExact_j_p`: `0 → SB → C_ψ → A → 0`;
* `Cylinder.shortExact_i_q`: `0 → C_ψ → Z_ψ → B → 0` for the mapping cylinder `Z_ψ`;
* `ShortExact.shortExact_kernelInclusion_toCone`: `0 → J → C_π → CB → 0`;
* `ShortExact.shortExact_excision`: `0 → CJ → C_e → S(CB) → 0`.

Plain version only.
-/

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules unitInterval

/-! ### Algebra-level constructions -/

section Algebra

variable {J A B : Type u}
  [NonUnitalCStarAlgebra J] [Grading J] [NonUnitalCStarAlgebra A] [Grading A]
  [NonUnitalCStarAlgebra B] [Grading B]

namespace MappingCone

variable (ψ : A →⋆ᵍ B)

lemma continuous_iff {ψ : A →⋆ᵍ B} {T : Type*} [TopologicalSpace T] {f : T → MappingCone ψ} :
    Continuous f ↔ Continuous (fun t => p ψ (f t)) ∧ Continuous (fun t => toCone ψ (f t)) :=
  GradedSubalgebra.continuous_iff.trans
    ⟨fun h => ⟨continuous_fst.comp h, continuous_snd.comp h⟩, fun h => h.1.prodMk h.2⟩

/-- Vault `mapping_cone_puppe_sequence_proof`, (1): `0 → SB --j_ψ--> C_ψ --p_ψ--> A → 0` is a
short exact sequence, for every graded ⋆-homomorphism `ψ`. -/
theorem shortExact_j_p : ShortExact (j ψ) (p ψ) where
  injective f g hfg := Suspension.ext fun t => congrArg (fun x => toCone ψ x t) hfg
  surjective a :=
    ⟨of a (Cone.of ⟨fun t => (((1 - (t : ℝ) : ℝ)) : ℂ) • ψ a, by fun_prop⟩ (by simp)) (by simp),
      rfl⟩
  exact x := by
    constructor
    · intro hx
      have h0 : toCone ψ x 0 = 0 := by rw [toCone_apply_zero, hx, map_zero]
      exact ⟨Suspension.of ((coneSubalgebra B).incl (toCone ψ x)) h0 (Cone.apply_one _),
        MappingCone.ext hx.symm (Cone.ext fun t => rfl)⟩
    · rintro ⟨f, rfl⟩
      rfl

end MappingCone

/-! #### The mapping cylinder -/

/-- The mapping cylinder as a closed graded ⋆-subalgebra of `A ⊕ B[0,1]`. -/
def cylinderSubalgebra (ψ : A →⋆ᵍ B) : GradedSubalgebra (A × C(unitInterval, B)) :=
  .equalizer ((ev 0).comp (GradedHom.snd A C(unitInterval, B)))
    (ψ.comp (GradedHom.fst A C(unitInterval, B)))

/-- The **mapping cylinder** `Z_ψ = {(a, f) ∈ A ⊕ B[0,1] | f 0 = ψ a}` (vault
`mapping_cone_exactness_proof`). -/
abbrev Cylinder (ψ : A →⋆ᵍ B) : Type u := (cylinderSubalgebra ψ).Carrier

/-- The constant paths `B → B[0,1]`. -/
def IntervalAlgebra.const : B →⋆ᵍ C(unitInterval, B) where
  toFun b := ContinuousMap.const _ b
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

namespace Cylinder

variable (ψ : A →⋆ᵍ B)

/-- `r : Z_ψ → A`, `(a, f) ↦ a`. -/
def r : Cylinder ψ →⋆ᵍ A := (GradedHom.fst A _).comp (cylinderSubalgebra ψ).incl

/-- The second coordinate `Z_ψ → B[0,1]`, `(a, f) ↦ f`. -/
def path : Cylinder ψ →⋆ᵍ C(unitInterval, B) :=
  (GradedHom.snd A _).comp (cylinderSubalgebra ψ).incl

variable {ψ}

lemma path_apply_zero (z : Cylinder ψ) : path ψ z 0 = ψ (r ψ z) := z.2

@[ext] lemma ext {x y : Cylinder ψ} (h₁ : r ψ x = r ψ y) (h₂ : path ψ x = path ψ y) : x = y :=
  GradedSubalgebra.incl_injective (Prod.ext h₁ h₂)

lemma continuous_iff {T : Type*} [TopologicalSpace T] {f : T → Cylinder ψ} :
    Continuous f ↔ Continuous (fun t => r ψ (f t)) ∧ Continuous (fun t => path ψ (f t)) :=
  GradedSubalgebra.continuous_iff.trans
    ⟨fun h => ⟨continuous_fst.comp h, continuous_snd.comp h⟩, fun h => h.1.prodMk h.2⟩

/-- The element `(a, f)` of `Z_ψ`, for `f 0 = ψ a`. -/
def of (a : A) (f : C(unitInterval, B)) (h : f 0 = ψ a) : Cylinder ψ :=
  (cylinderSubalgebra ψ).of (a, f) h

variable (ψ)

/-- `q : Z_ψ → B`, `(a, f) ↦ f 1`. -/
def q : Cylinder ψ →⋆ᵍ B := (ev 1).comp (path ψ)

/-- `i : C_ψ → Z_ψ`, `(a, f) ↦ (a, f)`. -/
def i : MappingCone ψ →⋆ᵍ Cylinder ψ :=
  (cylinderSubalgebra ψ).lift
    ((MappingCone.p ψ).prod ((coneSubalgebra B).incl.comp (MappingCone.toCone ψ)))
    fun x => MappingCone.toCone_apply_zero x

/-- `c : A → Z_ψ`, `a ↦ (a, const (ψ a))`. -/
def c : A →⋆ᵍ Cylinder ψ :=
  (cylinderSubalgebra ψ).lift ((GradedHom.id A).prod (IntervalAlgebra.const.comp ψ)) fun _ => rfl

lemma r_comp_i : (r ψ).comp (i ψ) = MappingCone.p ψ := rfl

lemma q_comp_c : (q ψ).comp (c ψ) = ψ := rfl

lemma r_comp_c : (r ψ).comp (c ψ) = GradedHom.id A := rfl

/-- Vault `mapping_cone_exactness_proof`: `0 → C_ψ --i--> Z_ψ --q--> B → 0` is a short exact
sequence. -/
theorem shortExact_i_q : ShortExact (i ψ) (q ψ) where
  injective x y hxy := MappingCone.ext (congrArg (r ψ) hxy)
    (GradedSubalgebra.incl_injective (congrArg (path ψ) hxy))
  surjective b :=
    ⟨of 0 ⟨fun t => ((t : ℝ) : ℂ) • b, by fun_prop⟩ (by simp), by
      change (((1 : unitInterval) : ℝ) : ℂ) • b = b
      simp⟩
  exact z := by
    constructor
    · intro hz
      exact ⟨MappingCone.of (r ψ z) (Cone.of (path ψ z) hz) (path_apply_zero z),
        Cylinder.ext rfl rfl⟩
    · rintro ⟨x, rfl⟩
      exact Cone.apply_one (MappingCone.toCone ψ x)

/-- Scaling `t ↦ s t` of `[0,1]`. -/
def scaleMap (s : unitInterval) : C(unitInterval, unitInterval) := ⟨fun t => s * t, by fun_prop⟩

/-- `H_s : Z_ψ → Z_ψ`, `(a, f) ↦ (a, f(s ·))`. -/
def retraction (s : unitInterval) : Cylinder ψ →⋆ᵍ Cylinder ψ :=
  (cylinderSubalgebra ψ).lift ((r ψ).prod ((IntervalAlgebra.comap (scaleMap s)).comp (path ψ)))
    fun z => by
      change path ψ z (s * 0) = ψ (r ψ z)
      rw [mul_zero, path_apply_zero]

/-- The homotopy `s ↦ H_s` from `c ∘ r` to `id_{Z_ψ}`. -/
def retractionHomotopy : GradedHom.Homotopy ((c ψ).comp (r ψ)) (GradedHom.id (Cylinder ψ)) :=
  { toFun := retraction ψ
    continuous_apply := fun z => continuous_iff.2 ⟨continuous_const,
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        show Continuous fun p : unitInterval × unitInterval => path ψ z (p.1 * p.2) from
          (path ψ z).continuous.comp (by fun_prop)⟩
    source := GradedHom.ext fun z => Cylinder.ext rfl <| ContinuousMap.ext fun t => by
      change path ψ z (0 * t) = ψ (r ψ z)
      rw [zero_mul, path_apply_zero]
    target := GradedHom.ext fun z => Cylinder.ext rfl <| ContinuousMap.ext fun t => by
      change path ψ z (1 * t) = path ψ z t
      rw [one_mul] }

/-- Vault `mapping_cone_exactness_proof`: `c ∘ r` is homotopic to `id_{Z_ψ}`. -/
theorem homotopic_c_comp_r : ((c ψ).comp (r ψ)).Homotopic (GradedHom.id (Cylinder ψ)) :=
  ⟨retractionHomotopy ψ⟩

end Cylinder

/-! #### The sequences for excision -/

namespace ShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B}

/-- The kernel inclusion `e : J → C_π`, `x ↦ (ι x, 0)`, of a short exact sequence (vault
`mapping_cone_algebra`, item 4). -/
def kernelInclusion (h : ShortExact ι π) : J →⋆ᵍ MappingCone π :=
  MappingCone.kernelInclusion ι π h.comp_eq_zero

lemma kernelInclusion_injective (h : ShortExact ι π) : Function.Injective h.kernelInclusion :=
  fun _ _ hxy => h.injective (congrArg (MappingCone.p π) hxy)

/-- Vault `mapping_cone_excision_proof`: `0 → J --e--> C_π --ρ--> CB → 0` is a short exact
sequence, where `ρ(a, f) = f`. -/
theorem shortExact_kernelInclusion_toCone (h : ShortExact ι π) :
    ShortExact h.kernelInclusion (MappingCone.toCone π) where
  injective := h.kernelInclusion_injective
  surjective f := by
    obtain ⟨a, ha⟩ := h.surjective (f 0)
    exact ⟨MappingCone.of a f ha.symm, rfl⟩
  exact x := by
    constructor
    · intro hx
      have h0 : π (MappingCone.p π x) = 0 := by
        rw [← MappingCone.toCone_apply_zero, hx]; rfl
      obtain ⟨y, hy⟩ := h.exists_of_apply_eq_zero h0
      exact ⟨y, MappingCone.ext hy hx.symm⟩
    · rintro ⟨y, rfl⟩
      rfl

/-- `σ : C_e → S(CB)`, `(x, G) ↦ ρ ∘ G` (vault `mapping_cone_excision_proof`). -/
def excisionSigma (h : ShortExact ι π) : MappingCone h.kernelInclusion →⋆ᵍ Suspension (Cone B) :=
  (suspensionSubalgebra (Cone B)).lift
    ((IntervalAlgebra.map (MappingCone.toCone π)).comp
      ((coneSubalgebra (MappingCone π)).incl.comp (MappingCone.toCone h.kernelInclusion)))
    fun X => mem_suspensionSubalgebra.2
      ⟨by
        change MappingCone.toCone π (MappingCone.toCone h.kernelInclusion X 0) = 0
        rw [MappingCone.toCone_apply_zero]; rfl,
      by
        change MappingCone.toCone π (MappingCone.toCone h.kernelInclusion X 1) = 0
        rw [Cone.apply_one, map_zero]⟩

/-- `k : CJ → C_e`, `f ↦ (f 0, e ∘ f)` (vault `mapping_cone_excision_proof`). -/
def excisionK (h : ShortExact ι π) : Cone J →⋆ᵍ MappingCone h.kernelInclusion :=
  (mappingConeSubalgebra h.kernelInclusion).lift
    (((ev 0).comp (coneSubalgebra J).incl).prod (Cone.map h.kernelInclusion))
    fun _ => mem_mappingConeSubalgebra.2 rfl

/-- Vault `mapping_cone_excision_proof`: `0 → CJ --k--> C_e --σ--> S(CB) → 0` is a short exact
sequence. -/
theorem shortExact_excision (h : ShortExact ι π) :
    ShortExact h.excisionK h.excisionSigma where
  injective f g hfg := Cone.ext fun t => h.kernelInclusion_injective <|
    congrArg (fun X => MappingCone.toCone h.kernelInclusion X t) hfg
  surjective F := by
    -- lift `s ↦ F(s)(0)` to a loop `g` in `A` based at `0`
    have hF := (suspensionSubalgebra (Cone B)).continuous_coe F
    obtain ⟨g, hg, hg₀, hg₁⟩ := exists_lift_path_endpoints h.surjective
      ⟨fun s => F s 0, GradedSubalgebra.continuous_eval_comp hF continuous_const⟩ 0 0
      (by rw [map_zero]; change 0 = F 0 0; rw [Suspension.apply_zero]; rfl)
      (by rw [map_zero]; change 0 = F 1 0; rw [Suspension.apply_one]; rfl)
    have hcont : Continuous fun s => MappingCone.of (ψ := π) (g s) (F s) (hg s).symm :=
      MappingCone.continuous_iff.2 ⟨g.continuous, hF⟩
    have hG₁ : MappingCone.of (ψ := π) (g 1) (F 1) (hg 1).symm = 0 :=
      MappingCone.ext hg₁ (Suspension.apply_one F)
    have hG₀ : MappingCone.of (ψ := π) (g 0) (F 0) (hg 0).symm = h.kernelInclusion 0 :=
      MappingCone.ext (hg₀.trans (map_zero ι).symm) (Suspension.apply_zero F)
    exact ⟨MappingCone.of 0 (Cone.of ⟨_, hcont⟩ hG₁) hG₀, Suspension.ext fun s => rfl⟩
  exact X := by
    constructor
    · intro hX
      set G := MappingCone.toCone h.kernelInclusion X with hGdef
      have hρ : ∀ s, MappingCone.toCone π (G s) = 0 := fun s => congrArg (fun F => F s) hX
      have hker : ∀ s, π (MappingCone.p π (G s)) = 0 := fun s => by
        rw [← MappingCone.toCone_apply_zero, hρ]; rfl
      choose k hk using fun s => h.exists_of_apply_eq_zero (hker s)
      have hcont : Continuous k := by
        rw [(ι.isometry h.injective).isEmbedding.isInducing.continuous_iff]
        exact ((MappingCone.p π).continuous.comp
          ((coneSubalgebra (MappingCone π)).continuous_coe G)).congr fun s => (hk s).symm
      have hk₁ : k 1 = 0 := h.injective <| by
        rw [hk, Cone.apply_one, map_zero, map_zero]
      have hke : ∀ s, h.kernelInclusion (k s) = G s := fun s =>
        MappingCone.ext (hk s) (hρ s).symm
      refine ⟨Cone.of ⟨k, hcont⟩ hk₁, MappingCone.ext ?_ (Cone.ext hke)⟩
      refine h.kernelInclusion_injective ?_
      exact (hke 0).trans (MappingCone.toCone_apply_zero X)
    · rintro ⟨f, rfl⟩
      rfl

end ShortExact

/-! #### The homotopy for the Puppe sequence -/

private lemma clamp_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right h1, max_eq_right h0]

private lemma clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : max 0 (min 1 x) = 1 := by
  rw [min_eq_left h, max_eq_right zero_le_one]

private lemma clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : max 0 (min 1 x) = 0 := by
  rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- `t ↦ min (t + r) 1`. -/
def shiftUp (r : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun t => Set.projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) + r),
    continuous_projIcc.comp (by fun_prop)⟩

/-- `t ↦ max (r - t) 0`. -/
def shiftDown (r : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun t => Set.projIcc (0 : ℝ) 1 zero_le_one ((r : ℝ) - t),
    continuous_projIcc.comp (by fun_prop)⟩

lemma coe_shiftUp (r t : unitInterval) :
    ((shiftUp r t : unitInterval) : ℝ) = max 0 (min 1 ((t : ℝ) + r)) :=
  Set.coe_projIcc (0 : ℝ) 1 zero_le_one _

lemma coe_shiftDown (r t : unitInterval) :
    ((shiftDown r t : unitInterval) : ℝ) = max 0 (min 1 ((r : ℝ) - t)) :=
  Set.coe_projIcc (0 : ℝ) 1 zero_le_one _

lemma continuous_shiftUp : Continuous fun q : unitInterval × unitInterval => shiftUp q.1 q.2 :=
  show Continuous fun q : unitInterval × unitInterval =>
    Set.projIcc (0 : ℝ) 1 zero_le_one ((q.2 : ℝ) + q.1) from continuous_projIcc.comp (by fun_prop)

lemma continuous_shiftDown :
    Continuous fun q : unitInterval × unitInterval => shiftDown q.1 q.2 :=
  show Continuous fun q : unitInterval × unitInterval =>
    Set.projIcc (0 : ℝ) 1 zero_le_one ((q.1 : ℝ) - q.2) from continuous_projIcc.comp (by fun_prop)

lemma shiftUp_one (r : unitInterval) : shiftUp r 1 = 1 := Subtype.ext <| by
  rw [coe_shiftUp, clamp_of_one_le]
  · rfl
  · change (1 : ℝ) ≤ 1 + r
    linarith [r.2.1]

lemma shiftUp_zero (r : unitInterval) : shiftUp r 0 = r := Subtype.ext <| by
  rw [coe_shiftUp, clamp_eq]
  · change (0 : ℝ) + r = r
    rw [zero_add]
  · change (0 : ℝ) ≤ 0 + r
    linarith [r.2.1]
  · change (0 : ℝ) + r ≤ 1
    linarith [r.2.2]

lemma shiftUp_zero_left (t : unitInterval) : shiftUp 0 t = t := Subtype.ext <| by
  rw [coe_shiftUp, clamp_eq]
  · change (t : ℝ) + 0 = t
    rw [add_zero]
  · change (0 : ℝ) ≤ t + 0
    linarith [t.2.1]
  · change (t : ℝ) + 0 ≤ 1
    linarith [t.2.2]

lemma shiftUp_one_left (t : unitInterval) : shiftUp 1 t = 1 := Subtype.ext <| by
  rw [coe_shiftUp, clamp_of_one_le]
  · rfl
  · change (1 : ℝ) ≤ t + 1
    linarith [t.2.1]

lemma shiftDown_one (r : unitInterval) : shiftDown r 1 = 0 := Subtype.ext <| by
  rw [coe_shiftDown, clamp_of_nonpos]
  · rfl
  · change (r : ℝ) - 1 ≤ 0
    linarith [r.2.2]

lemma shiftDown_zero (r : unitInterval) : shiftDown r 0 = r := Subtype.ext <| by
  rw [coe_shiftDown, clamp_eq]
  · change (r : ℝ) - 0 = r
    rw [sub_zero]
  · change (0 : ℝ) ≤ r - 0
    linarith [r.2.1]
  · change (r : ℝ) - 0 ≤ 1
    linarith [r.2.2]

lemma shiftDown_zero_left (t : unitInterval) : shiftDown 0 t = 0 := Subtype.ext <| by
  rw [coe_shiftDown, clamp_of_nonpos]
  · rfl
  · change (0 : ℝ) - t ≤ 0
    linarith [t.2.1]

lemma shiftDown_one_left (t : unitInterval) : shiftDown 1 t = σ t := Subtype.ext <| by
  rw [coe_shiftDown, clamp_eq]
  · rfl
  · change (0 : ℝ) ≤ 1 - t
    linarith [t.2.2]
  · change (1 : ℝ) - t ≤ 1
    linarith [t.2.1]

namespace Suspension

/-- Reparametrization `f ↦ f ∘ γ` from the suspension to the cone, for `γ 1 ∈ {0, 1}`. -/
def comapCone (γ : C(unitInterval, unitInterval)) (hγ : γ 1 = 0 ∨ γ 1 = 1) :
    Suspension A →⋆ᵍ Cone A :=
  (coneSubalgebra A).lift ((IntervalAlgebra.comap γ).comp (suspensionSubalgebra A).incl) fun f =>
    mem_coneSubalgebra.2 <| by
      change f (γ 1) = 0
      rcases hγ with h | h <;> rw [h] <;> simp

@[simp] lemma comapCone_apply (γ : C(unitInterval, unitInterval)) (hγ : γ 1 = 0 ∨ γ 1 = 1)
    (f : Suspension A) (t : unitInterval) : comapCone γ hγ f t = f (γ t) := rfl

variable (A) in
/-- The **flip** `Φ_A : SA → SA`, `(Φ_A f)(t) = f(1 - t)` (vault
`cone_and_suspension_algebras`, item 4). -/
def flip : Suspension A →⋆ᵍ Suspension A :=
  (suspensionSubalgebra A).lift
    ((IntervalAlgebra.comap ⟨σ, continuous_symm⟩).comp (suspensionSubalgebra A).incl) fun f =>
    mem_suspensionSubalgebra.2
      ⟨by change f (σ 0) = 0; rw [symm_zero, apply_one],
        by change f (σ 1) = 0; rw [symm_one, apply_zero]⟩

@[simp] lemma flip_apply (f : Suspension A) (t : unitInterval) : flip A f t = f (σ t) := rfl

/-- `Φ_A ∘ Φ_A = id`. -/
lemma flip_comp_flip : (flip A).comp (flip A) = GradedHom.id (Suspension A) :=
  GradedHom.ext fun f => Suspension.ext fun t => by simp

end Suspension

namespace MappingCone

variable (ψ : A →⋆ᵍ B)

/-- The `C_ψ`-component `g ↦ (g r, t ↦ ψ(g(max (r - t) 0)))` of the Puppe homotopy. -/
def puppeFst (r : unitInterval) : Suspension A →⋆ᵍ MappingCone ψ :=
  (mappingConeSubalgebra ψ).lift
    (((ev r).comp (suspensionSubalgebra A).incl).prod
      ((Cone.map ψ).comp (Suspension.comapCone (shiftDown r) (Or.inl (shiftDown_one r)))))
    fun g => mem_mappingConeSubalgebra.2 <| by
      change ψ (g (shiftDown r 0)) = ψ (g r)
      rw [shiftDown_zero]

/-- The Puppe homotopy `H_r : SA → C_{p_ψ}`,
`H_r(g) = ((g r, t ↦ ψ(g(max (r - t) 0))), t ↦ g(min (t + r) 1))` (vault
`mapping_cone_puppe_sequence_proof`, (iii)). -/
def puppeHom (r : unitInterval) : Suspension A →⋆ᵍ MappingCone (p ψ) :=
  (mappingConeSubalgebra (p ψ)).lift
    ((puppeFst ψ r).prod (Suspension.comapCone (shiftUp r) (Or.inr (shiftUp_one r))))
    fun g => mem_mappingConeSubalgebra.2 <| by
      change g (shiftUp r 0) = g r
      rw [shiftUp_zero]

/-- The Puppe homotopy `r ↦ H_r` from `j_p` to `e ∘ Sψ ∘ Φ_A`. -/
def puppeHomotopy :
    GradedHom.Homotopy (j (p ψ)) ((kernelInclusion (j ψ) (p ψ) (p_comp_j ψ)).comp
      ((Suspension.map ψ).comp (Suspension.flip A))) :=
  { toFun := puppeHom ψ
    continuous_apply := fun g => by
      have hg := (suspensionSubalgebra A).continuous_coe g
      refine continuous_iff.2 ⟨continuous_iff.2 ⟨hg, ?_⟩, ?_⟩
      · exact GradedSubalgebra.continuous_of_uncurry <|
          show Continuous fun q : unitInterval × unitInterval => ψ (g (shiftDown q.1 q.2)) from
            ψ.continuous.comp (hg.comp continuous_shiftDown)
      · exact GradedSubalgebra.continuous_of_uncurry <|
          show Continuous fun q : unitInterval × unitInterval => g (shiftUp q.1 q.2) from
            hg.comp continuous_shiftUp
    source := GradedHom.ext fun g => by
      refine MappingCone.ext (MappingCone.ext (Suspension.apply_zero g) (Cone.ext fun t => ?_))
        (Cone.ext fun t => ?_)
      · change ψ (g (shiftDown 0 t)) = 0
        rw [shiftDown_zero_left, Suspension.apply_zero, map_zero]
      · change g (shiftUp 0 t) = g t
        rw [shiftUp_zero_left]
    target := GradedHom.ext fun g => by
      refine MappingCone.ext (MappingCone.ext (Suspension.apply_one g) (Cone.ext fun t => ?_))
        (Cone.ext fun t => ?_)
      · change ψ (g (shiftDown 1 t)) = ψ (g (σ t))
        rw [shiftDown_one_left]
      · change g (shiftUp 1 t) = 0
        rw [shiftUp_one_left, Suspension.apply_one] }

/-- Vault `mapping_cone_puppe_sequence_proof`, (iii): `j_p` is homotopic to `e ∘ Sψ ∘ Φ_A`, where
`p = p_ψ` and `e : SB → C_p` is the kernel inclusion of `0 → SB → C_ψ → A → 0`. -/
theorem homotopic_j_p :
    (j (p ψ)).Homotopic ((kernelInclusion (j ψ) (p ψ) (p_comp_j ψ)).comp
      ((Suspension.map ψ).comp (Suspension.flip A))) :=
  ⟨puppeHomotopy ψ⟩

end MappingCone

end Algebra

/-! ### The exact sequences in K-theory -/

variable {J A B : Type u}
  [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J] [Grading J]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

namespace MappingCone

/-- Vault `mapping_cone_exactness`: `K(C_ψ) → K(A) → K(B)` is exact at `K(A)`. -/
theorem exact_map_p_map (ψ : A →⋆ᵍ B) : Function.Exact (K.map (p ψ)) (K.map ψ) :=
  Chase.exact_of_cylinder (K.map (p ψ)) (K.map ψ) (K.map (Cylinder.i ψ)) (K.map (Cylinder.q ψ))
    (K.map (Cylinder.r ψ)) (K.map (Cylinder.c ψ))
    (fun z => by
      rw [← K.map_comp_apply, K.map_eq_of_homotopic (Cylinder.homotopic_c_comp_r ψ), K.map_id]
      rfl)
    (fun y => by rw [← K.map_comp_apply, Cylinder.r_comp_c, K.map_id]; rfl)
    (fun z => by rw [← K.map_comp_apply, Cylinder.r_comp_i])
    (fun y => by rw [← K.map_comp_apply, Cylinder.q_comp_c])
    (K.half_exact (Cylinder.shortExact_i_q ψ))

/-- Vault `mapping_cone_puppe_sequence`, exactness at `K(C_ψ)`:
`K(SB) → K(C_ψ) → K(A)` is exact. -/
theorem exact_map_j_map_p (ψ : A →⋆ᵍ B) : Function.Exact (K.map (j ψ)) (K.map (p ψ)) :=
  K.half_exact (shortExact_j_p ψ)

end MappingCone

/-- Vault `mapping_cone_excision`: for a short exact sequence `0 → J → A → B → 0`, the kernel
inclusion `e : J → C_π`, `x ↦ (ι x, 0)`, induces a bijection `e_* : K(J) → K(C_π)`:
`ker e_* = (p_e)_*(K(C_e))` with `K(C_e) → K(S(CB)) = 0` and `K(CJ) = 0`, and
`e_*(K(J)) = ker (K(C_π) → K(CB)) = K(C_π)`. -/
theorem ShortExact.bijective_map_kernelInclusion {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B}
    (h : ShortExact ι π) : Function.Bijective (K.map h.kernelInclusion) :=
  Chase.bijective_of_excision (K.map h.kernelInclusion) (K.map (MappingCone.p h.kernelInclusion))
    (MappingCone.exact_map_p_map h.kernelInclusion) (K.map h.excisionSigma)
    (fun _ => K.eq_zero_of_contractible Cone.contractible.suspension _) (K.map h.excisionK)
    (K.half_exact h.shortExact_excision) (K.eq_zero_of_contractible Cone.contractible)
    _ (K.half_exact h.shortExact_kernelInclusion_toCone)
    (fun _ => K.eq_zero_of_contractible Cone.contractible _)

namespace MappingCone

/-- Vault `mapping_cone_puppe_sequence`, exactness at `K(SB)`:
`K(SA) → K(SB) → K(C_ψ)` is exact. With the short exact sequence `0 → SB → C_ψ → A → 0` and its
kernel inclusion `e : SB → C_p`: `j_ψ = p_p ∘ e` and `(j_p)_* = e_* ∘ (Sψ)_* ∘ (Φ_A)_*`. -/
theorem exact_map_suspension_map_j (ψ : A →⋆ᵍ B) :
    Function.Exact (K.map (Suspension.map ψ)) (K.map (j ψ)) :=
  Chase.exact_of_puppe (K.map (Suspension.map ψ)) (K.map (j ψ))
    (K.map (shortExact_j_p ψ).kernelInclusion)
    (shortExact_j_p ψ).bijective_map_kernelInclusion.1 (K.map (j (p ψ))) (K.map (p (p ψ)))
    (exact_map_j_map_p (p ψ)) (fun y => by rw [← K.map_comp_apply]; rfl)
    (K.map (Suspension.flip A))
    (fun w => by
      rw [K.map_eq_of_homotopic (homotopic_j_p ψ), K.map_comp_apply, K.map_comp_apply]
      rfl)
    (fun w => by rw [← K.map_comp_apply, Suspension.flip_comp_flip, K.map_id]; rfl)

end MappingCone

end IndexTheory.KTheory

end
