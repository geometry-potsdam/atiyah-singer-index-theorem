/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.GradedAlgebra
public import IndexTheory.HilbertModules.Operators
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

/-!
# Multipliers of ideals

The canonical map of a C⋆-algebra into the multiplier algebra of a closed ideal, and the extension
of a nondegenerate ⋆-homomorphism from an ideal `E ⊆ U` to `U`. This ungraded material is used for
the associativity of the maximal graded tensor product (vault
`maximal_graded_tensor_product_associativity_proof`, "extending the two factors of a represented
block").

* `MultiplierExt.Mult N`: the multiplier algebra of `N`, realised as the adjointable maps of `N`.
* `MultiplierExt.ofIdeal`: the map `P → Mult N` for a closed ideal `N` of `P`.
* `MultiplierExt.extHom`: the extension of a nondegenerate `π : E → P` to `U → Mult N`.
-/

noncomputable section

namespace IndexTheory

namespace MultiplierExt

open Filter

open scoped Topology

set_option linter.unusedSectionVars false

section General

open HilbertModules

/-- The multiplier algebra of a C⋆-algebra `N`, realised as the adjointable operators on the
Hilbert module `N_N` (with the spectral order on `N` fixed once and for all). -/
def Mult (N : Type*) [NonUnitalCStarAlgebra N] : Type _ :=
  letI := CStarAlgebra.spectralOrder N
  letI := CStarAlgebra.spectralOrderedRing N
  𝓛[N](N)

namespace Mult

variable {N : Type*} [NonUnitalCStarAlgebra N]

noncomputable instance : CStarAlgebra (Mult N) :=
  letI := CStarAlgebra.spectralOrder N
  letI := CStarAlgebra.spectralOrderedRing N
  inferInstanceAs (CStarAlgebra 𝓛[N](N))

/-- The multiplier with left action `L` and adjoint `L'`. -/
def mk (L L' : N → N) (h : ∀ x y, star (L x) * y = star x * L' y) : Mult N :=
  letI := CStarAlgebra.spectralOrder N
  letI := CStarAlgebra.spectralOrderedRing N
  (⟨L, L', h⟩ : 𝓛[N](N))

/-- The left action of a multiplier on `N`. -/
def app (m : Mult N) (x : N) : N :=
  letI := CStarAlgebra.spectralOrder N
  letI := CStarAlgebra.spectralOrderedRing N
  (show 𝓛[N](N) from m) x

lemma app_mk (L L' : N → N) (h : ∀ x y, star (L x) * y = star x * L' y) (x : N) :
    (mk L L' h).app x = L x := rfl

lemma ext {m m' : Mult N} (h : ∀ x, m.app x = m'.app x) : m = m' :=
  let _ := CStarAlgebra.spectralOrder N
  let _ := CStarAlgebra.spectralOrderedRing N
  Adjointable.ext (A := N) (E := N) (F := N) h

lemma one_app (x : N) : (1 : Mult N).app x = x := rfl

lemma zero_app (x : N) : (0 : Mult N).app x = 0 := rfl

lemma mul_app (m m' : Mult N) (x : N) : (m * m').app x = m.app (m'.app x) := rfl

lemma add_app (m m' : Mult N) (x : N) : (m + m').app x = m.app x + m'.app x := rfl

lemma smul_app (c : ℂ) (m : Mult N) (x : N) : (c • m).app x = c • m.app x := rfl

lemma neg_app (m : Mult N) (x : N) : (-m).app x = -m.app x := rfl

lemma algebraMap_app (c : ℂ) (x : N) : (algebraMap ℂ (Mult N) c).app x = c • x := by
  rw [Algebra.algebraMap_eq_smul_one, smul_app, one_app]

lemma star_mk_app (L L' : N → N) (h : ∀ x y, star (L x) * y = star x * L' y) (x : N) :
    (star (mk L L' h)).app x = L' x := rfl

/-- The canonical embedding `N → 𝓜(N)` by left multiplication. -/
def coeHom : N →⋆ₙₐ[ℂ] Mult N where
  toFun a := mk (fun x => a * x) (fun x => star a * x) fun x y => by rw [star_mul, mul_assoc]
  map_smul' c a := ext fun x => smul_mul_assoc c a x
  map_zero' := ext fun x => zero_mul x
  map_add' a b := ext fun x => add_mul a b x
  map_mul' a b := ext fun x => mul_assoc a b x
  map_star' a := ext fun x => rfl

lemma coeHom_app (a x : N) : (coeHom a).app x = a * x := rfl

lemma coeHom_injective : Function.Injective (coeHom (N := N)) := by
  intro a b h
  have h1 : ∀ c, a * c = b * c := fun c => congrArg (fun m : Mult N => m.app c) h
  have h2 : (a - b) * star (a - b) = 0 := by rw [sub_mul, h1, sub_self]
  exact sub_eq_zero.mp (mul_star_self_eq_zero.mp h2)

lemma isClosed_range_coeHom : IsClosed (Set.range (coeHom (N := N))) :=
  (NonUnitalStarAlgHom.isometry _ coeHom_injective).isClosedEmbedding.isClosed_range

end Mult

/-- Factor a ⋆-homomorphism `F` through an injective ⋆-homomorphism `ι` whose range contains the
range of `F`. -/
def factor {M N D : Type*} [NonUnitalCStarAlgebra M] [NonUnitalCStarAlgebra N]
    [NonUnitalCStarAlgebra D] (ι : N →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι) (F : M →⋆ₙₐ[ℂ] D)
    (h : ∀ z, ∃ n, ι n = F z) : M →⋆ₙₐ[ℂ] N where
  toFun z := (h z).choose
  map_smul' c z := hι (by
    rw [(h (c • z)).choose_spec, map_smul, MonoidHom.id_apply, map_smul, (h z).choose_spec])
  map_zero' := hι (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' x y := hι (by
    rw [(h (x + y)).choose_spec, map_add, map_add, (h x).choose_spec, (h y).choose_spec])
  map_mul' x y := hι (by
    rw [(h (x * y)).choose_spec, map_mul, map_mul, (h x).choose_spec, (h y).choose_spec])
  map_star' x := hι (by
    rw [(h (star x)).choose_spec, map_star, map_star, (h x).choose_spec])

lemma factor_spec {M N D : Type*} [NonUnitalCStarAlgebra M] [NonUnitalCStarAlgebra N]
    [NonUnitalCStarAlgebra D] (ι : N →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι) (F : M →⋆ₙₐ[ℂ] D)
    (h : ∀ z, ∃ n, ι n = F z) (z : M) : ι (factor ι hι F h z) = F z :=
  (h z).choose_spec

/-- An approximate unit, as a bare filter (no order structure in the statement). -/
lemma exists_approxUnit (E : Type*) [NonUnitalCStarAlgebra E] :
    ∃ l : Filter E, l.NeBot ∧ (∀ e, Tendsto (fun q => q * e) l (𝓝 e)) ∧ ∀ᶠ q in l, ‖q‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder E
  let _ := CStarAlgebra.spectralOrderedRing E
  have hl := CStarAlgebra.increasingApproximateUnit (A := E)
  exact ⟨_, hl.neBot, hl.tendsto_mul_right, hl.eventually_norm⟩

/-- A chosen approximate unit of a C⋆-algebra. -/
def approxFilter (E : Type*) [NonUnitalCStarAlgebra E] : Filter E := (exists_approxUnit E).choose

instance (E : Type*) [NonUnitalCStarAlgebra E] : (approxFilter E).NeBot :=
  (exists_approxUnit E).choose_spec.1

lemma tendsto_approxFilter_mul {E : Type*} [NonUnitalCStarAlgebra E] (e : E) :
    Tendsto (fun q => q * e) (approxFilter E) (𝓝 e) :=
  (exists_approxUnit E).choose_spec.2.1 e

lemma eventually_norm_approxFilter (E : Type*) [NonUnitalCStarAlgebra E] :
    ∀ᶠ q in approxFilter E, ‖q‖ ≤ 1 :=
  (exists_approxUnit E).choose_spec.2.2

end General

section Ideal

variable {P : Type*} [CStarAlgebra P] (N : NonUnitalStarSubalgebra ℂ P) [IsClosed (N : Set P)]
  (hN : ∀ p n : P, n ∈ N → p * n ∈ N)

include hN in
lemma mul_mem_of_left {n : P} (hn : n ∈ N) (p : P) : n * p ∈ N := by
  have h := star_mem (hN (star p) (star n) (star_mem hn))
  rwa [star_mul, star_star, star_star] at h

/-- Left multiplication by `p` on an ideal `N`. -/
def mulLeftCLM (p : P) : N →L[ℂ] N :=
  LinearMap.mkContinuous
    { toFun := fun n => ⟨p * n, hN p n n.2⟩
      map_add' := fun x y => Subtype.ext (mul_add p (x : P) y)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c p (x : P)) } ‖p‖
    fun n => norm_mul_le p (n : P)

@[simp] lemma coe_mulLeftCLM (p : P) (n : N) : ((mulLeftCLM N hN p n : N) : P) = p * n := rfl

/-- The canonical map of `P` into the multiplier algebra of a closed ideal `N`. -/
def ofIdeal : P →⋆ₐ[ℂ] Mult N where
  toFun p := Mult.mk (mulLeftCLM N hN p) (mulLeftCLM N hN (star p)) fun x y => Subtype.ext (by
    change star (p * (x : P)) * (y : P) = star (x : P) * (star p * (y : P))
    rw [star_mul, mul_assoc])
  map_one' := Mult.ext fun n => Subtype.ext (one_mul _)
  map_mul' p q := Mult.ext fun n => Subtype.ext (mul_assoc _ _ _)
  map_zero' := Mult.ext fun n => Subtype.ext (zero_mul _)
  map_add' p q := Mult.ext fun n => Subtype.ext (add_mul _ _ _)
  commutes' c := Mult.ext fun n => Subtype.ext (by
    rw [Mult.algebraMap_app]
    change algebraMap ℂ P c * (n : P) = c • (n : P)
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul])
  map_star' p := Mult.ext fun n => rfl

lemma ofIdeal_app (p : P) (n : N) : (ofIdeal N hN p).app n = mulLeftCLM N hN p n := rfl

lemma ofIdeal_coe (n : N) : ofIdeal N hN (n : P) = Mult.coeHom n :=
  Mult.ext fun _ => rfl

end Ideal

section Extension

variable {U P : Type*} [CStarAlgebra U] [CStarAlgebra P]
  {E : NonUnitalStarSubalgebra ℂ U} [IsClosed (E : Set U)]
  {N : NonUnitalStarSubalgebra ℂ P} [IsClosed (N : Set P)]
  (π : E →⋆ₙₐ[ℂ] P)
  (hE : ∀ u e : U, e ∈ E → u * e ∈ E)
  (hN : ∀ p n : P, n ∈ N → p * n ∈ N)
  (hdense : Dense (Submodule.span ℂ {y : N | ∃ (e : E) (n : N), (y : P) = π e * n} : Set N))

/-- The action `u · e` of `U` on its ideal `E`. -/
def smulE (u : U) (e : E) : E := ⟨u * e, hE u e e.2⟩

@[simp] lemma coe_smulE (u : U) (e : E) : ((smulE hE u e : E) : U) = u * e := rfl

lemma continuous_pi : Continuous π := NonUnitalStarAlgHom.continuous_of_cstar π

/-- The approximants `π(u q) y` of `u · y`. -/
def approxMul (u : U) (y : P) (q : E) : P := π (smulE hE u q) * y

lemma approxMul_add (u : U) (y y' : P) (q : E) :
    approxMul π hE u (y + y') q = approxMul π hE u y q + approxMul π hE u y' q := mul_add _ _ _

lemma approxMul_sub (u : U) (y y' : P) (q : E) :
    approxMul π hE u (y - y') q = approxMul π hE u y q - approxMul π hE u y' q := mul_sub _ _ _

lemma approxMul_smul (u : U) (c : ℂ) (y : P) (q : E) :
    approxMul π hE u (c • y) q = c • approxMul π hE u y q := mul_smul_comm _ _ _

lemma tendsto_approxMul_gen (u : U) (e : E) (n : P) :
    Tendsto (approxMul π hE u (π e * n)) (approxFilter E) (𝓝 (π (smulE hE u e) * n)) := by
  have hc : Continuous fun e' : E => π (smulE hE u e') * n :=
    ((continuous_pi π).comp
      ((continuous_const.mul continuous_subtypeVal).subtype_mk _)).mul continuous_const
  refine ((hc.tendsto e).comp (tendsto_approxFilter_mul e)).congr fun q => ?_
  change π (smulE hE u (q * e)) * n = π (smulE hE u q) * (π e * n)
  rw [← mul_assoc, ← map_mul]
  exact congrArg (fun t => π t * n) (Subtype.ext (mul_assoc u (q : U) e).symm)

lemma norm_approxMul_le (u : U) (y : P) {q : E} (hq : ‖q‖ ≤ 1) :
    ‖approxMul π hE u y q‖ ≤ ‖u‖ * ‖y‖ := by
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
  calc ‖(smulE hE u q : E)‖ = ‖u * (q : U)‖ := rfl
    _ ≤ ‖u‖ * ‖(q : U)‖ := norm_mul_le _ _
    _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ = ‖u‖ := mul_one _

include hdense in
/-- Closed linear conditions on `N` can be checked on the products `π(e) n`. -/
lemma dense_induction {p : N → Prop} (hcl : IsClosed {y | p y})
    (hgen : ∀ (y : N) (e : E) (n : N), (y : P) = π e * n → p y) (hzero : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : ℂ) x, p x → p (c • x)) (y : N) : p y := by
  refine hdense.induction (P := p) (fun y hy => ?_) hcl y
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨e, n, h⟩ := hy; exact hgen y e n h
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

include hdense in
lemma clm_ext {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {f g : N →L[ℂ] X}
    (h : ∀ (y : N) (e : E) (n : N), (y : P) = π e * n → f y = g y) : f = g :=
  ContinuousLinearMap.ext fun y =>
    dense_induction π hdense (p := fun y => f y = g y) (isClosed_eq f.continuous g.continuous) h
      (by rw [map_zero, map_zero]) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
      (fun c x hx => by rw [map_smul, map_smul, hx]) y

include hdense in
lemma exists_tendsto_approxMul (u : U) (y : N) :
    ∃ w : P, Tendsto (approxMul π hE u (y : P)) (approxFilter E) (𝓝 w) := by
  refine dense_induction π hdense
    (p := fun y : N => ∃ w : P, Tendsto (approxMul π hE u (y : P)) (approxFilter E) (𝓝 w))
    ?_ ?_ ?_ ?_ ?_ y
  · refine isClosed_of_closure_subset fun y hy => ?_
    have hcau : Cauchy (map (approxMul π hE u (y : P)) (approxFilter E)) := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
      have hM : 0 < ‖u‖ + 1 := by positivity
      obtain ⟨y₀, ⟨w, hw⟩, hyy₀⟩ :=
        Metric.mem_closure_iff.mp hy (ε / (3 * (‖u‖ + 1))) (by positivity)
      obtain ⟨t, ht, htε⟩ := (Metric.cauchy_iff.mp hw.cauchy_map).2 (ε / 3) (by positivity)
      have h1 : ∀ q : E, ‖q‖ ≤ 1 →
          dist (approxMul π hE u (y : P) q) (approxMul π hE u (y₀ : P) q) ≤ ε / 3 := by
        intro q hq
        rw [dist_eq_norm, ← approxMul_sub]
        refine (norm_approxMul_le π hE u _ hq).trans ?_
        have h2 : ‖(y : P) - y₀‖ ≤ ε / (3 * (‖u‖ + 1)) := by
          have h3 := hyy₀.le
          rwa [Subtype.dist_eq, dist_eq_norm] at h3
        calc ‖u‖ * ‖(y : P) - y₀‖ ≤ (‖u‖ + 1) * (ε / (3 * (‖u‖ + 1))) :=
              mul_le_mul (by linarith) h2 (norm_nonneg _) hM.le
          _ = ε / 3 := by field_simp
      refine ⟨approxMul π hE u (y : P) '' (approxMul π hE u (y₀ : P) ⁻¹' t ∩ {q | ‖q‖ ≤ 1}),
        image_mem_map (inter_mem ht (eventually_norm_approxFilter E)), ?_⟩
      rintro _ ⟨q, ⟨hq, hq1⟩, rfl⟩ _ ⟨q', ⟨hq', hq1'⟩, rfl⟩
      calc dist (approxMul π hE u (y : P) q) (approxMul π hE u (y : P) q')
          ≤ dist (approxMul π hE u (y : P) q) (approxMul π hE u (y₀ : P) q) +
              dist (approxMul π hE u (y₀ : P) q) (approxMul π hE u (y₀ : P) q') +
              dist (approxMul π hE u (y₀ : P) q') (approxMul π hE u (y : P) q') :=
            dist_triangle4 _ _ _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by
            have ha := h1 q hq1
            have hb := htε _ hq _ hq'
            have hc := h1 q' hq1'
            rw [dist_comm] at hc
            linarith
        _ = ε := by ring
    exact CompleteSpace.complete hcau
  · intro y e n hy
    exact ⟨_, hy ▸ tendsto_approxMul_gen π hE u e n⟩
  · refine ⟨0, ?_⟩
    have h : approxMul π hE u ((0 : N) : P) = fun _ => 0 := funext fun q => mul_zero _
    rw [h]
    exact tendsto_const_nhds
  · rintro x y ⟨w, hw⟩ ⟨w', hw'⟩
    refine ⟨w + w', (hw.add hw').congr fun q => ?_⟩
    exact (approxMul_add π hE u (x : P) y q).symm
  · rintro c x ⟨w, hw⟩
    refine ⟨c • w, (hw.const_smul c).congr fun q => ?_⟩
    exact (approxMul_smul π hE u c (x : P) q).symm

/-- The limit `u · y = lim π(u q) y`. -/
def extFun (u : U) (y : N) : P := (exists_tendsto_approxMul π hE hdense u y).choose

lemma tendsto_extFun (u : U) (y : N) :
    Tendsto (approxMul π hE u (y : P)) (approxFilter E) (𝓝 (extFun π hE hdense u y)) :=
  (exists_tendsto_approxMul π hE hdense u y).choose_spec

include hN in
lemma extFun_mem (u : U) (y : N) : extFun π hE hdense u y ∈ N :=
  IsClosed.mem_of_tendsto (inferInstanceAs (IsClosed (N : Set P))) (tendsto_extFun π hE hdense u y)
    (Eventually.of_forall fun _ => hN _ _ y.2)

lemma norm_extFun_le (u : U) (y : N) : ‖extFun π hE hdense u y‖ ≤ ‖u‖ * ‖y‖ :=
  le_of_tendsto (tendsto_extFun π hE hdense u y).norm
    ((eventually_norm_approxFilter E).mono fun _ hq => norm_approxMul_le π hE u _ hq)

/-- The left multiplier `y ↦ u · y` of `N` defined by `u ∈ U`. -/
def extCLM (u : U) : N →L[ℂ] N :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨extFun π hE hdense u y, extFun_mem π hE hN hdense u y⟩
      map_add' := fun x y => Subtype.ext (tendsto_nhds_unique
        (tendsto_extFun π hE hdense u (x + y))
        (((tendsto_extFun π hE hdense u x).add (tendsto_extFun π hE hdense u y)).congr fun q =>
          (approxMul_add π hE u (x : P) y q).symm))
      map_smul' := fun c x => Subtype.ext (tendsto_nhds_unique
        (tendsto_extFun π hE hdense u (c • x))
        (((tendsto_extFun π hE hdense u x).const_smul c).congr fun q =>
          (approxMul_smul π hE u c (x : P) q).symm)) } ‖u‖
    fun y => norm_extFun_le π hE hdense u y

lemma extCLM_apply_gen (u : U) (y : N) (e : E) (n : P) (hy : (y : P) = π e * n) :
    ((extCLM π hE hN hdense u y : N) : P) = π (smulE hE u e) * n :=
  tendsto_nhds_unique (tendsto_extFun π hE hdense u y) (hy ▸ tendsto_approxMul_gen π hE u e n)

lemma extCLM_add (u v : U) :
    extCLM π hE hN hdense (u + v) = extCLM π hE hN hdense u + extCLM π hE hN hdense v :=
  clm_ext π hdense fun y e n hy => Subtype.ext (by
    change ((extCLM π hE hN hdense (u + v) y : N) : P) =
      ((extCLM π hE hN hdense u y : N) : P) + ((extCLM π hE hN hdense v y : N) : P)
    rw [extCLM_apply_gen π hE hN hdense _ y e n hy, extCLM_apply_gen π hE hN hdense _ y e n hy,
      extCLM_apply_gen π hE hN hdense _ y e n hy, ← add_mul, ← map_add]
    exact congrArg (fun t => π t * (n : P)) (Subtype.ext (add_mul u v (e : U))))

lemma extCLM_smul (c : ℂ) (u : U) :
    extCLM π hE hN hdense (c • u) = c • extCLM π hE hN hdense u :=
  clm_ext π hdense fun y e n hy => Subtype.ext (by
    change ((extCLM π hE hN hdense (c • u) y : N) : P) =
      c • ((extCLM π hE hN hdense u y : N) : P)
    rw [extCLM_apply_gen π hE hN hdense _ y e n hy, extCLM_apply_gen π hE hN hdense _ y e n hy,
      ← smul_mul_assoc, ← map_smul]
    exact congrArg (fun t => π t * (n : P)) (Subtype.ext (smul_mul_assoc c u (e : U))))

lemma extCLM_zero : extCLM π hE hN hdense 0 = 0 := by
  have h := extCLM_smul π hE hN hdense 0 0
  rwa [zero_smul, zero_smul] at h

lemma extCLM_one : extCLM π hE hN hdense 1 = 1 :=
  clm_ext π hdense fun y e n hy => Subtype.ext (by
    change ((extCLM π hE hN hdense 1 y : N) : P) = (y : P)
    rw [extCLM_apply_gen π hE hN hdense _ y e n hy, hy]
    exact congrArg (fun t => π t * (n : P)) (Subtype.ext (one_mul (e : U))))

lemma extCLM_mul (u v : U) :
    extCLM π hE hN hdense (u * v) = extCLM π hE hN hdense u * extCLM π hE hN hdense v :=
  clm_ext π hdense fun y e n hy => Subtype.ext (by
    change ((extCLM π hE hN hdense (u * v) y : N) : P) =
      ((extCLM π hE hN hdense u (extCLM π hE hN hdense v y) : N) : P)
    rw [extCLM_apply_gen π hE hN hdense u _ (smulE hE v e) n
        (extCLM_apply_gen π hE hN hdense v y e n hy),
      extCLM_apply_gen π hE hN hdense _ y e n hy]
    exact congrArg (fun t => π t * (n : P)) (Subtype.ext (mul_assoc u v (e : U))))

lemma star_gen_mul_gen (a b : E) (n n' : P) :
    star (π a * n) * (π b * n') = star n * (π (star a * b) * n') := by
  rw [star_mul, mul_assoc, ← mul_assoc (star (π a)), ← map_star, ← map_mul]

/-- The adjoint relation `(u · x)⋆ y = x⋆ (u⋆ · y)`. -/
lemma star_extCLM_mul (u : U) (x y : N) :
    star ((extCLM π hE hN hdense u x : N) : P) * (y : P) =
      star (x : P) * ((extCLM π hE hN hdense (star u) y : N) : P) := by
  have hcont : ∀ (v : U), Continuous fun x : N => ((extCLM π hE hN hdense v x : N) : P) :=
    fun v => continuous_subtypeVal.comp (extCLM π hE hN hdense v).continuous
  have hgen : ∀ (y : N) (e' : E) (n' : N), (y : P) = π e' * n' → ∀ x : N,
      star ((extCLM π hE hN hdense u x : N) : P) * (y : P) =
        star (x : P) * ((extCLM π hE hN hdense (star u) y : N) : P) := by
    intro y e' n' hy x
    refine dense_induction π hdense (p := fun x : N =>
      star ((extCLM π hE hN hdense u x : N) : P) * (y : P) =
        star (x : P) * ((extCLM π hE hN hdense (star u) y : N) : P)) ?_ ?_ ?_ ?_ ?_ x
    · exact isClosed_eq ((continuous_star.comp (hcont u)).mul continuous_const)
        ((continuous_star.comp continuous_subtypeVal).mul continuous_const)
    · intro x e n hx
      rw [extCLM_apply_gen π hE hN hdense u x e n hx,
        extCLM_apply_gen π hE hN hdense (star u) y e' n' hy, hy, hx, star_gen_mul_gen,
        star_gen_mul_gen]
      refine congrArg (fun t => star (n : P) * (π t * (n' : P))) (Subtype.ext ?_)
      change star (u * (e : U)) * (e' : U) = star (e : U) * (star u * (e' : U))
      rw [star_mul, mul_assoc]
    · rw [map_zero]
      change star (0 : P) * (y : P) = star (0 : P) * _
      rw [star_zero, zero_mul, zero_mul]
    · intro x x' hx hx'
      rw [map_add]
      change star (((extCLM π hE hN hdense u x : N) : P) + ((extCLM π hE hN hdense u x' : N) : P))
        * (y : P) = star ((x : P) + (x' : P)) * _
      rw [star_add, add_mul, hx, hx', star_add, add_mul]
    · intro c x hx
      rw [map_smul]
      change star (c • ((extCLM π hE hN hdense u x : N) : P)) * (y : P) = star (c • (x : P)) * _
      rw [star_smul, smul_mul_assoc, hx, star_smul, smul_mul_assoc]
  refine dense_induction π hdense (p := fun y : N =>
    star ((extCLM π hE hN hdense u x : N) : P) * (y : P) =
      star (x : P) * ((extCLM π hE hN hdense (star u) y : N) : P)) ?_
    (fun y e' n' hy => hgen y e' n' hy x) ?_ ?_ ?_ y
  · exact isClosed_eq (continuous_const.mul continuous_subtypeVal)
      (continuous_const.mul (hcont (star u)))
  · rw [map_zero]
    change _ * (0 : P) = _ * (0 : P)
    rw [mul_zero, mul_zero]
  · intro y y' hy hy'
    rw [map_add]
    change _ * ((y : P) + (y' : P)) = _ * (((extCLM π hE hN hdense (star u) y : N) : P) +
      ((extCLM π hE hN hdense (star u) y' : N) : P))
    rw [mul_add, hy, hy', mul_add]
  · intro c y hy
    rw [map_smul]
    change _ * (c • (y : P)) = _ * (c • ((extCLM π hE hN hdense (star u) y : N) : P))
    rw [mul_smul_comm, hy, mul_smul_comm]

/-- The extension of a nondegenerate ⋆-homomorphism `π : E → P` on an ideal `E ⊆ U`, with
`π(E) N` dense in the ideal `N ⊆ P`, to a unital ⋆-homomorphism `U → 𝓜(N)`:
`u · (π(e) n) = π(u e) n`. -/
def extHom : U →⋆ₐ[ℂ] Mult N where
  toFun u := Mult.mk (extCLM π hE hN hdense u) (extCLM π hE hN hdense (star u)) fun x y =>
    Subtype.ext (star_extCLM_mul π hE hN hdense u x y)
  map_one' := Mult.ext fun y => DFunLike.congr_fun (extCLM_one π hE hN hdense) y
  map_mul' u v := Mult.ext fun y => DFunLike.congr_fun (extCLM_mul π hE hN hdense u v) y
  map_zero' := Mult.ext fun y => DFunLike.congr_fun (extCLM_zero π hE hN hdense) y
  map_add' u v := Mult.ext fun y => DFunLike.congr_fun (extCLM_add π hE hN hdense u v) y
  commutes' c := Mult.ext fun y => by
    rw [Mult.algebraMap_app, Algebra.algebraMap_eq_smul_one, Mult.app_mk, extCLM_smul, extCLM_one]
    rfl
  map_star' u := Mult.ext fun y => rfl

lemma extHom_app (u : U) (y : N) :
    (extHom π hE hN hdense u).app y = extCLM π hE hN hdense u y := rfl

/-- On the ideal `E`, the extension is `π` followed by the canonical map `P → 𝓜(N)`. -/
lemma extHom_coe (e : E) : extHom π hE hN hdense (e : U) = ofIdeal N hN (π e) :=
  Mult.ext fun y => DFunLike.congr_fun (clm_ext π hdense
    (f := extCLM π hE hN hdense (e : U)) (g := mulLeftCLM N hN (π e))
    fun y e' n hy => Subtype.ext (by
      change ((extCLM π hE hN hdense (e : U) y : N) : P) = π e * (y : P)
      rw [extCLM_apply_gen π hE hN hdense _ y e' n hy, hy, ← mul_assoc, ← map_mul]
      rfl)) y

/-- Commutation of the extension with multiplication by an element `p ∈ P` that commutes with
`π(E)` up to a twist `σ`. -/
lemma extHom_mul_ofIdeal (p : P) (σ : E → E) (u u' : U) (h1 : ∀ e, p * π e = π (σ e) * p)
    (h2 : ∀ e, smulE hE u' (σ e) = σ (smulE hE u e)) :
    extHom π hE hN hdense u' * ofIdeal N hN p = ofIdeal N hN p * extHom π hE hN hdense u :=
  Mult.ext fun y => DFunLike.congr_fun (clm_ext π hdense
    (f := (extCLM π hE hN hdense u').comp (mulLeftCLM N hN p))
    (g := (mulLeftCLM N hN p).comp (extCLM π hE hN hdense u))
    fun y e n hy => Subtype.ext (by
      change ((extCLM π hE hN hdense u' (mulLeftCLM N hN p y) : N) : P) =
        p * ((extCLM π hE hN hdense u y : N) : P)
      have hy' : ((mulLeftCLM N hN p y : N) : P) = π (σ e) * (p * (n : P)) := by
        rw [coe_mulLeftCLM, hy, ← mul_assoc, h1, mul_assoc]
      rw [extCLM_apply_gen π hE hN hdense u' _ (σ e) _ hy',
        extCLM_apply_gen π hE hN hdense u y e n hy, h2, ← mul_assoc, ← mul_assoc, h1])) y

end Extension

end MultiplierExt

end IndexTheory

end
