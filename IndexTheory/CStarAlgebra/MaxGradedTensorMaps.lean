/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.MaxGradedTensor
public import IndexTheory.CStarAlgebra.ClosedStarIdeal
public import IndexTheory.CStarAlgebra.GradedSubalgebra
public import IndexTheory.HilbertModules.Operators
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

/-!
# Maps and symmetries of maximal graded tensor products

Vault: `statements/maximal_graded_tensor_product_maps.md`,
`definitions/graded_tensor_product_maps.md`,
`statements/maximal_graded_tensor_product_associativity.md`.

## Design

* The maps of the vault are *existence-and-uniqueness assertions*; `hom_ext` (two graded
  ⋆-homomorphisms agreeing on elementary tensors are equal) gives the uniqueness. The tensor
  product of maps `map` and the graded flip `comm` are defined by the universal property. The
  maps `lid`, `rid`, `assoc`, `leftComm` are `Classical.choose` of an existence theorem
  `exists_foo` carrying the characterizing formula; the witnesses are constructed in the proofs
  (`lidHom`, `assocHom`, `leftCommHom`).
* **Signs without homogeneity.** A Koszul sign `(-1)^{∂a ∂b}` is written with the even and odd
  parts `a₀ = Grading.evenPart a`, `a₁ = Grading.oddPart a`: for instance the graded flip is
  `σ(a ⊗̂ b) = b₀ ⊗̂ a + b₁ ⊗̂ ε(a)`. For homogeneous `a, b` this is `(-1)^{∂a ∂b} b ⊗̂ a`, and the
  formula holds for all `a, b`.
* **Binary products only.** The vault also uses simultaneous completions `T(A₁, …, Aₙ)`. Lean has
  the binary product `A ⊗̂ B` only, so the associativity statements identify the *nested* binary
  products directly: `assoc : (A ⊗̂ B) ⊗̂ C ≅ A ⊗̂ (B ⊗̂ C)` is the vault's `R⁻¹ ∘ L`, and
  `leftComm : A ⊗̂ (B ⊗̂ C) ≅ B ⊗̂ (A ⊗̂ C)` is the vault's `G_{A,B,C}`. The insertion maps of
  `maximal_graded_tensor_product_maps`, part 3, are `map` followed by `assoc`.
* **Isomorphisms** are stated as a graded ⋆-homomorphism together with `Function.Bijective`.
* `ℂ` is trivially graded (`instGradingComplex`).

## Universes

`A ⊗̂ B` lives in `Type (max uA uB)` and has no further universe parameter; its universal property
holds for targets in every universe (see `CStarAlgebra/MaxGradedTensor.lean`). Hence tensor
products are legitimate targets of `lift`: `map` and the flip `comm` are defined by `lift` into
the ambient algebra of the target, and nested products need no special care.

**Status.** All statements are proved. The associativity isomorphism is constructed by letting
`(A ⊗̂ B) ⊗̂ C` act on `A ⊗̂ (B ⊗̂ C)` by multipliers: `T(Ã, T(B̃, C̃))` acts on its ideal
`A ⊗̂ (B ⊗̂ C)` (`multLift`), and composing with the unital reassociation
`T(T(Ã, B̃), C̃) → T(Ã, T(B̃, C̃))` (`unitalAssoc`) gives a map into the multiplier algebra with
values in the ideal (`assocHom`). Its inverse is `rev ∘ assoc ∘ rev` with `rev` a composite of
flips.
-/

noncomputable section

namespace IndexTheory

/-! ### The inclusion of a graded ideal -/

namespace ClosedStarIdeal

variable {A : Type*} [NonUnitalCStarAlgebra A] [HilbertModules.Grading A] (I : ClosedStarIdeal A)
  [I.GradingInvariant]

open HilbertModules in
/-- The inclusion `I → A` of a grading-invariant closed ⋆-ideal, as a graded ⋆-homomorphism. -/
def incl : I →⋆ᵍ A where
  toFun x := (x : A)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_grading' _ := rfl

@[simp] lemma incl_apply (x : I) : I.incl x = (x : A) := rfl

lemma incl_injective : Function.Injective I.incl := Subtype.val_injective

variable {C : Type*} [NonUnitalCStarAlgebra C] [HilbertModules.Grading C]

open HilbertModules in
/-- A graded ⋆-homomorphism with values in a graded ideal `I`, as a map into `I`. -/
def codRestrict (φ : C →⋆ᵍ A) (h : ∀ c, φ c ∈ I) : C →⋆ᵍ I where
  toFun c := ⟨φ c, h c⟩
  map_smul' c x := Subtype.ext (map_smul φ c x)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x y)
  map_mul' x y := Subtype.ext (map_mul φ x y)
  map_star' x := Subtype.ext (map_star φ x)
  map_grading' x := Subtype.ext (φ.map_grading x)

open HilbertModules in
@[simp] lemma coe_codRestrict (φ : C →⋆ᵍ A) (h : ∀ c, φ c ∈ I) (c : C) :
    (I.codRestrict φ h c : A) = φ c := rfl

open HilbertModules in
lemma incl_comp_codRestrict (φ : C →⋆ᵍ A) (h : ∀ c, φ c ∈ I) :
    I.incl.comp (I.codRestrict φ h) = φ := GradedHom.ext fun _ => rfl

end ClosedStarIdeal

/-! ### Multipliers of ideals

Auxiliary (ungraded) material for the associativity of the maximal graded tensor product: the
canonical map of a C⋆-algebra into the multiplier algebra of a closed ideal, and the extension of
a nondegenerate ⋆-homomorphism from an ideal `E ⊆ U` to `U` (vault
`maximal_graded_tensor_product_associativity_proof`, "extending the two factors of a represented
block"). -/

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

/-- ⋆-homomorphisms of C⋆-algebras are continuous. -/
lemma continuous_starHom {D D' : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']
    (φ : D →⋆ₙₐ[ℂ] D') : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun z => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ z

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

lemma continuous_pi : Continuous π := continuous_starHom π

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
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)).mul continuous_const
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
    fun v => continuous_subtype_val.comp (extCLM π hE hN hdense v).continuous
  have hgen : ∀ (y : N) (e' : E) (n' : N), (y : P) = π e' * n' → ∀ x : N,
      star ((extCLM π hE hN hdense u x : N) : P) * (y : P) =
        star (x : P) * ((extCLM π hE hN hdense (star u) y : N) : P) := by
    intro y e' n' hy x
    refine dense_induction π hdense (p := fun x : N =>
      star ((extCLM π hE hN hdense u x : N) : P) * (y : P) =
        star (x : P) * ((extCLM π hE hN hdense (star u) y : N) : P)) ?_ ?_ ?_ ?_ ?_ x
    · exact isClosed_eq ((continuous_star.comp (hcont u)).mul continuous_const)
        ((continuous_star.comp continuous_subtype_val).mul continuous_const)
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
  · exact isClosed_eq (continuous_const.mul continuous_subtype_val)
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

namespace HilbertModules

universe uA uB uC

/-- `ℂ` is trivially graded. -/
instance instGradingComplex : Grading ℂ := Grading.trivial ℂ

@[simp] lemma grading_complex (z : ℂ) : grading z = z := rfl

namespace MaxGradedTensor

variable {A : Type uA} {B : Type uB} [NonUnitalCStarAlgebra A] [Grading A]
  [NonUnitalCStarAlgebra B] [Grading B]

/-! ### Uniqueness on elementary tensors -/

/-- Graded ⋆-homomorphisms out of `A ⊗̂ B` are determined by their values on elementary tensors
(the uniqueness half of every assertion in vault `maximal_graded_tensor_product_maps`). -/
theorem hom_ext {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    {F G : MaxGradedTensor A B →⋆ᵍ E} (h : ∀ a b, F (tmul a b) = G (tmul a b)) : F = G :=
  GradedHom.ext fun z =>
    DFunLike.congr_fun (lift_unique F.toNonUnitalStarAlgHom G.toNonUnitalStarAlgHom h) z

/-- A graded ⋆-homomorphism into the ambient algebra with values in `A ⊗̂ B`, as a map into
`A ⊗̂ B`. -/
def codRestrict {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] (F : C →⋆ᵍ Amb A B)
    (hF : ∀ c, F c ∈ subalgebra A B) : C →⋆ᵍ MaxGradedTensor A B where
  toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.codRestrict F.toNonUnitalStarAlgHom (subalgebra A B) hF
  map_grading' c := Subtype.ext (F.map_grading c)

@[simp] lemma coe_codRestrict {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]
    (F : C →⋆ᵍ Amb A B) (hF : ∀ c, F c ∈ subalgebra A B) (c : C) :
    ((codRestrict F hF c : MaxGradedTensor A B) : Amb A B) = F c := rfl

/-- The adjoint of an elementary tensor, without homogeneity assumptions:
`(a ⊗̂ b)⋆ = a⋆ ⊗̂ (b⋆)₀ + ε(a⋆) ⊗̂ (b⋆)₁`. -/
lemma star_tmul (a : A) (b : B) :
    star (tmul a b) = tmul (star a) (Grading.evenPart (star b)) +
      tmul (grading (star a)) (Grading.oddPart (star b)) :=
  Subtype.ext (by
    change star (left A B a * right A B b) =
      left A B (star a) * right A B (Grading.evenPart (star b)) +
        left A B (grading (star a)) * right A B (Grading.oddPart (star b))
    rw [star_mul, ← map_star, ← map_star, gradedCommute_left_right.mul_comm' (star a) (star b)])

/-- `b ↦ a ⊗̂ b` is continuous. -/
lemma continuous_tmul_const_left (a : A) : Continuous fun b : B => tmul a b :=
  (continuous_const.mul (GradedHom.continuous (right A B))).subtype_mk _

/-- `a ↦ a ⊗̂ b` is continuous. -/
lemma continuous_tmul_const_right (b : B) : Continuous fun a : A => tmul a b :=
  ((GradedHom.continuous (left A B)).mul continuous_const).subtype_mk _

lemma tmul_mem_span (a : A) (b : B) :
    tmul a b ∈ Submodule.span ℂ (Set.range fun p : A × B => tmul p.1 p.2) :=
  Submodule.subset_span ⟨(a, b), rfl⟩

/-- The elementary tensors span a dense subspace of `A ⊗̂ B`. -/
theorem dense_span_tmul :
    Dense (Submodule.span ℂ (Set.range fun p : A × B => tmul p.1 p.2) :
      Set (MaxGradedTensor A B)) := by
  set S := Submodule.span ℂ (Set.range fun p : A × B => tmul p.1 p.2) with hS
  have hmulS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨a', b'⟩, rfl⟩ := hy
        exact (tmul_mul_tmul a a' b b').symm ▸ add_mem (tmul_mem_span _ _) (tmul_mem_span _ _)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact S.smul_mem c hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact S.smul_mem c hx
  have hstarS : ∀ x ∈ S, star x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact (star_tmul a b).symm ▸ add_mem (tmul_mem_span _ _) (tmul_mem_span _ _)
    | zero => rw [star_zero]; exact zero_mem _
    | add x z _ _ hx hz => rw [star_add]; exact add_mem hx hz
    | smul c x _ hx => rw [star_smul]; exact S.smul_mem _ hx
  intro z
  refine induction_on (P := fun z => z ∈ closure (S : Set (MaxGradedTensor A B))) isClosed_closure
    (fun a b => subset_closure (tmul_mem_span a b)) ?_ ?_ ?_ ?_ ?_ z
  · intro x y hx hy
    exact map_mem_closure₂ continuous_add hx hy fun a ha b hb => S.add_mem ha hb
  · exact subset_closure S.zero_mem
  · intro x y hx hy
    exact map_mem_closure₂ continuous_mul hx hy hmulS
  · intro c x hx
    exact map_mem_closure (continuous_const_smul c) hx fun a ha => S.smul_mem c ha
  · intro x hx
    exact map_mem_closure continuous_star hx hstarS

/-- Two ⋆-homomorphisms on `A ⊗̂ B` that agree on `a ⊗̂ b` for `b` in a set with dense span
agree on `a ⊗̂ b` for all `b`. -/
lemma eq_tmul_of_dense_right {E : Type*} [NonUnitalCStarAlgebra E]
    (F G : MaxGradedTensor A B →⋆ₙₐ[ℂ] E) (a : A) {s : Set B}
    (hs : Dense (Submodule.span ℂ s : Set B)) (h : ∀ b ∈ s, F (tmul a b) = G (tmul a b)) (b : B) :
    F (tmul a b) = G (tmul a b) := by
  have hF : Continuous fun b : B => F (tmul a b) :=
    (MultiplierExt.continuous_starHom F).comp (continuous_tmul_const_left a)
  have hG : Continuous fun b : B => G (tmul a b) :=
    (MultiplierExt.continuous_starHom G).comp (continuous_tmul_const_left a)
  refine congrFun (Continuous.ext_on hs hF hG fun y hy => ?_) b
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp only [tmul_zero, map_zero]
  | add y z _ _ hy hz => simp only [tmul_add, map_add, hy, hz]
  | smul c y _ hy => simp only [tmul_smul, map_smul, hy]

/-- Two ⋆-homomorphisms on `A ⊗̂ B` that agree on `a ⊗̂ b` for `a` in a set with dense span
agree on `a ⊗̂ b` for all `a`. -/
lemma eq_tmul_of_dense_left {E : Type*} [NonUnitalCStarAlgebra E]
    (F G : MaxGradedTensor A B →⋆ₙₐ[ℂ] E) (b : B) {s : Set A}
    (hs : Dense (Submodule.span ℂ s : Set A)) (h : ∀ a ∈ s, F (tmul a b) = G (tmul a b)) (a : A) :
    F (tmul a b) = G (tmul a b) := by
  have hF : Continuous fun a : A => F (tmul a b) :=
    (MultiplierExt.continuous_starHom F).comp (continuous_tmul_const_right b)
  have hG : Continuous fun a : A => G (tmul a b) :=
    (MultiplierExt.continuous_starHom G).comp (continuous_tmul_const_right b)
  refine congrFun (Continuous.ext_on hs hF hG fun y hy => ?_) a
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp only [zero_tmul, map_zero]
  | add y z _ _ hy hz => simp only [add_tmul, map_add, hy, hz]
  | smul c y _ hy => simp only [smul_tmul, map_smul, hy]

/-- A ⋆-homomorphism on `A ⊗̂ B` maps into a closed ⋆-subalgebra `S` as soon as it maps the
elementary tensors `a ⊗̂ b`, for `a` in a set with dense span, into `S`. -/
lemma mem_of_tmul_mem_of_dense {E : Type*} [NonUnitalCStarAlgebra E]
    (F : MaxGradedTensor A B →⋆ₙₐ[ℂ] E) (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) {s : Set A} (hs : Dense (Submodule.span ℂ s : Set A))
    (h : ∀ a ∈ s, ∀ b, F (tmul a b) ∈ S) (z : MaxGradedTensor A B) : F z ∈ S := by
  have hF : Continuous F := MultiplierExt.continuous_starHom F
  refine induction_on (P := fun z => F z ∈ S) (hS.preimage hF) (fun a b => ?_) ?_ ?_ ?_ ?_ ?_ z
  · refine hs.induction (P := fun a : A => F (tmul a b) ∈ S) (fun y hy => ?_)
      (hS.preimage (hF.comp (continuous_tmul_const_right b))) a
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy b
    | zero => rw [zero_tmul, map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_tmul, map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_tmul, map_smul]; exact SMulMemClass.smul_mem c hy
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_mul]; exact mul_mem hx hy
  · intro c x hx; rw [map_smul]; exact SMulMemClass.smul_mem c hx
  · intro x hx; rw [map_star]; exact star_mem hx

/-! ### `A ⊗̂ B` is an ideal of the ambient algebra -/

/-- `(a ⊗̂ 1) z ∈ A ⊗̂ B` for `z ∈ A ⊗̂ B`. -/
lemma left_mul_mem (a : A) (z : MaxGradedTensor A B) :
    left A B a * (z : Amb A B) ∈ subalgebra A B := by
  refine dense_span_tmul.induction
    (P := fun z : MaxGradedTensor A B => left A B a * (z : Amb A B) ∈ subalgebra A B)
    (fun y hy => ?_) (isClosed_subalgebra.preimage (continuous_const.mul continuous_subtype_val)) z
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a', b'⟩, rfl⟩ := hy
    change left A B a * (left A B a' * right A B b') ∈ subalgebra A B
    rw [← mul_assoc, ← map_mul]
    exact tmul_mem _ _
  | zero =>
    change left A B a * 0 ∈ subalgebra A B
    rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz =>
    change left A B a * ((y : Amb A B) + z) ∈ subalgebra A B
    rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    change left A B a * (c • (y : Amb A B)) ∈ subalgebra A B
    rw [mul_smul_comm]; exact SMulMemClass.smul_mem c hy

/-- `(1 ⊗̂ b) z ∈ A ⊗̂ B` for `z ∈ A ⊗̂ B`. -/
lemma right_mul_mem (b : B) (z : MaxGradedTensor A B) :
    right A B b * (z : Amb A B) ∈ subalgebra A B := by
  refine dense_span_tmul.induction
    (P := fun z : MaxGradedTensor A B => right A B b * (z : Amb A B) ∈ subalgebra A B)
    (fun y hy => ?_) (isClosed_subalgebra.preimage (continuous_const.mul continuous_subtype_val)) z
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a', b'⟩, rfl⟩ := hy
    change right A B b * (left A B a' * right A B b') ∈ subalgebra A B
    rw [← mul_assoc, gradedCommute_left_right.mul_comm' a' b, add_mul, mul_assoc, mul_assoc,
      ← map_mul, ← map_mul]
    exact add_mem (tmul_mem _ _) (tmul_mem _ _)
  | zero =>
    change right A B b * 0 ∈ subalgebra A B
    rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz =>
    change right A B b * ((y : Amb A B) + z) ∈ subalgebra A B
    rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    change right A B b * (c • (y : Amb A B)) ∈ subalgebra A B
    rw [mul_smul_comm]; exact SMulMemClass.smul_mem c hy

/-- `A ⊗̂ B` is a left ideal (hence an ideal) of the ambient algebra `T(Ã, B̃)`. -/
lemma mul_mem_subalgebra (p : Amb A B) {n : Amb A B} (hn : n ∈ subalgebra A B) :
    p * n ∈ subalgebra A B := by
  have hinl : ∀ (x : Unitization ℂ A) (z : MaxGradedTensor A B),
      UnitalMaxGradedTensor.inl (Unitization ℂ A) (Unitization ℂ B) x * (z : Amb A B) ∈
        subalgebra A B := by
    intro x z
    rw [← Unitization.inl_fst_add_inr_snd_eq x, map_add, add_mul]
    refine add_mem ?_ (left_mul_mem x.snd z)
    rw [← Unitization.algebraMap_eq_inl, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    exact SMulMemClass.smul_mem _ z.2
  have hinr : ∀ (x : Unitization ℂ B) (z : MaxGradedTensor A B),
      UnitalMaxGradedTensor.inr (Unitization ℂ A) (Unitization ℂ B) x * (z : Amb A B) ∈
        subalgebra A B := by
    intro x z
    rw [← Unitization.inl_fst_add_inr_snd_eq x, map_add, add_mul]
    refine add_mem ?_ (right_mul_mem x.snd z)
    rw [← Unitization.algebraMap_eq_inl, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    exact SMulMemClass.smul_mem _ z.2
  refine UnitalMaxGradedTensor.induction_on (P := fun p : Amb A B => p * n ∈ subalgebra A B)
    (isClosed_subalgebra.preimage (continuous_id.mul continuous_const)) (fun x => ?_) p
  induction x using AlgGradedTensor.induction_on with
  | htmul a b =>
    rw [UnitalMaxGradedTensor.ofAlg_tmul, mul_assoc]
    exact hinl a ⟨_, hinr b ⟨n, hn⟩⟩
  | hadd x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy

/-- The products `(1 ⊗̂ b) z` span a dense subspace of `A ⊗̂ B`: the right factor acts
nondegenerately. -/
lemma dense_span_right_mul :
    Dense (Submodule.span ℂ {y : subalgebra A B | ∃ (e : B) (n : subalgebra A B),
      (y : Amb A B) = (right A B).toNonUnitalStarAlgHom e * (n : Amb A B)} :
        Set (subalgebra A B)) := by
  set G : Set (subalgebra A B) := {y : subalgebra A B | ∃ (e : B) (n : subalgebra A B),
      (y : Amb A B) = (right A B).toNonUnitalStarAlgHom e * (n : Amb A B)} with hG
  have hgen : ∀ (q : B) (n : MaxGradedTensor A B),
      (⟨right A B q * (n : Amb A B), right_mul_mem q n⟩ : subalgebra A B) ∈
        Submodule.span ℂ G := fun q n => Submodule.subset_span ⟨q, n, rfl⟩
  have key : ∀ (a : A) (e : B), tmul a e ∈ closure (Submodule.span ℂ G : Set (subalgebra A B)) := by
    intro a e
    refine mem_closure_of_tendsto (((continuous_tmul_const_left a).tendsto e).comp
      (MultiplierExt.tendsto_approxFilter_mul e)) (Filter.Eventually.of_forall fun q => ?_)
    have h : (tmul a (q * e) : MaxGradedTensor A B) =
        (⟨right A B q * (tmul (Grading.evenPart a) e : MaxGradedTensor A B), right_mul_mem q _⟩ :
          subalgebra A B) +
        ⟨right A B (grading q) * (tmul (Grading.oddPart a) e : MaxGradedTensor A B),
          right_mul_mem _ _⟩ :=
      Subtype.ext (by
        change left A B a * right A B (q * e) =
          right A B q * (left A B (Grading.evenPart a) * right A B e) +
            right A B (grading q) * (left A B (Grading.oddPart a) * right A B e)
        rw [map_mul, ← mul_assoc, gradedCommute_left_right.symm.mul_comm' q a, add_mul, mul_assoc,
          mul_assoc])
    change tmul a (q * e) ∈ (Submodule.span ℂ G : Set (subalgebra A B))
    rw [h]
    exact add_mem (hgen _ _) (hgen _ _)
  have hle : (Submodule.span ℂ (Set.range fun p : A × B => tmul p.1 p.2) :
      Set (MaxGradedTensor A B)) ⊆ closure (Submodule.span ℂ G : Set (subalgebra A B)) := by
    have h2 : Submodule.span ℂ (Set.range fun p : A × B => tmul p.1 p.2) ≤
        (Submodule.span ℂ G).topologicalClosure :=
      Submodule.span_le.mpr (by rintro _ ⟨⟨a, e⟩, rfl⟩; exact key a e)
    exact h2
  exact dense_closure.mp (dense_span_tmul.mono hle)

/-- `a₀ ⊗̂ x + a₁ ⊗̂ x + (ε(a)₀ ⊗̂ y + ε(a)₁ ⊗̂ (-y)) = a ⊗̂ (x + y)`. -/
lemma tmul_parity_sum (a : A) (x y : B) :
    tmul (Grading.evenPart a) x + tmul (Grading.oddPart a) x +
      (tmul (Grading.evenPart (grading a)) y + tmul (Grading.oddPart (grading a)) (-y)) =
      tmul a (x + y) := by
  rw [Grading.evenPart_grading, Grading.oddPart_grading, neg_tmul, tmul_neg, neg_neg, ← add_tmul,
    ← add_tmul, Grading.evenPart_add_oddPart, ← tmul_add]

lemma tmul_grading_evenPart (a : A) (b : B) :
    tmul (grading (Grading.evenPart a)) b = tmul (Grading.evenPart a) b := by
  rw [Grading.grading_evenPart]

lemma tmul_grading_oddPart (a : A) (b : B) :
    tmul (grading (Grading.oddPart a)) b = -tmul (Grading.oddPart a) b := by
  rw [Grading.grading_oddPart, neg_tmul]

lemma tmul_evenPart_add_tmul_oddPart (a : A) (b : B) :
    tmul (Grading.evenPart a) b + tmul (Grading.oddPart a) b = tmul a b := by
  rw [← add_tmul, Grading.evenPart_add_oddPart]

/-! ### Tensor products of maps -/

section Map

variable {A' : Type*} {B' : Type*} {A'' : Type*} {B'' : Type*}
  [NonUnitalCStarAlgebra A'] [Grading A'] [NonUnitalCStarAlgebra B'] [Grading B']
  [NonUnitalCStarAlgebra A''] [Grading A''] [NonUnitalCStarAlgebra B''] [Grading B'']

/-- The **tensor product of maps** `φ ⊗̂ ψ : A ⊗̂ B → A' ⊗̂ B'`
(vault `graded_tensor_product_maps`; `maximal_graded_tensor_product_maps`, part 1): the universal
product map of `a ↦ φ(a) ⊗̂ 1` and `b ↦ 1 ⊗̂ ψ(b)`. -/
def map (φ : A →⋆ᵍ A') (ψ : B →⋆ᵍ B') : MaxGradedTensor A B →⋆ᵍ MaxGradedTensor A' B' :=
  codRestrict
    (lift ((left A' B').comp φ) ((right A' B').comp ψ) (gradedCommute_left_right.comp φ ψ))
    fun z => lift_mem ((left A' B').comp φ) ((right A' B').comp ψ)
      (gradedCommute_left_right.comp φ ψ) (subalgebra A' B') isClosed_subalgebra
      (fun a b => tmul_mem (φ a) (ψ b)) z

@[simp] lemma map_tmul (φ : A →⋆ᵍ A') (ψ : B →⋆ᵍ B') (a : A) (b : B) :
    map φ ψ (tmul a b) = tmul (φ a) (ψ b) :=
  Subtype.ext (by rw [map, coe_codRestrict, lift_tmul]; rfl)

theorem map_id : map (GradedHom.id A) (GradedHom.id B) = GradedHom.id _ :=
  hom_ext fun a b => by rw [map_tmul]; rfl

theorem map_comp (φ' : A' →⋆ᵍ A'') (ψ' : B' →⋆ᵍ B'') (φ : A →⋆ᵍ A') (ψ : B →⋆ᵍ B') :
    (map φ' ψ').comp (map φ ψ) = map (φ'.comp φ) (ψ'.comp ψ) :=
  hom_ext fun a b => by simp only [GradedHom.comp_apply, map_tmul]

/-- The universal product map of a composite: `m_{φ',ψ'} ∘ (φ ⊗̂ ψ) = m_{φ'φ, ψ'ψ}`. -/
theorem lift_comp_map {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] (φ' : A' →⋆ᵍ C)
    (ψ' : B' →⋆ᵍ C) (h : GradedHom.GradedCommute φ' ψ') (φ : A →⋆ᵍ A') (ψ : B →⋆ᵍ B') :
    (lift φ' ψ' h).comp (map φ ψ) = lift (φ'.comp φ) (ψ'.comp ψ) (h.comp φ ψ) :=
  hom_ext fun a b => by simp only [GradedHom.comp_apply, map_tmul, lift_tmul]

/-- Vault `maximal_graded_tensor_product_maps`, part 4: `ρ ∘ m_{φ,ψ} = m_{ρφ, ρψ}`. -/
theorem comp_lift {C C' : Type*} [NonUnitalCStarAlgebra C] [Grading C] [NonUnitalCStarAlgebra C']
    [Grading C'] (ρ : C →⋆ᵍ C') (φ : A →⋆ᵍ C) (ψ : B →⋆ᵍ C) (h : GradedHom.GradedCommute φ ψ) :
    ρ.comp (lift φ ψ h) = lift (ρ.comp φ) (ρ.comp ψ) (h.map ρ) :=
  hom_ext fun a b => by simp only [GradedHom.comp_apply, lift_tmul, map_mul]

/-- Vault `maximal_graded_tensor_product_maps`, part 5: `s ↦ (φ_s ⊗̂ ψ_s)(z)` is norm-continuous
if `s ↦ φ_s(a)` and `s ↦ ψ_s(b)` are. -/
theorem continuous_map_family {X : Type*} [TopologicalSpace X] (φ : X → A →⋆ᵍ A')
    (ψ : X → B →⋆ᵍ B') (hφ : ∀ a, Continuous fun s => φ s a) (hψ : ∀ b, Continuous fun s => ψ s b)
    (z : MaxGradedTensor A B) : Continuous fun s => map (φ s) (ψ s) z :=
  continuous_induced_rng.mpr
    (continuous_lift_family (fun s => (left A' B').comp (φ s)) (fun s => (right A' B').comp (ψ s))
      (fun s => gradedCommute_left_right.comp (φ s) (ψ s))
      (fun a b => ((left A' B').continuous.comp (hφ a)).mul ((right A' B').continuous.comp (hψ b)))
      z)

end Map

/-! ### The graded flip -/

section Comm

variable (A B)

/-- The **graded flip** `σ : A ⊗̂ B → B ⊗̂ A`, `σ(a ⊗̂ b) = (-1)^{∂a ∂b} b ⊗̂ a` on homogeneous
elements (vault `graded_tensor_product_maps`; `maximal_graded_tensor_product_maps`, part 2): the
universal product map of `a ↦ 1 ⊗̂ a` and `b ↦ b ⊗̂ 1`. -/
def comm : MaxGradedTensor A B →⋆ᵍ MaxGradedTensor B A :=
  codRestrict (lift (right B A) (left B A) gradedCommute_left_right.symm) fun z =>
    lift_mem (right B A) (left B A) gradedCommute_left_right.symm (subalgebra B A)
      isClosed_subalgebra (fun a b => by
      rw [gradedCommute_left_right.mul_comm'' b a]
      exact add_mem (tmul_mem _ _) (tmul_mem _ _)) z

variable {A B}

lemma comm_tmul (a : A) (b : B) :
    comm A B (tmul a b) =
      tmul (Grading.evenPart b) a + tmul (Grading.oddPart b) (grading a) :=
  Subtype.ext (by
    rw [comm, coe_codRestrict, lift_tmul, gradedCommute_left_right.mul_comm'' b a]
    rfl)

lemma comm_tmul_of_isEven_left {a : A} (ha : IsEven a) (b : B) :
    comm A B (tmul a b) = tmul b a := by
  rw [comm_tmul, ha.grading_eq, ← add_tmul, Grading.evenPart_add_oddPart]

lemma comm_tmul_of_isEven_right (a : A) {b : B} (hb : IsEven b) :
    comm A B (tmul a b) = tmul b a := by
  rw [comm_tmul, Grading.evenPart_of_isEven hb, Grading.oddPart_of_isEven hb, zero_tmul, add_zero]

lemma comm_tmul_of_isOdd {a : A} {b : B} (ha : IsOdd a) (hb : IsOdd b) :
    comm A B (tmul a b) = -tmul b a := by
  rw [comm_tmul, Grading.evenPart_of_isOdd hb, Grading.oddPart_of_isOdd hb, zero_tmul, zero_add,
    ha.grading_eq, tmul_neg]

variable (A B) in
/-- The graded flip is an involution, hence an isomorphism. -/
theorem comm_comp_comm : (comm B A).comp (comm A B) = GradedHom.id _ :=
  hom_ext fun a b => by
    rw [GradedHom.comp_apply, comm_tmul, map_add,
      comm_tmul_of_isEven_left (Grading.isEven_evenPart b), comm_tmul, Grading.evenPart_grading,
      Grading.oddPart_grading, Grading.grading_oddPart, neg_tmul, tmul_neg, neg_neg, ← add_tmul,
      Grading.evenPart_add_oddPart, ← tmul_add, Grading.evenPart_add_oddPart]
    rfl

variable (A B) in
/-- The graded flip is bijective. -/
lemma comm_bijective : Function.Bijective (comm A B) :=
  Function.bijective_iff_has_inverse.mpr ⟨comm B A,
    fun z => DFunLike.congr_fun (comm_comp_comm A B) z,
    fun z => DFunLike.congr_fun (comm_comp_comm B A) z⟩

end Comm

/-! ### Scalar units -/

section Unit

variable (A)

/-- The scalars `λ ↦ λ · 1` in the unitization, as a graded ⋆-homomorphism. -/
def unitizationInl : ℂ →⋆ᵍ Unitization ℂ A where
  toFun c := Unitization.inl c
  map_smul' c x := (Unitization.inl_smul A c x)
  map_zero' := Unitization.inl_zero A
  map_add' := Unitization.inl_add A
  map_mul' := Unitization.inl_mul A
  map_star' c := Unitization.inl_star c
  map_grading' c := (grading_inl c).symm

lemma unitizationInl_apply (c : ℂ) : unitizationInl A c = Unitization.inl c := rfl

/-- Scalars graded-commute with everything in the unitization. -/
lemma gradedCommute_unitizationInl_inr :
    GradedHom.GradedCommute (unitizationInl A) (unitizationInr A) where
  even_left c a _ := by
    rw [unitizationInl_apply, unitizationInr_apply, Unitization.inl_mul_inr,
      Unitization.inr_mul_inl]
  even_right c a _ := by
    rw [unitizationInl_apply, unitizationInr_apply, Unitization.inl_mul_inr,
      Unitization.inr_mul_inl]
  odd_odd c a hc _ := by
    have h0 : c = 0 := by
      have h : c = -c := hc
      have h2 : (2 : ℂ) * c = 0 := by linear_combination h
      simpa using h2
    rw [h0, map_zero, mul_zero, zero_mul, neg_zero]

/-- The elements of `Ã` with vanishing scalar part: the copy of `A` in `Ã`. -/
def unitizationFstKer : NonUnitalStarSubalgebra ℂ (Unitization ℂ A) where
  carrier := {x | x.fst = 0}
  add_mem' {x y} hx hy := by
    change (x + y).fst = 0
    rw [Unitization.fst_add, hx, hy, add_zero]
  zero_mem' := Unitization.fst_zero
  mul_mem' {x y} hx hy := by
    change (x * y).fst = 0
    rw [Unitization.fst_mul, hx, zero_mul]
  smul_mem' c x hx := by
    change (c • x).fst = 0
    rw [Unitization.fst_smul, hx, smul_zero]
  star_mem' {x} hx := by
    change (star x).fst = 0
    rw [Unitization.fst_star, hx, star_zero]

omit [Grading A] in
lemma isClosed_unitizationFstKer :
    IsClosed ((unitizationFstKer A : NonUnitalStarSubalgebra ℂ (Unitization ℂ A)) :
      Set (Unitization ℂ A)) :=
  isClosed_eq Unitization.continuous_fst continuous_const

/-- The product map `ℂ ⊗̂ A → Ã`, `λ ⊗̂ a ↦ λ a`. -/
def lidAux : MaxGradedTensor ℂ A →⋆ᵍ Unitization ℂ A :=
  lift (unitizationInl A) (unitizationInr A) (gradedCommute_unitizationInl_inr A)

lemma lidAux_tmul (c : ℂ) (a : A) : lidAux A (tmul c a) = ((c • a : A) : Unitization ℂ A) := by
  rw [lidAux, lift_tmul, unitizationInl_apply, unitizationInr_apply, Unitization.inl_mul_inr]

lemma fst_lidAux (z : MaxGradedTensor ℂ A) : (lidAux A z).fst = 0 :=
  lift_mem (unitizationInl A) (unitizationInr A) (gradedCommute_unitizationInl_inr A)
    (unitizationFstKer A) (isClosed_unitizationFstKer A) (fun c a => by
      rw [unitizationInl_apply, unitizationInr_apply, Unitization.inl_mul_inr]
      exact Unitization.fst_inr ℂ (c • a)) z

/-- The left scalar-unit map `ℂ ⊗̂ A → A`, `λ ⊗̂ a ↦ λ a`. -/
def lidHom : MaxGradedTensor ℂ A →⋆ᵍ A where
  toFun z := (lidAux A z).snd
  map_smul' c z := by
    change (lidAux A (c • z)).snd = c • (lidAux A z).snd
    rw [map_smul, Unitization.snd_smul]
  map_zero' := by
    change (lidAux A 0).snd = 0
    rw [map_zero, Unitization.snd_zero]
  map_add' x y := by
    change (lidAux A (x + y)).snd = _
    rw [map_add, Unitization.snd_add]
  map_mul' x y := by
    change (lidAux A (x * y)).snd = (lidAux A x).snd * (lidAux A y).snd
    rw [map_mul, Unitization.snd_mul, fst_lidAux, fst_lidAux, zero_smul, zero_smul, zero_add,
      zero_add]
  map_star' x := by
    change (lidAux A (star x)).snd = star (lidAux A x).snd
    rw [map_star, Unitization.snd_star]
  map_grading' x := by
    rw [GradedHom.map_grading, snd_grading]

lemma lidHom_tmul (c : ℂ) (a : A) : lidHom A (tmul c a) = c • a := by
  change (lidAux A (tmul c a)).snd = c • a
  rw [lidAux_tmul, Unitization.snd_inr]

/-- The inverse `a ↦ 1 ⊗̂ a` of the left scalar-unit map. -/
def lidInv : A →⋆ᵍ MaxGradedTensor ℂ A where
  toFun a := tmul 1 a
  map_smul' c a := tmul_smul c 1 a
  map_zero' := tmul_zero 1
  map_add' a a' := tmul_add 1 a a'
  map_mul' a a' := by
    have h := tmul_mul_tmul (1 : ℂ) 1 a a'
    rw [grading_complex, mul_one, ← tmul_add, ← add_mul, Grading.evenPart_add_oddPart] at h
    exact h.symm
  map_star' a := by
    have h := star_tmul (1 : ℂ) a
    rw [star_one, grading_complex, ← tmul_add, Grading.evenPart_add_oddPart] at h
    exact h.symm
  map_grading' a := (grading_tmul (1 : ℂ) a).symm

lemma lidInv_apply (a : A) : lidInv A a = tmul 1 a := rfl

lemma lidInv_comp_lidHom : (lidInv A).comp (lidHom A) = GradedHom.id _ :=
  hom_ext fun c a => by
    rw [GradedHom.comp_apply, lidHom_tmul, lidInv_apply, tmul_smul, ← smul_tmul, smul_eq_mul,
      mul_one]
    rfl

lemma lidHom_bijective : Function.Bijective (lidHom A) :=
  ⟨Function.LeftInverse.injective (g := lidInv A) fun z =>
      DFunLike.congr_fun (lidInv_comp_lidHom A) z,
    fun a => ⟨lidInv A a, by rw [lidInv_apply, lidHom_tmul, one_smul]⟩⟩

/-- Vault `maximal_graded_tensor_product_maps`, part 2 (left scalar unit). -/
theorem exists_lid :
    ∃ L : MaxGradedTensor ℂ A →⋆ᵍ A,
      (∀ (c : ℂ) (a : A), L (tmul c a) = c • a) ∧ Function.Bijective L :=
  ⟨lidHom A, lidHom_tmul A, lidHom_bijective A⟩

/-- The **scalar-unit identification** `ℂ ⊗̂ A ≅ A`, `λ ⊗̂ a ↦ λ a`. -/
def lid : MaxGradedTensor ℂ A →⋆ᵍ A := (exists_lid A).choose

/-- Vault `maximal_graded_tensor_product_maps`, part 2 (right scalar unit). -/
theorem exists_rid :
    ∃ R : MaxGradedTensor A ℂ →⋆ᵍ A,
      (∀ (a : A) (c : ℂ), R (tmul a c) = c • a) ∧ Function.Bijective R :=
  ⟨(lidHom A).comp (comm A ℂ), fun a c => by
      rw [GradedHom.comp_apply, comm_tmul_of_isEven_right a (show IsEven c from rfl), lidHom_tmul],
    (lidHom_bijective A).comp (comm_bijective A ℂ)⟩

/-- The **scalar-unit identification** `A ⊗̂ ℂ ≅ A`, `a ⊗̂ λ ↦ λ a`. -/
def rid : MaxGradedTensor A ℂ →⋆ᵍ A := (exists_rid A).choose

variable {A}

@[simp] lemma lid_tmul (c : ℂ) (a : A) : lid A (tmul c a) = c • a :=
  (exists_lid A).choose_spec.1 c a

@[simp] lemma rid_tmul (a : A) (c : ℂ) : rid A (tmul a c) = c • a :=
  (exists_rid A).choose_spec.1 a c

variable (A) in
lemma lid_bijective : Function.Bijective (lid A) := (exists_lid A).choose_spec.2

variable (A) in
lemma rid_bijective : Function.Bijective (rid A) := (exists_rid A).choose_spec.2

end Unit

/-! ### Unital associativity and multipliers of `A ⊗̂ E`

Auxiliary material for the associativity isomorphisms (vault
`maximal_graded_tensor_product_associativity`). -/

section UnitalKoszul

open AlgGradedTensor

variable {X Y Z D D' : Type*} [CStarAlgebra X] [Grading X] [CStarAlgebra Y] [Grading Y]
  [CStarAlgebra Z] [Grading Z] [CStarAlgebra D] [CStarAlgebra D']

/-- Commuting an odd element to the left applies the grading (unital version). -/
lemma koszul_odd_left {φ : X →⋆ₐ[ℂ] D} {ψ : Y →⋆ₐ[ℂ] D} (h : KoszulCommute φ ψ) {a : X}
    (ha : IsOdd a) (b : Y) : ψ b * φ a = φ a * ψ (grading b) := by
  induction b using Grading.induction_parity with
  | heven b hb => rw [hb.grading_eq, h.even_right a b hb]
  | hodd b hb => rw [hb.grading_eq, h.odd_odd a b ha hb, map_neg, mul_neg]
  | hadd b b' hb hb' => rw [map_add, map_add, add_mul, hb, hb', map_add, mul_add]

/-- Koszul commutation is preserved by precomposition on the right with a grading-preserving
map. -/
lemma koszul_comp_right {φ : X →⋆ₐ[ℂ] D} {ψ : Y →⋆ₐ[ℂ] D} (h : KoszulCommute φ ψ)
    (ρ : Z →⋆ₐ[ℂ] Y) (hρ : ∀ z, ρ (grading z) = grading (ρ z)) : KoszulCommute φ (ψ.comp ρ) where
  even_left a z ha := h.even_left a (ρ z) ha
  even_right a z hz := h.even_right a (ρ z) (by
    change grading (ρ z) = ρ z
    rw [← hρ, hz.grading_eq])
  odd_odd a z ha hz := h.odd_odd a (ρ z) ha (by
    change grading (ρ z) = -ρ z
    rw [← hρ, hz.grading_eq, map_neg])

/-- Koszul commutation is preserved by postcomposition. -/
lemma koszul_map {φ : X →⋆ₐ[ℂ] D} {ψ : Y →⋆ₐ[ℂ] D} (h : KoszulCommute φ ψ) (ρ : D →⋆ₐ[ℂ] D') :
    KoszulCommute (ρ.comp φ) (ρ.comp ψ) where
  even_left a b ha := by simp only [StarAlgHom.comp_apply, ← map_mul, h.even_left a b ha]
  even_right a b hb := by simp only [StarAlgHom.comp_apply, ← map_mul, h.even_right a b hb]
  odd_odd a b ha hb := by
    simp only [StarAlgHom.comp_apply, ← map_mul, h.odd_odd a b ha hb, map_neg]

/-- A map that Koszul-commutes with both factors Koszul-commutes with the product map. -/
lemma koszul_lift {φ : X →⋆ₐ[ℂ] D} {ψ : Y →⋆ₐ[ℂ] D} {χ : Z →⋆ₐ[ℂ] D} (h : KoszulCommute φ ψ)
    (h1 : KoszulCommute φ χ) (h2 : KoszulCommute ψ χ) :
    KoszulCommute (UnitalMaxGradedTensor.lift φ ψ h) χ := by
  have hF : Continuous (UnitalMaxGradedTensor.lift φ ψ h) :=
    MultiplierExt.continuous_starHom (UnitalMaxGradedTensor.lift φ ψ h).toNonUnitalStarAlgHom
  have hA : ∀ c, IsEven c → ∀ x, χ c * UnitalMaxGradedTensor.lift φ ψ h x =
      UnitalMaxGradedTensor.lift φ ψ h x * χ c := by
    intro c hc x
    refine UnitalMaxGradedTensor.induction_on (P := fun x =>
      χ c * UnitalMaxGradedTensor.lift φ ψ h x = UnitalMaxGradedTensor.lift φ ψ h x * χ c)
      (isClosed_eq (continuous_const.mul hF) (hF.mul continuous_const)) (fun x => ?_) x
    induction x using AlgGradedTensor.induction_on with
    | htmul a b =>
      rw [UnitalMaxGradedTensor.lift_ofAlg, AlgGradedTensor.lift_tmul, ← mul_assoc,
        h1.even_right a c hc, mul_assoc, h2.even_right b c hc, mul_assoc]
    | hadd x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  have hB : ∀ c, IsOdd c → ∀ x, χ c * UnitalMaxGradedTensor.lift φ ψ h x =
      UnitalMaxGradedTensor.lift φ ψ h (grading x) * χ c := by
    intro c hc x
    refine UnitalMaxGradedTensor.induction_on (P := fun x =>
      χ c * UnitalMaxGradedTensor.lift φ ψ h x =
        UnitalMaxGradedTensor.lift φ ψ h (grading x) * χ c)
      (isClosed_eq (continuous_const.mul hF) ((hF.comp continuous_grading).mul continuous_const))
      (fun x => ?_) x
    induction x using AlgGradedTensor.induction_on with
    | htmul a b =>
      rw [UnitalMaxGradedTensor.grading_ofAlg, AlgGradedTensor.gradingHom_tmul,
        UnitalMaxGradedTensor.lift_ofAlg, UnitalMaxGradedTensor.lift_ofAlg,
        AlgGradedTensor.lift_tmul, AlgGradedTensor.lift_tmul, ← mul_assoc, h1.odd_right a hc,
        mul_assoc, h2.odd_right b hc, mul_assoc]
    | hadd x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  exact
    { even_left := fun x c hx => by
        induction c using Grading.induction_parity with
        | heven c hc => exact hA c hc x
        | hodd c hc => rw [hB c hc x, hx.grading_eq]
        | hadd c c' hc hc' => rw [map_add, add_mul, mul_add, hc, hc']
      even_right := fun x c hc => hA c hc x
      odd_odd := fun x c hx hc => by rw [hB c hc x, hx.grading_eq, map_neg, neg_mul] }

variable (X Y Z) in
/-- The reassociation `T(T(X, Y), Z) → T(X, T(Y, Z))` of unital maximal graded tensor products. -/
def unitalAssoc : UnitalMaxGradedTensor (UnitalMaxGradedTensor X Y) Z →⋆ₐ[ℂ]
    UnitalMaxGradedTensor X (UnitalMaxGradedTensor Y Z) :=
  UnitalMaxGradedTensor.lift
    (UnitalMaxGradedTensor.lift (UnitalMaxGradedTensor.inl X (UnitalMaxGradedTensor Y Z))
      ((UnitalMaxGradedTensor.inr X (UnitalMaxGradedTensor Y Z)).comp
        (UnitalMaxGradedTensor.inl Y Z))
      (koszul_comp_right UnitalMaxGradedTensor.koszulCommute_inl_inr _
        fun z => (UnitalMaxGradedTensor.grading_inl z).symm))
    ((UnitalMaxGradedTensor.inr X (UnitalMaxGradedTensor Y Z)).comp
      (UnitalMaxGradedTensor.inr Y Z))
    (koszul_lift _
      (koszul_comp_right UnitalMaxGradedTensor.koszulCommute_inl_inr _
        fun z => (UnitalMaxGradedTensor.grading_inr z).symm)
      (koszul_map UnitalMaxGradedTensor.koszulCommute_inl_inr _))

lemma unitalAssoc_apply (x : X) (y : Y) (z : Z) :
    unitalAssoc X Y Z (UnitalMaxGradedTensor.inl _ _
      (UnitalMaxGradedTensor.inl _ _ x * UnitalMaxGradedTensor.inr _ _ y) *
        UnitalMaxGradedTensor.inr _ _ z) =
      UnitalMaxGradedTensor.inl _ _ x * UnitalMaxGradedTensor.inr _ _
        (UnitalMaxGradedTensor.inl _ _ y * UnitalMaxGradedTensor.inr _ _ z) := by
  rw [unitalAssoc, map_mul, UnitalMaxGradedTensor.lift_inl, UnitalMaxGradedTensor.lift_inr,
    map_mul, UnitalMaxGradedTensor.lift_inl, UnitalMaxGradedTensor.lift_inr,
    StarAlgHom.comp_apply, StarAlgHom.comp_apply, mul_assoc, ← map_mul]

end UnitalKoszul

section MultHoms

open AlgGradedTensor MultiplierExt

variable (A) {U : Type*} [CStarAlgebra U] [Grading U] (E : NonUnitalStarSubalgebra ℂ U)
  [IsClosed (E : Set U)] [Grading E] (hE : ∀ u e : U, e ∈ E → u * e ∈ E)
  (hgr : ∀ e : E, ((grading e : E) : U) = grading (e : U))

/-- The left factor `Ã` acting on `A ⊗̂ E` by multipliers. -/
def multLeft : Unitization ℂ A →⋆ₐ[ℂ] Mult (subalgebra A E) :=
  (ofIdeal (subalgebra A E) fun p _ hn => mul_mem_subalgebra p hn).comp
    (UnitalMaxGradedTensor.inl (Unitization ℂ A) (Unitization ℂ E))

/-- A unital algebra `U` containing `E` as an ideal, acting on `A ⊗̂ E` by multipliers:
`u · (a ⊗̂ e) = a ⊗̂ u₀ e + ε(a) ⊗̂ u₁ e`. -/
def multRight : U →⋆ₐ[ℂ] Mult (subalgebra A E) :=
  extHom (right A E).toNonUnitalStarAlgHom hE (fun p _ hn => mul_mem_subalgebra p hn)
    dense_span_right_mul

omit [Grading U] in
lemma multLeft_apply (a : Unitization ℂ A) :
    multLeft A E a = ofIdeal (subalgebra A E) (fun p _ hn => mul_mem_subalgebra p hn)
      (UnitalMaxGradedTensor.inl (Unitization ℂ A) (Unitization ℂ E) a) := rfl

omit [Grading U] in
lemma multRight_mul_multLeft_of_isEven (a : Unitization ℂ A) (u : U) (ha : IsEven a) :
    multRight A E hE u * multLeft A E a = multLeft A E a * multRight A E hE u :=
  extHom_mul_ofIdeal (right A E).toNonUnitalStarAlgHom hE
    (fun p _ hn => mul_mem_subalgebra p hn) dense_span_right_mul
    (UnitalMaxGradedTensor.inl (Unitization ℂ A) (Unitization ℂ E) a) id u u
    (fun e => (UnitalMaxGradedTensor.koszulCommute_inl_inr.even_left a
      ((e : E) : Unitization ℂ E) ha).symm) (fun _ => rfl)

omit [Grading U] in
lemma inl_mul_inr_of_isOdd (a : Unitization ℂ A) (ha : IsOdd a) (e : E) :
    UnitalMaxGradedTensor.inl (Unitization ℂ A) (Unitization ℂ E) a *
      UnitalMaxGradedTensor.inr (Unitization ℂ A) (Unitization ℂ E) (e : Unitization ℂ E) =
    UnitalMaxGradedTensor.inr (Unitization ℂ A) (Unitization ℂ E)
      ((grading e : E) : Unitization ℂ E) *
        UnitalMaxGradedTensor.inl (Unitization ℂ A) (Unitization ℂ E) a := by
  have h := koszul_odd_left UnitalMaxGradedTensor.koszulCommute_inl_inr ha
    (grading ((e : E) : Unitization ℂ E))
  rw [Grading.grading_grading, grading_inr] at h
  exact h.symm

include hgr in
lemma multRight_mul_multLeft_of_isOdd (a : Unitization ℂ A) (u : U) (ha : IsOdd a) :
    multRight A E hE (grading u) * multLeft A E a = multLeft A E a * multRight A E hE u :=
  extHom_mul_ofIdeal (right A E).toNonUnitalStarAlgHom hE
    (fun p _ hn => mul_mem_subalgebra p hn) dense_span_right_mul
    (UnitalMaxGradedTensor.inl (Unitization ℂ A) (Unitization ℂ E) a) (fun e => grading e) u
    (grading u) (fun e => inl_mul_inr_of_isOdd A E a ha e) (fun e => Subtype.ext (by
      change grading u * ((grading e : E) : U) = ((grading (smulE hE u e) : E) : U)
      rw [hgr, hgr, coe_smulE, map_mul]))

include hgr in
lemma koszul_multLeft_multRight : KoszulCommute (multLeft A E) (multRight A E hE) where
  even_left a u ha := multRight_mul_multLeft_of_isEven A E hE a u ha
  even_right a u hu := by
    induction a using Grading.induction_parity with
    | heven a ha => exact multRight_mul_multLeft_of_isEven A E hE a u ha
    | hodd a ha =>
      exact (congrArg (fun v => multRight A E hE v * multLeft A E a) hu.grading_eq).symm.trans
        (multRight_mul_multLeft_of_isOdd A E hE hgr a u ha)
    | hadd a a' ha ha' =>
      have e : multLeft A E (a + a') = multLeft A E a + multLeft A E a' :=
        map_add (multLeft A E) a a'
      exact (congrArg (fun t => multRight A E hE u * t) e).trans ((mul_add _ _ _).trans
        ((congrArg₂ (· + ·) ha ha').trans ((add_mul _ _ _).symm.trans
          (congrArg (fun t => t * multRight A E hE u) e.symm))))
  odd_odd a u ha hu := by
    have h : multRight A E hE (-u) * multLeft A E a = multLeft A E a * multRight A E hE u :=
      (congrArg (fun v => multRight A E hE v * multLeft A E a) hu.grading_eq).symm.trans
        (multRight_mul_multLeft_of_isOdd A E hE hgr a u ha)
    have h' : multRight A E hE (-u) = -multRight A E hE u := map_neg _ u
    exact (neg_neg _).symm.trans (congrArg Neg.neg ((neg_mul _ _).symm.trans
      ((congrArg (fun t => t * multLeft A E a) h'.symm).trans h)))

/-- The product map `T(Ã, U) → 𝓜(A ⊗̂ E)` of the two multiplier actions. -/
def multLift : UnitalMaxGradedTensor (Unitization ℂ A) U →⋆ₐ[ℂ] Mult (subalgebra A E) :=
  UnitalMaxGradedTensor.lift (multLeft A E) (multRight A E hE)
    (koszul_multLeft_multRight A E hE hgr)

lemma multLift_inl (a : Unitization ℂ A) :
    multLift A E hE hgr (UnitalMaxGradedTensor.inl _ _ a) = multLeft A E a :=
  UnitalMaxGradedTensor.lift_inl _ _ _ a

lemma multLift_inr (u : U) :
    multLift A E hE hgr (UnitalMaxGradedTensor.inr _ _ u) = multRight A E hE u :=
  UnitalMaxGradedTensor.lift_inr _ _ _ u

omit [Grading U] in
lemma multRight_coe (e : E) :
    multRight A E hE (e : U) = ofIdeal (subalgebra A E) (fun p _ hn => mul_mem_subalgebra p hn)
      (right A E e) :=
  extHom_coe _ hE _ _ e

lemma multLift_apply (a : A) (e : E) :
    multLift A E hE hgr (UnitalMaxGradedTensor.inl _ _ (a : Unitization ℂ A) *
      UnitalMaxGradedTensor.inr _ _ (e : U)) = Mult.coeHom (tmul a e) :=
  calc multLift A E hE hgr (UnitalMaxGradedTensor.inl _ _ (a : Unitization ℂ A) *
        UnitalMaxGradedTensor.inr _ _ (e : U))
      = multLift A E hE hgr (UnitalMaxGradedTensor.inl _ _ (a : Unitization ℂ A)) *
          multLift A E hE hgr (UnitalMaxGradedTensor.inr _ _ (e : U)) := map_mul _ _ _
    _ = multLeft A E (a : Unitization ℂ A) * multRight A E hE (e : U) :=
        congrArg₂ (· * ·) (multLift_inl A E hE hgr _) (multLift_inr A E hE hgr _)
    _ = ofIdeal (subalgebra A E) (fun p _ hn => mul_mem_subalgebra p hn) (left A E a) *
          ofIdeal (subalgebra A E) (fun p _ hn => mul_mem_subalgebra p hn) (right A E e) :=
        congrArg (fun t => multLeft A E (a : Unitization ℂ A) * t) (multRight_coe A E hE e)
    _ = ofIdeal (subalgebra A E) (fun p _ hn => mul_mem_subalgebra p hn)
          (left A E a * right A E e) := (map_mul _ _ _).symm
    _ = Mult.coeHom (tmul a e) := ofIdeal_coe _ _ (tmul a e)

end MultHoms

/-! ### Homogeneous elements and signs -/

section Signs

/-- `x` is homogeneous: `ε(x) = s x` with `s = ±1`. -/
def HomSign (x : A) : Prop := ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ grading x = s • x

lemma HomSign.of_isEven {x : A} (h : IsEven x) : HomSign x :=
  ⟨1, Or.inl rfl, h.grading_eq.trans (one_smul ℂ x).symm⟩

lemma HomSign.of_isOdd {x : A} (h : IsOdd x) : HomSign x :=
  ⟨-1, Or.inr rfl, h.grading_eq.trans (by rw [neg_smul, one_smul])⟩

/-- The graded flip on eigenvectors of the gradings: the Koszul sign is
`(1 + s + t - s t) / 2`. -/
lemma comm_tmul_of_sign {s t : ℂ} {a : A} {b : B} (ha : grading a = s • a)
    (hb : grading b = t • b) :
    comm A B (tmul a b) = ((1 + s + t - s * t) / 2) • tmul b a := by
  rw [comm_tmul, ha, Grading.evenPart, Grading.oddPart, hb]
  simp only [smul_tmul, tmul_smul, add_tmul, sub_eq_add_neg, neg_tmul]
  module

lemma grading_tmul_of_sign {s t : ℂ} {a : A} {b : B} (ha : grading a = s • a)
    (hb : grading b = t • b) : grading (tmul a b) = (s * t) • tmul a b := by
  rw [grading_tmul, ha, hb, smul_tmul, tmul_smul, smul_smul]

/-- A graded ⋆-homomorphism with a two-sided inverse is bijective. -/
lemma bijective_of_comp_eq_id {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    [NonUnitalCStarAlgebra Y] [Grading Y] (f : X →⋆ᵍ Y) (g : Y →⋆ᵍ X)
    (h1 : g.comp f = GradedHom.id X) (h2 : f.comp g = GradedHom.id Y) : Function.Bijective f :=
  Function.bijective_iff_has_inverse.mpr ⟨g, fun z => DFunLike.congr_fun h1 z,
    fun z => DFunLike.congr_fun h2 z⟩

/-- `(σ ⊗̂ id) ∘ (σ ⊗̂ id) = id`. -/
lemma map_comm_id_comp (C : Type*) [NonUnitalCStarAlgebra C] [Grading C] :
    (map (comm B A) (GradedHom.id C)).comp (map (comm A B) (GradedHom.id C)) = GradedHom.id _ :=
  hom_ext fun z c => (GradedHom.comp_apply _ _ _).trans
    (((congrArg (map (comm B A) (GradedHom.id C))
      (map_tmul (comm A B) (GradedHom.id C) z c)).trans
      ((map_tmul (comm B A) (GradedHom.id C) (comm A B z) c).trans
        (congrArg (fun t => tmul t c) (DFunLike.congr_fun (comm_comp_comm A B) z)))).trans
      (GradedHom.id_apply _).symm)

variable (A B) in
/-- `σ ⊗̂ id` is bijective. -/
lemma map_comm_id_bijective (C : Type*) [NonUnitalCStarAlgebra C] [Grading C] :
    Function.Bijective (map (comm A B) (GradedHom.id C)) :=
  bijective_of_comp_eq_id _ _ (map_comm_id_comp C) (map_comm_id_comp C)

end Signs

/-! ### Associativity and regrouping -/

section Assoc

variable (A B) (C : Type uC) [NonUnitalCStarAlgebra C] [Grading C]

variable {A B C} in
/-- Graded ⋆-homomorphisms out of `A ⊗̂ (B ⊗̂ C)` are determined by their values on the
elementary tensors `a ⊗̂ (b ⊗̂ c)`. -/
theorem hom_ext_right {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    {F G : MaxGradedTensor A (MaxGradedTensor B C) →⋆ᵍ E}
    (h : ∀ a b c, F (tmul a (tmul b c)) = G (tmul a (tmul b c))) : F = G :=
  hom_ext fun a z => eq_tmul_of_dense_right F.toNonUnitalStarAlgHom G.toNonUnitalStarAlgHom a
    dense_span_tmul (fun _ hy => by obtain ⟨⟨b, c⟩, rfl⟩ := hy; exact h a b c) z

variable {A B C} in
/-- ⋆-homomorphisms out of `(A ⊗̂ B) ⊗̂ C` are determined by their values on the elementary
tensors `(a ⊗̂ b) ⊗̂ c`. -/
theorem starHom_ext_left {E : Type*} [NonUnitalCStarAlgebra E]
    {F G : MaxGradedTensor (MaxGradedTensor A B) C →⋆ₙₐ[ℂ] E}
    (h : ∀ a b c, F (tmul (tmul a b) c) = G (tmul (tmul a b) c)) : F = G :=
  lift_unique F G fun z c => eq_tmul_of_dense_left F G c
    dense_span_tmul (fun _ hy => by obtain ⟨⟨a, b⟩, rfl⟩ := hy; exact h a b c) z

variable {A B C} in
/-- Graded ⋆-homomorphisms out of `(A ⊗̂ B) ⊗̂ C` are determined by their values on the
elementary tensors `(a ⊗̂ b) ⊗̂ c`. -/
theorem hom_ext_left {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    {F G : MaxGradedTensor (MaxGradedTensor A B) C →⋆ᵍ E}
    (h : ∀ a b c, F (tmul (tmul a b) c) = G (tmul (tmul a b) c)) : F = G :=
  hom_ext fun z c => eq_tmul_of_dense_left F.toNonUnitalStarAlgHom G.toNonUnitalStarAlgHom c
    dense_span_tmul (fun _ hy => by obtain ⟨⟨a, b⟩, rfl⟩ := hy; exact h a b c) z

/-! #### The map `(A ⊗̂ B) ⊗̂ C → A ⊗̂ (B ⊗̂ C)` -/

variable {A B C} in
/-- A ⋆-homomorphism `A ⊗̂ B → 𝓜(N)` whose values on `a ⊗̂ b` (for `a` in a set with dense
span) lie in `N` takes all its values in `N`. -/
lemma exists_coeHom_eq_of_tmul {N : Type*} [NonUnitalCStarAlgebra N]
    (F : MaxGradedTensor A B →⋆ₙₐ[ℂ] MultiplierExt.Mult N) {s : Set A}
    (hs : Dense (Submodule.span ℂ s : Set A))
    (h : ∀ a ∈ s, ∀ b, ∃ n, MultiplierExt.Mult.coeHom n = F (tmul a b))
    (z : MaxGradedTensor A B) : ∃ n, MultiplierExt.Mult.coeHom n = F z := by
  have hcl : IsClosed ((MultiplierExt.Mult.coeHom (N := N)).range :
      Set (MultiplierExt.Mult N)) := by
    rw [NonUnitalStarAlgHom.coe_range]; exact MultiplierExt.Mult.isClosed_range_coeHom
  exact (NonUnitalStarAlgHom.mem_range _).mp
    (mem_of_tmul_mem_of_dense F _ hcl hs
      (fun a ha b => (NonUnitalStarAlgHom.mem_range _).mpr (h a ha b)) z)

/-- The inclusion `A ⊗̂ B → T(Ã, B̃) → T(T(Ã, B̃), C̃)`. -/
def nestLeft : MaxGradedTensor A B →⋆ᵍ UnitalMaxGradedTensor (Amb A B) (Unitization ℂ C) where
  toNonUnitalStarAlgHom :=
    (UnitalMaxGradedTensor.inl (Amb A B) (Unitization ℂ C)).toNonUnitalStarAlgHom.comp valHom
  map_grading' z := (UnitalMaxGradedTensor.grading_inl (z : Amb A B)).symm

/-- The inclusion `C → C̃ → T(T(Ã, B̃), C̃)`. -/
def nestRight : C →⋆ᵍ UnitalMaxGradedTensor (Amb A B) (Unitization ℂ C) where
  toNonUnitalStarAlgHom :=
    (UnitalMaxGradedTensor.inr (Amb A B) (Unitization ℂ C)).toNonUnitalStarAlgHom.comp
      (Unitization.inrNonUnitalStarAlgHom ℂ C)
  map_grading' c := by
    change UnitalMaxGradedTensor.inr _ _ ((grading c : C) : Unitization ℂ C) =
      grading (UnitalMaxGradedTensor.inr _ _ (c : Unitization ℂ C))
    rw [UnitalMaxGradedTensor.grading_inr, grading_inr]

lemma gradedCommute_nest : GradedHom.GradedCommute (nestLeft A B C) (nestRight A B C) where
  even_left _ _ hz :=
    UnitalMaxGradedTensor.koszulCommute_inl_inr.even_left _ _ (congrArg Subtype.val hz)
  even_right _ _ hc :=
    UnitalMaxGradedTensor.koszulCommute_inl_inr.even_right _ _ (isEven_inr.mpr hc)
  odd_odd _ _ hz hc :=
    UnitalMaxGradedTensor.koszulCommute_inl_inr.odd_odd _ _ (congrArg Subtype.val hz)
      (isOdd_inr.mpr hc)

/-- The multiplier action of `T(Ã, T(B̃, C̃))` on `A ⊗̂ (B ⊗̂ C)`. -/
def nestMult : UnitalMaxGradedTensor (Unitization ℂ A) (Amb B C) →⋆ₐ[ℂ]
    MultiplierExt.Mult (subalgebra A (subalgebra B C)) :=
  multLift A (subalgebra B C) (fun u _ he => mul_mem_subalgebra u he) fun _ => rfl

lemma nestMult_apply (a : A) (b : B) (c : C) :
    nestMult A B C (UnitalMaxGradedTensor.inl _ _ (a : Unitization ℂ A) *
      UnitalMaxGradedTensor.inr _ _
        (UnitalMaxGradedTensor.inl _ _ (b : Unitization ℂ B) *
          UnitalMaxGradedTensor.inr _ _ (c : Unitization ℂ C))) =
      MultiplierExt.Mult.coeHom (tmul a (tmul b c)) :=
  multLift_apply A (subalgebra B C) (fun u _ he => mul_mem_subalgebra u he) (fun _ => rfl) a
    (tmul b c)

/-- The ⋆-homomorphism `(A ⊗̂ B) ⊗̂ C → 𝓜(A ⊗̂ (B ⊗̂ C))`, `(a ⊗̂ b) ⊗̂ c ↦ a ⊗̂ (b ⊗̂ c)`. -/
def assocAux : MaxGradedTensor (MaxGradedTensor A B) C →⋆ₙₐ[ℂ]
    MultiplierExt.Mult (subalgebra A (subalgebra B C)) :=
  ((nestMult A B C).toNonUnitalStarAlgHom.comp
    (unitalAssoc (Unitization ℂ A) (Unitization ℂ B)
      (Unitization ℂ C)).toNonUnitalStarAlgHom).comp
    (lift (nestLeft A B C) (nestRight A B C) (gradedCommute_nest A B C)).toNonUnitalStarAlgHom

lemma assocAux_tmul (a : A) (b : B) (c : C) :
    assocAux A B C (tmul (tmul a b) c) = MultiplierExt.Mult.coeHom (tmul a (tmul b c)) := by
  have h1 : lift (nestLeft A B C) (nestRight A B C) (gradedCommute_nest A B C)
      (tmul (tmul a b) c) =
      UnitalMaxGradedTensor.inl _ _
        (UnitalMaxGradedTensor.inl _ _ (a : Unitization ℂ A) *
          UnitalMaxGradedTensor.inr _ _ (b : Unitization ℂ B)) *
        UnitalMaxGradedTensor.inr _ _ (c : Unitization ℂ C) :=
    lift_tmul _ _ _ (tmul a b) c
  exact (congrArg (fun t => nestMult A B C (unitalAssoc (Unitization ℂ A) (Unitization ℂ B)
    (Unitization ℂ C) t)) h1).trans
    ((congrArg (nestMult A B C) (unitalAssoc_apply _ _ _)).trans (nestMult_apply A B C a b c))

lemma assocAux_mem_range (z : MaxGradedTensor (MaxGradedTensor A B) C) :
    ∃ n, MultiplierExt.Mult.coeHom n = assocAux A B C z :=
  exists_coeHom_eq_of_tmul (assocAux A B C) dense_span_tmul (fun _ hy c => by
    obtain ⟨⟨a, b⟩, rfl⟩ := hy
    exact ⟨tmul a (tmul b c), (assocAux_tmul A B C a b c).symm⟩) z

/-- The associativity map as a ⋆-homomorphism. -/
def assocStarHom : MaxGradedTensor (MaxGradedTensor A B) C →⋆ₙₐ[ℂ]
    MaxGradedTensor A (MaxGradedTensor B C) :=
  MultiplierExt.factor MultiplierExt.Mult.coeHom MultiplierExt.Mult.coeHom_injective
    (assocAux A B C) (assocAux_mem_range A B C)

lemma assocStarHom_tmul (a : A) (b : B) (c : C) :
    assocStarHom A B C (tmul (tmul a b) c) = tmul a (tmul b c) :=
  MultiplierExt.Mult.coeHom_injective
    ((MultiplierExt.factor_spec _ _ _ _ _).trans (assocAux_tmul A B C a b c))

variable {A B C} in
lemma grading_tmul_tmul_left (a : A) (b : B) (c : C) :
    grading (tmul (tmul a b) c) = tmul (tmul (grading a) (grading b)) (grading c) :=
  (grading_tmul (tmul a b) c).trans (congrArg (fun t => tmul t (grading c)) (grading_tmul a b))

variable {A B C} in
lemma grading_tmul_tmul_right (a : A) (b : B) (c : C) :
    grading (tmul a (tmul b c)) = tmul (grading a) (tmul (grading b) (grading c)) :=
  (grading_tmul a (tmul b c)).trans (congrArg (fun t => tmul (grading a) t) (grading_tmul b c))

/-- The associativity map `(A ⊗̂ B) ⊗̂ C → A ⊗̂ (B ⊗̂ C)`. -/
def assocHom : MaxGradedTensor (MaxGradedTensor A B) C →⋆ᵍ
    MaxGradedTensor A (MaxGradedTensor B C) where
  toNonUnitalStarAlgHom := assocStarHom A B C
  map_grading' z := DFunLike.congr_fun (starHom_ext_left
    (F := (assocStarHom A B C).comp
      (grading : MaxGradedTensor (MaxGradedTensor A B) C →⋆ₙₐ[ℂ] _))
    (G := (grading : MaxGradedTensor A (MaxGradedTensor B C) →⋆ₙₐ[ℂ] _).comp
      (assocStarHom A B C))
    fun a b c => (congrArg (assocStarHom A B C) (grading_tmul_tmul_left a b c)).trans
      ((assocStarHom_tmul A B C _ _ _).trans ((grading_tmul_tmul_right a b c).symm.trans
        (congrArg grading (assocStarHom_tmul A B C a b c).symm)))) z

lemma assocHom_tmul (a : A) (b : B) (c : C) :
    assocHom A B C (tmul (tmul a b) c) = tmul a (tmul b c) :=
  assocStarHom_tmul A B C a b c

/-! #### The inverse, by conjugating with flips -/

/-- The order reversal `A ⊗̂ (B ⊗̂ C) → (C ⊗̂ B) ⊗̂ A`, a composite of graded flips. -/
def rev : MaxGradedTensor A (MaxGradedTensor B C) →⋆ᵍ MaxGradedTensor (MaxGradedTensor C B) A :=
  (map (comm B C) (GradedHom.id A)).comp (comm A (MaxGradedTensor B C))

lemma rev_bijective : Function.Bijective (rev A B C) :=
  (map_comm_id_bijective B C A).comp (comm_bijective A (MaxGradedTensor B C))

/-- The Koszul sign `(-1)^{∂a(∂b+∂c)} (-1)^{∂b ∂c}` of `rev` on eigenvectors with eigenvalues
`s, t, u = ±1` of the gradings. -/
def revSign (s t u : ℂ) : ℂ := ((1 + s + t * u - s * (t * u)) / 2) * ((1 + t + u - t * u) / 2)

lemma revSign_mul {s t u : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hu : u = 1 ∨ u = -1) : revSign s t u * revSign u t s = 1 := by
  unfold revSign
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num

variable {A B C} in
lemma rev_tmul_of_sign {s t u : ℂ} {a : A} {b : B} {c : C} (ha : grading a = s • a)
    (hb : grading b = t • b) (hc : grading c = u • c) :
    rev A B C (tmul a (tmul b c)) = revSign s t u • tmul (tmul c b) a := by
  have e1 : comm A (MaxGradedTensor B C) (tmul a (tmul b c)) =
      ((1 + s + t * u - s * (t * u)) / 2) • tmul (tmul b c) a :=
    comm_tmul_of_sign ha (grading_tmul_of_sign hb hc)
  have e2 : comm B C (tmul b c) = ((1 + t + u - t * u) / 2) • tmul c b := comm_tmul_of_sign hb hc
  have e3 : map (comm B C) (GradedHom.id A) (tmul (tmul b c) a) =
      ((1 + t + u - t * u) / 2) • tmul (tmul c b) a :=
    (map_tmul (comm B C) (GradedHom.id A) (tmul b c) a).trans
      ((congrArg (fun x : MaxGradedTensor C B => tmul x (GradedHom.id A a)) e2).trans
        (smul_tmul ((1 + t + u - t * u) / 2) (tmul c b) a))
  calc rev A B C (tmul a (tmul b c))
      = map (comm B C) (GradedHom.id A) (comm A (MaxGradedTensor B C) (tmul a (tmul b c))) :=
        GradedHom.comp_apply _ _ _
    _ = map (comm B C) (GradedHom.id A)
          (((1 + s + t * u - s * (t * u)) / 2) • tmul (tmul b c) a) :=
        congrArg (map (comm B C) (GradedHom.id A)) e1
    _ = ((1 + s + t * u - s * (t * u)) / 2) •
          map (comm B C) (GradedHom.id A) (tmul (tmul b c) a) :=
        map_smul (map (comm B C) (GradedHom.id A)) _ (tmul (tmul b c) a)
    _ = ((1 + s + t * u - s * (t * u)) / 2) • (((1 + t + u - t * u) / 2) • tmul (tmul c b) a) :=
        congrArg (fun x : MaxGradedTensor (MaxGradedTensor C B) A =>
          ((1 + s + t * u - s * (t * u)) / 2) • x) e3
    _ = revSign s t u • tmul (tmul c b) a := smul_smul _ _ _

/-- The inverse of the associativity map: `rev ∘ assoc ∘ rev`. -/
def assocInv : MaxGradedTensor A (MaxGradedTensor B C) →⋆ᵍ
    MaxGradedTensor (MaxGradedTensor A B) C :=
  ((rev C B A).comp (assocHom C B A)).comp (rev A B C)

variable {A B C} in
lemma assocInv_tmul_of_sign {s t u : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hu : u = 1 ∨ u = -1) {a : A} {b : B} {c : C} (ha : grading a = s • a)
    (hb : grading b = t • b) (hc : grading c = u • c) :
    assocInv A B C (tmul a (tmul b c)) = tmul (tmul a b) c :=
  calc assocInv A B C (tmul a (tmul b c))
      = rev C B A (assocHom C B A (rev A B C (tmul a (tmul b c)))) := rfl
    _ = rev C B A (assocHom C B A (revSign s t u • tmul (tmul c b) a)) :=
        congrArg (fun x : MaxGradedTensor (MaxGradedTensor C B) A =>
          rev C B A (assocHom C B A x)) (rev_tmul_of_sign ha hb hc)
    _ = rev C B A (revSign s t u • assocHom C B A (tmul (tmul c b) a)) :=
        congrArg (rev C B A) (map_smul (assocHom C B A) (revSign s t u) (tmul (tmul c b) a))
    _ = revSign s t u • rev C B A (assocHom C B A (tmul (tmul c b) a)) :=
        map_smul (rev C B A) (revSign s t u) (assocHom C B A (tmul (tmul c b) a))
    _ = revSign s t u • rev C B A (tmul c (tmul b a)) :=
        congrArg (fun x : MaxGradedTensor C (MaxGradedTensor B A) => revSign s t u • rev C B A x)
          (assocHom_tmul C B A c b a)
    _ = revSign s t u • (revSign u t s • tmul (tmul a b) c) :=
        congrArg (fun x : MaxGradedTensor (MaxGradedTensor A B) C => revSign s t u • x)
          (rev_tmul_of_sign hc hb ha)
    _ = (revSign s t u * revSign u t s) • tmul (tmul a b) c := smul_smul _ _ _
    _ = (1 : ℂ) • tmul (tmul a b) c :=
        congrArg (fun r : ℂ => r • tmul (tmul a b) c) (revSign_mul hs ht hu)
    _ = tmul (tmul a b) c := one_smul ℂ _

variable {A B C} in
lemma assocInv_tmul_of_homSign {a : A} {b : B} {c : C} (ha : HomSign a) (hb : HomSign b)
    (hc : HomSign c) : assocInv A B C (tmul a (tmul b c)) = tmul (tmul a b) c := by
  obtain ⟨s, hs, ha⟩ := ha
  obtain ⟨t, ht, hb⟩ := hb
  obtain ⟨u, hu, hc⟩ := hc
  exact assocInv_tmul_of_sign hs ht hu ha hb hc

variable {A B C} in
lemma assocInv_tmul (a : A) (b : B) (c : C) :
    assocInv A B C (tmul a (tmul b c)) = tmul (tmul a b) c := by
  have h1 : ∀ (a : A) (b : B), HomSign a → HomSign b → ∀ c : C,
      assocInv A B C (tmul a (tmul b c)) = tmul (tmul a b) c := by
    intro a b ha hb c
    induction c using Grading.induction_parity with
    | heven c hc => exact assocInv_tmul_of_homSign ha hb (HomSign.of_isEven hc)
    | hodd c hc => exact assocInv_tmul_of_homSign ha hb (HomSign.of_isOdd hc)
    | hadd c c' hc hc' =>
      have e1 : tmul a (tmul b (c + c')) = tmul a (tmul b c) + tmul a (tmul b c') :=
        (congrArg (tmul a) (tmul_add b c c')).trans (tmul_add a _ _)
      exact (congrArg _ e1).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hc hc').trans (tmul_add (tmul a b) c c').symm))
  have h2 : ∀ a : A, HomSign a → ∀ (b : B) (c : C),
      assocInv A B C (tmul a (tmul b c)) = tmul (tmul a b) c := by
    intro a ha b c
    induction b using Grading.induction_parity with
    | heven b hb => exact h1 a b ha (HomSign.of_isEven hb) c
    | hodd b hb => exact h1 a b ha (HomSign.of_isOdd hb) c
    | hadd b b' hb hb' =>
      have e1 : tmul a (tmul (b + b') c) = tmul a (tmul b c) + tmul a (tmul b' c) :=
        (congrArg (tmul a) (add_tmul b b' c)).trans (tmul_add a _ _)
      have e2 : tmul (tmul a (b + b')) c = tmul (tmul a b) c + tmul (tmul a b') c :=
        (congrArg (fun t => tmul t c) (tmul_add a b b')).trans (add_tmul _ _ c)
      exact (congrArg _ e1).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hb hb').trans e2.symm))
  induction a using Grading.induction_parity with
  | heven a ha => exact h2 a (HomSign.of_isEven ha) b c
  | hodd a ha => exact h2 a (HomSign.of_isOdd ha) b c
  | hadd a a' ha ha' =>
    have e1 : tmul (a + a') (tmul b c) = tmul a (tmul b c) + tmul a' (tmul b c) :=
      add_tmul a a' _
    have e2 : tmul (tmul (a + a') b) c = tmul (tmul a b) c + tmul (tmul a' b) c :=
      (congrArg (fun t => tmul t c) (add_tmul a a' b)).trans (add_tmul _ _ c)
    exact (congrArg _ e1).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) ha ha').trans e2.symm))

lemma assocInv_comp_assocHom : (assocInv A B C).comp (assocHom A B C) = GradedHom.id _ :=
  hom_ext_left fun a b c => (GradedHom.comp_apply _ _ _).trans
    (((congrArg (assocInv A B C) (assocHom_tmul A B C a b c)).trans (assocInv_tmul a b c)).trans
      (GradedHom.id_apply _).symm)

lemma assocHom_comp_assocInv : (assocHom A B C).comp (assocInv A B C) = GradedHom.id _ :=
  hom_ext_right fun a b c => (GradedHom.comp_apply _ _ _).trans
    (((congrArg (assocHom A B C) (assocInv_tmul a b c)).trans (assocHom_tmul A B C a b c)).trans
      (GradedHom.id_apply _).symm)

lemma assocHom_bijective : Function.Bijective (assocHom A B C) :=
  bijective_of_comp_eq_id _ _ (assocInv_comp_assocHom A B C) (assocHom_comp_assocInv A B C)

lemma assocInv_bijective : Function.Bijective (assocInv A B C) :=
  bijective_of_comp_eq_id _ _ (assocHom_comp_assocInv A B C) (assocInv_comp_assocHom A B C)

/-- The regrouping map `A ⊗̂ (B ⊗̂ C) → B ⊗̂ (A ⊗̂ C)`: reassociate, flip the first two factors,
reassociate back. -/
def leftCommHom : MaxGradedTensor A (MaxGradedTensor B C) →⋆ᵍ
    MaxGradedTensor B (MaxGradedTensor A C) :=
  ((assocHom B A C).comp (map (comm A B) (GradedHom.id C))).comp (assocInv A B C)

lemma leftCommHom_tmul (a : A) (b : B) (c : C) :
    leftCommHom A B C (tmul a (tmul b c)) =
      tmul (Grading.evenPart b) (tmul a c) +
        tmul (Grading.oddPart b) (tmul (grading a) c) :=
  calc leftCommHom A B C (tmul a (tmul b c))
      = assocHom B A C (map (comm A B) (GradedHom.id C) (assocInv A B C (tmul a (tmul b c)))) :=
        rfl
    _ = assocHom B A C (map (comm A B) (GradedHom.id C) (tmul (tmul a b) c)) :=
        congrArg _ (congrArg _ (assocInv_tmul a b c))
    _ = assocHom B A C (tmul (comm A B (tmul a b)) c) := congrArg _ (map_tmul _ _ _ _)
    _ = assocHom B A C (tmul (tmul (Grading.evenPart b) a) c +
          tmul (tmul (Grading.oddPart b) (grading a)) c) :=
        congrArg _ ((congrArg (fun t => tmul t c) (comm_tmul a b)).trans (add_tmul _ _ c))
    _ = assocHom B A C (tmul (tmul (Grading.evenPart b) a) c) +
          assocHom B A C (tmul (tmul (Grading.oddPart b) (grading a)) c) := map_add _ _ _
    _ = _ := congrArg₂ (· + ·) (assocHom_tmul B A C _ _ _) (assocHom_tmul B A C _ _ _)

lemma leftCommHom_bijective : Function.Bijective (leftCommHom A B C) :=
  ((assocHom_bijective B A C).comp (map_comm_id_bijective A B C)).comp (assocInv_bijective A B C)

/-- Vault `maximal_graded_tensor_product_associativity` (`R⁻¹ ∘ L`). -/
theorem exists_assoc :
    ∃ α : MaxGradedTensor (MaxGradedTensor A B) C →⋆ᵍ
        MaxGradedTensor A (MaxGradedTensor B C),
      (∀ a b c, α (tmul (tmul a b) c) = tmul a (tmul b c)) ∧ Function.Bijective α :=
  ⟨assocHom A B C, assocHom_tmul A B C, assocHom_bijective A B C⟩

/-- The **associativity isomorphism** `(A ⊗̂ B) ⊗̂ C ≅ A ⊗̂ (B ⊗̂ C)`. -/
def assoc : MaxGradedTensor (MaxGradedTensor A B) C →⋆ᵍ
    MaxGradedTensor A (MaxGradedTensor B C) :=
  (exists_assoc A B C).choose

/-- Vault `maximal_graded_tensor_product_associativity` (`G_{A,B,C}`). -/
theorem exists_leftComm :
    ∃ G : MaxGradedTensor A (MaxGradedTensor B C) →⋆ᵍ
        MaxGradedTensor B (MaxGradedTensor A C),
      (∀ a b c, G (tmul a (tmul b c)) =
        tmul (Grading.evenPart b) (tmul a c) +
          tmul (Grading.oddPart b) (tmul (grading a) c)) ∧ Function.Bijective G :=
  ⟨leftCommHom A B C, leftCommHom_tmul A B C, leftCommHom_bijective A B C⟩

/-- The **signed regrouping** `G_{A,B,C} : A ⊗̂ (B ⊗̂ C) ≅ B ⊗̂ (A ⊗̂ C)`,
`a ⊗̂ (b ⊗̂ c) ↦ (-1)^{∂a ∂b} b ⊗̂ (a ⊗̂ c)` on homogeneous elements. -/
def leftComm : MaxGradedTensor A (MaxGradedTensor B C) →⋆ᵍ
    MaxGradedTensor B (MaxGradedTensor A C) :=
  (exists_leftComm A B C).choose

variable {A B C}

@[simp] lemma assoc_tmul (a : A) (b : B) (c : C) :
    assoc A B C (tmul (tmul a b) c) = tmul a (tmul b c) :=
  (exists_assoc A B C).choose_spec.1 a b c

lemma leftComm_tmul (a : A) (b : B) (c : C) :
    leftComm A B C (tmul a (tmul b c)) =
      tmul (Grading.evenPart b) (tmul a c) +
        tmul (Grading.oddPart b) (tmul (grading a) c) :=
  (exists_leftComm A B C).choose_spec.1 a b c

variable (A B C) in
lemma assoc_bijective : Function.Bijective (assoc A B C) :=
  (exists_assoc A B C).choose_spec.2

variable (A B C) in
lemma leftComm_bijective : Function.Bijective (leftComm A B C) :=
  (exists_leftComm A B C).choose_spec.2

variable (A B C) in
/-- `G_{B,A,C} ∘ G_{A,B,C} = id`. -/
theorem leftComm_comp_leftComm :
    (leftComm B A C).comp (leftComm A B C) = GradedHom.id _ :=
  hom_ext_right fun a b c =>
    calc leftComm B A C (leftComm A B C (tmul a (tmul b c)))
        = leftComm B A C (tmul (Grading.evenPart b) (tmul a c) +
            tmul (Grading.oddPart b) (tmul (grading a) c)) :=
          congrArg (leftComm B A C) (leftComm_tmul a b c)
      _ = leftComm B A C (tmul (Grading.evenPart b) (tmul a c)) +
            leftComm B A C (tmul (Grading.oddPart b) (tmul (grading a) c)) := map_add _ _ _
      _ = (tmul (Grading.evenPart a) (tmul (Grading.evenPart b) c) +
            tmul (Grading.oddPart a) (tmul (grading (Grading.evenPart b)) c)) +
          (tmul (Grading.evenPart (grading a)) (tmul (Grading.oddPart b) c) +
            tmul (Grading.oddPart (grading a)) (tmul (grading (Grading.oddPart b)) c)) :=
          congrArg₂ (· + ·) (leftComm_tmul _ _ _) (leftComm_tmul _ _ _)
      _ = (tmul (Grading.evenPart a) (tmul (Grading.evenPart b) c) +
            tmul (Grading.oddPart a) (tmul (Grading.evenPart b) c)) +
          (tmul (Grading.evenPart (grading a)) (tmul (Grading.oddPart b) c) +
            tmul (Grading.oddPart (grading a)) (-tmul (Grading.oddPart b) c)) :=
          congrArg₂ (· + ·)
            (congrArg (fun t => tmul (Grading.evenPart a) (tmul (Grading.evenPart b) c) +
              tmul (Grading.oddPart a) t) (tmul_grading_evenPart b c))
            (congrArg (fun t => tmul (Grading.evenPart (grading a)) (tmul (Grading.oddPart b) c) +
              tmul (Grading.oddPart (grading a)) t) (tmul_grading_oddPart b c))
      _ = tmul a (tmul (Grading.evenPart b) c + tmul (Grading.oddPart b) c) :=
          tmul_parity_sum a _ _
      _ = tmul a (tmul b c) := congrArg (tmul a) (tmul_evenPart_add_tmul_oddPart b c)

end Assoc

end MaxGradedTensor

end HilbertModules

end IndexTheory

end
