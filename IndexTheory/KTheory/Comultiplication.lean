/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.SpectralGenerators
public import IndexTheory.CStarAlgebra.MaxGradedTensor
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart

@[expose] public section

/-!
# The spectral comultiplication and graded sums

Vault: `definitions/spectral_comultiplication.md`,
`statements/spectral_comultiplication_existence.md` (with proof),
`definitions/graded_sum_of_homomorphisms.md`, `statements/graded_sum_existence.md`,
`statements/graded_sum_properties.md` (parts 4–7), `statements/scalar_clifford_homomorphisms.md`.

**Functional calculus for a graded-commuting pair.** Let `ρ₁, ρ₂ : 𝒮 → D` be graded
⋆-homomorphisms with graded-commuting images. Following the vault's existence proof put
`U = ρ₁(u) ρ₂(u)`, `V = ρ₁(v) ρ₂(u) + ρ₁(u) ρ₂(v)`. These are commuting self-adjoint elements,
`U = y²` for a self-adjoint `y`, and `V² = h(U)` for `h(s) = -s² log s`: indeed
`ρ₁(v)² = h(ρ₁(u))` (as `v² = h ∘ u`), and `h(ab) = h(a) b² + a² h(b)` for commuting self-adjoint
`a, b` (two-variable functional calculus at the normal element `a + i b`). Hence the normal element
`Z = U + i V` has quasispectrum in the curve `Γ`, and `χ(f) = cfcₙ (Gfun f) Z` is a graded
⋆-homomorphism with `χ(u) = U`, `χ(v) = V` (`GradedSumCfc.gsum`).

**The comultiplication.** Applied to the factor maps of `𝒮 ⊗̂ 𝒮` this gives
`Δ : 𝒮 → 𝒮 ⊗̂ 𝒮` with `Δ(u) = u ⊗̂ u`, `Δ(v) = v ⊗̂ u + u ⊗̂ v`, unique by the generators
(`comul`, with notation `Δ`; `comul_u`, `comul_v`, `comul_unique`); the image lies in `𝒮 ⊗̂ 𝒮`
since `u, v` generate.

**Graded sums.** `φ ⋆ ψ = m_{φ,ψ} ∘ Δ` (`gradedSum`), with `(φ ⋆ ψ)(u) = φ(u) ψ(u)` and
`(φ ⋆ ψ)(v) = φ(v) ψ(u) + φ(u) ψ(v)`; images in closed ideals, continuity and decay of families
(vault `graded_sum_properties`, parts 5–7) are inherited from `MaxGradedTensor`; the unit property
`φ ⋆ ε = φ` (part 4) follows from the generators.

**Scalar Clifford homomorphisms** `ψ_s(f) = f₀(s) + f₁(s) X` for an odd self-adjoint unitary `X`
(`scalarClifford`).
-/

open scoped ComplexStarModule Topology

open Filter Complex

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules SpectralAlgebra MaxGradedTensor

/-! ### `h` as a complex function -/

/-- `z ↦ h(re z)`. -/
def hC (z : ℂ) : ℂ := (hfun z.re : ℂ)

@[fun_prop] lemma continuous_hC : Continuous hC :=
  continuous_ofReal.comp (continuous_hfun.comp continuous_re)

@[simp] lemma hC_zero : hC 0 = 0 := by simp [hC]

lemma hC_ofReal (s : ℝ) : hC s = (hfun s : ℂ) := by simp [hC]

/-- Evaluation at `x` as a ⋆-homomorphism `𝒮 → ℂ`. -/
def evalAt (x : ℝ) : 𝒮 →⋆ₙₐ[ℂ] ℂ where
  toFun f := f x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

lemma mul_comm_𝒮 (f g : 𝒮) : f * g = g * f := by ext x; simp [mul_comm]

lemma isStarNormal_𝒮 (f : 𝒮) : IsStarNormal f := ⟨mul_comm_𝒮 _ _⟩

lemma isSelfAdjoint_u : IsSelfAdjoint u := star_u

/-- `h ∘ u = v²` in `𝒮`, computed pointwise through the characters `evalAt x`. -/
lemma cfcₙ_hC_u : cfcₙ hC u = v * v := by
  have hu : IsStarNormal u := isStarNormal_𝒮 u
  ext x
  have h := (evalAt x).map_cfcₙ hC u (hφ := (evalAt x).continuous_of_cstar)
    (hφa := (⟨mul_comm _ _⟩ : IsStarNormal (u x)))
  change evalAt x (cfcₙ hC u) = (v * v) x
  rw [h, cfcₙ_eq_cfc]
  change cfc hC (algebraMap ℂ ℂ (u x)) = _
  rw [cfc_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, SpectralAlgebra.mul_apply,
    u_apply, v_apply, hC_ofReal, hfun_exp, ofReal_pow, sq]

/-! ### The functional calculus of a graded-commuting pair -/

namespace GradedSumCfc

variable {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] (ρ₁ ρ₂ : 𝒮 →⋆ᵍ D)

/-- `U = ρ₁(u) ρ₂(u)`. -/
def U : D := ρ₁ u * ρ₂ u

/-- `V = ρ₁(v) ρ₂(u) + ρ₁(u) ρ₂(v)`. -/
def V : D := ρ₁ v * ρ₂ u + ρ₁ u * ρ₂ v

/-- `Z = U + i V`. -/
def Z : D := U ρ₁ ρ₂ + I • V ρ₁ ρ₂

lemma continuous_gradedHom (ρ : 𝒮 →⋆ᵍ D) : Continuous ρ :=
  (ρ.toNonUnitalStarAlgHom).continuous_of_cstar

lemma map_comm (ρ : 𝒮 →⋆ᵍ D) (f g : 𝒮) : ρ f * ρ g = ρ g * ρ f := by
  rw [← map_mul, ← map_mul, mul_comm_𝒮]

lemma isSelfAdjoint_map (ρ : 𝒮 →⋆ᵍ D) {f : 𝒮} (hf : star f = f) : IsSelfAdjoint (ρ f) := by
  rw [IsSelfAdjoint, ← map_star, hf]

variable {ρ₁ ρ₂} (hc : GradedHom.GradedCommute ρ₁ ρ₂)
include hc

lemma isSelfAdjoint_U : IsSelfAdjoint (U ρ₁ ρ₂) := by
  rw [IsSelfAdjoint, U, star_mul, ← map_star, ← map_star, star_u]
  exact hc.even_left u u isEven_u

lemma isSelfAdjoint_V : IsSelfAdjoint (V ρ₁ ρ₂) := by
  rw [IsSelfAdjoint, V, star_add, star_mul, star_mul, ← map_star, ← map_star, ← map_star,
    ← map_star, star_u, star_v, hc.even_right v u isEven_u, hc.even_left u v isEven_u]

lemma commute_U_V : U ρ₁ ρ₂ * V ρ₁ ρ₂ = V ρ₁ ρ₂ * U ρ₁ ρ₂ := by
  have hba : ρ₂ u * ρ₁ u = ρ₁ u * ρ₂ u := hc.even_left u u isEven_u
  have hbp : ρ₂ u * ρ₁ v = ρ₁ v * ρ₂ u := hc.even_right v u isEven_u
  have hqa : ρ₂ v * ρ₁ u = ρ₁ u * ρ₂ v := hc.even_left u v isEven_u
  have hap : ρ₁ u * ρ₁ v = ρ₁ v * ρ₁ u := map_comm ρ₁ u v
  have hbq : ρ₂ u * ρ₂ v = ρ₂ v * ρ₂ u := map_comm ρ₂ u v
  set a := ρ₁ u; set b := ρ₂ u; set p := ρ₁ v; set q := ρ₂ v
  have e1 : a * b * (p * b) = p * b * (a * b) := by
    calc a * b * (p * b) = a * (b * p) * b := by noncomm_ring
      _ = a * (p * b) * b := by rw [hbp]
      _ = (a * p) * b * b := by noncomm_ring
      _ = (p * a) * b * b := by rw [hap]
      _ = p * (a * b) * b := by noncomm_ring
      _ = p * (b * a) * b := by rw [hba]
      _ = p * b * (a * b) := by noncomm_ring
  have e2 : a * b * (a * q) = a * q * (a * b) := by
    calc a * b * (a * q) = a * (b * a) * q := by noncomm_ring
      _ = a * (a * b) * q := by rw [hba]
      _ = a * a * (b * q) := by noncomm_ring
      _ = a * a * (q * b) := by rw [hbq]
      _ = a * (a * q) * b := by noncomm_ring
      _ = a * (q * a) * b := by rw [hqa]
      _ = a * q * (a * b) := by noncomm_ring
  change (a * b) * (p * b + a * q) = (p * b + a * q) * (a * b)
  rw [mul_add, add_mul, e1, e2]

/-- `V² = ρ₁(v²) ρ₂(u²) + ρ₁(u²) ρ₂(v²)`: the cross terms cancel by `ρ₂(v) ρ₁(v) = -ρ₁(v) ρ₂(v)`. -/
lemma V_mul_V : V ρ₁ ρ₂ * V ρ₁ ρ₂ = ρ₁ (v * v) * ρ₂ (u * u) + ρ₁ (u * u) * ρ₂ (v * v) := by
  have hba : ρ₂ u * ρ₁ u = ρ₁ u * ρ₂ u := hc.even_left u u isEven_u
  have hbp : ρ₂ u * ρ₁ v = ρ₁ v * ρ₂ u := hc.even_right v u isEven_u
  have hqa : ρ₂ v * ρ₁ u = ρ₁ u * ρ₂ v := hc.even_left u v isEven_u
  have hqp : ρ₂ v * ρ₁ v = -(ρ₁ v * ρ₂ v) := hc.odd_odd v v isOdd_v isOdd_v
  have hap : ρ₁ u * ρ₁ v = ρ₁ v * ρ₁ u := map_comm ρ₁ u v
  have hbq : ρ₂ u * ρ₂ v = ρ₂ v * ρ₂ u := map_comm ρ₂ u v
  simp only [map_mul]
  set a := ρ₁ u; set b := ρ₂ u; set p := ρ₁ v; set q := ρ₂ v
  have e1 : p * b * (p * b) = p * p * (b * b) := by
    calc p * b * (p * b) = p * (b * p) * b := by noncomm_ring
      _ = p * (p * b) * b := by rw [hbp]
      _ = p * p * (b * b) := by noncomm_ring
  have e2 : a * q * (a * q) = a * a * (q * q) := by
    calc a * q * (a * q) = a * (q * a) * q := by noncomm_ring
      _ = a * (a * q) * q := by rw [hqa]
      _ = a * a * (q * q) := by noncomm_ring
  have e3 : p * b * (a * q) = a * p * (b * q) := by
    calc p * b * (a * q) = p * (b * a) * q := by noncomm_ring
      _ = p * (a * b) * q := by rw [hba]
      _ = (p * a) * (b * q) := by noncomm_ring
      _ = (a * p) * (b * q) := by rw [hap]
  have e4 : a * q * (p * b) = -(a * p * (b * q)) := by
    calc a * q * (p * b) = a * (q * p) * b := by noncomm_ring
      _ = a * (-(p * q)) * b := by rw [hqp]
      _ = -(a * p * (q * b)) := by noncomm_ring
      _ = -(a * p * (b * q)) := by rw [hbq]
  calc V ρ₁ ρ₂ * V ρ₁ ρ₂
        = p * b * (p * b) + p * b * (a * q) + a * q * (p * b) + a * q * (a * q) := by
          simp only [V]; noncomm_ring
    _ = p * p * (b * b) + a * a * (q * q) := by rw [e1, e2, e3, e4]; abel

/-- `y = ρ₁(√u) ρ₂(√u)` is self-adjoint with `y² = U`. -/
lemma U_eq_mul_self : U ρ₁ ρ₂ = (ρ₁ sqrtU * ρ₂ sqrtU) * (ρ₁ sqrtU * ρ₂ sqrtU) := by
  have h : ρ₂ sqrtU * ρ₁ sqrtU = ρ₁ sqrtU * ρ₂ sqrtU := hc.even_left sqrtU sqrtU isEven_sqrtU
  calc U ρ₁ ρ₂ = ρ₁ (sqrtU * sqrtU) * ρ₂ (sqrtU * sqrtU) := by rw [sqrtU_mul_sqrtU]; rfl
    _ = ρ₁ sqrtU * (ρ₁ sqrtU * ρ₂ sqrtU) * ρ₂ sqrtU := by simp only [map_mul]; noncomm_ring
    _ = ρ₁ sqrtU * (ρ₂ sqrtU * ρ₁ sqrtU) * ρ₂ sqrtU := by rw [h]
    _ = _ := by noncomm_ring

lemma isSelfAdjoint_y : IsSelfAdjoint (ρ₁ sqrtU * ρ₂ sqrtU) := by
  rw [IsSelfAdjoint, star_mul, ← map_star, ← map_star, star_sqrtU]
  exact hc.even_left sqrtU sqrtU isEven_sqrtU

omit hc [Grading D] in
lemma realPart_add_I_smul {a b : D} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    (ℜ (a + I • b) : D) = a := by
  rw [map_add, realPart_I_smul, hb.imaginaryPart, neg_zero, add_zero, ha.coe_realPart]

omit hc [Grading D] in
lemma imaginaryPart_add_I_smul {a b : D} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    (ℑ (a + I • b) : D) = b := by
  rw [map_add, imaginaryPart_I_smul, ha.imaginaryPart, zero_add, hb.coe_realPart]

omit hc [Grading D] in
lemma isStarNormal_add_I_smul {a b : D} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hab : a * b = b * a) : IsStarNormal (a + I • b) := by
  rw [isStarNormal_iff_commute_realPart_imaginaryPart, realPart_add_I_smul ha hb,
    imaginaryPart_add_I_smul ha hb]
  exact hab

lemma realPart_Z : (ℜ (Z ρ₁ ρ₂) : D) = U ρ₁ ρ₂ :=
  realPart_add_I_smul (isSelfAdjoint_U hc) (isSelfAdjoint_V hc)

lemma imaginaryPart_Z : (ℑ (Z ρ₁ ρ₂) : D) = V ρ₁ ρ₂ :=
  imaginaryPart_add_I_smul (isSelfAdjoint_U hc) (isSelfAdjoint_V hc)

lemma isStarNormal_Z : IsStarNormal (Z ρ₁ ρ₂) :=
  isStarNormal_add_I_smul (isSelfAdjoint_U hc) (isSelfAdjoint_V hc) (commute_U_V hc)

omit hc [Grading D] in
/-- Two-variable functional calculus: `h(ab) = h(a) b² + a² h(b)` for commuting self-adjoint
`a, b`, computed at the normal element `a + i b`. -/
lemma cfcₙ_hC_mul {a b : D} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : a * b = b * a) :
    cfcₙ hC (a * b) = cfcₙ hC a * (b * b) + a * a * cfcₙ hC b := by
  set W := a + I • b
  have hW : IsStarNormal W := isStarNormal_add_I_smul ha hb hab
  have hre : cfcₙ (fun z : ℂ => (z.re : ℂ)) W = a := by
    rw [cfcₙ_re_id W, realPart_add_I_smul ha hb]
  have him : cfcₙ (fun z : ℂ => (z.im : ℂ)) W = b := by
    rw [cfcₙ_im_id W, imaginaryPart_add_I_smul ha hb]
  have hab' : cfcₙ (fun z : ℂ => (z.re : ℂ) * (z.im : ℂ)) W = a * b := by
    rw [cfcₙ_mul (fun z : ℂ => (z.re : ℂ)) (fun z : ℂ => (z.im : ℂ)) W, hre, him]
  have hha : cfcₙ (fun z : ℂ => hC (z.re : ℂ)) W = cfcₙ hC a := by
    rw [cfcₙ_comp' hC (fun z : ℂ => (z.re : ℂ)) W, hre]
  have hhb : cfcₙ (fun z : ℂ => hC (z.im : ℂ)) W = cfcₙ hC b := by
    rw [cfcₙ_comp' hC (fun z : ℂ => (z.im : ℂ)) W, him]
  have hbb : cfcₙ (fun z : ℂ => (z.im : ℂ) * (z.im : ℂ)) W = b * b := by
    rw [cfcₙ_mul (fun z : ℂ => (z.im : ℂ)) (fun z : ℂ => (z.im : ℂ)) W, him]
  have haa : cfcₙ (fun z : ℂ => (z.re : ℂ) * (z.re : ℂ)) W = a * a := by
    rw [cfcₙ_mul (fun z : ℂ => (z.re : ℂ)) (fun z : ℂ => (z.re : ℂ)) W, hre]
  calc cfcₙ hC (a * b) = cfcₙ (fun z : ℂ => hC ((z.re : ℂ) * (z.im : ℂ))) W := by
        rw [cfcₙ_comp' hC (fun z : ℂ => (z.re : ℂ) * (z.im : ℂ)) W, hab']
    _ = cfcₙ (fun z : ℂ => hC (z.re : ℂ) * ((z.im : ℂ) * (z.im : ℂ)) +
          (z.re : ℂ) * (z.re : ℂ) * hC (z.im : ℂ)) W := by
        congr 1; funext z
        rw [← ofReal_mul, hC_ofReal, hC_ofReal, hC_ofReal, hfun_mul]; push_cast; ring
    _ = cfcₙ hC a * (b * b) + a * a * cfcₙ hC b := by
        rw [cfcₙ_add (fun z : ℂ => hC (z.re : ℂ) * ((z.im : ℂ) * (z.im : ℂ)))
          (fun z : ℂ => (z.re : ℂ) * (z.re : ℂ) * hC (z.im : ℂ)) W,
          cfcₙ_mul (fun z : ℂ => hC (z.re : ℂ)) (fun z : ℂ => (z.im : ℂ) * (z.im : ℂ)) W,
          cfcₙ_mul (fun z : ℂ => (z.re : ℂ) * (z.re : ℂ)) (fun z : ℂ => hC (z.im : ℂ)) W,
          hha, hhb, hbb, haa]

/-- `V² = h(U)`. -/
lemma V_mul_V_eq : V ρ₁ ρ₂ * V ρ₁ ρ₂ = cfcₙ hC (U ρ₁ ρ₂) := by
  have hρ (ρ : 𝒮 →⋆ᵍ D) : cfcₙ hC (ρ u) = ρ (v * v) := by
    rw [← cfcₙ_hC_u]
    exact ((ρ.toNonUnitalStarAlgHom).map_cfcₙ hC u (hφ := continuous_gradedHom ρ)
      (ha := isStarNormal_𝒮 u) (hφa := (isSelfAdjoint_map ρ star_u).isStarNormal)).symm
  rw [V_mul_V hc, U, cfcₙ_hC_mul (isSelfAdjoint_map ρ₁ star_u) (isSelfAdjoint_map ρ₂ star_u)
    (hc.even_left u u isEven_u).symm, hρ, hρ]
  simp only [map_mul]

/-- The quasispectrum of `Z = U + i V` lies on the curve `Γ`. -/
lemma quasispectrum_Z_subset : quasispectrum ℂ (Z ρ₁ ρ₂) ⊆ Γ := by
  have hZ := isStarNormal_Z hc
  intro z hz
  refine ⟨?_, ?_⟩
  · -- `re z ∈ σ(U)` and `U = y²` with `y` self-adjoint
    have h1 : (z.re : ℂ) ∈ quasispectrum ℂ (U ρ₁ ρ₂) := by
      rw [← realPart_Z hc, quasispectrum_realPart (Z ρ₁ ρ₂)]; exact ⟨z, hz, rfl⟩
    have hy := isSelfAdjoint_y hc
    have hyn : IsStarNormal (ρ₁ sqrtU * ρ₂ sqrtU) := hy.isStarNormal
    have hyy : cfcₙ (fun t : ℂ => t * t) (ρ₁ sqrtU * ρ₂ sqrtU) =
        (ρ₁ sqrtU * ρ₂ sqrtU) * (ρ₁ sqrtU * ρ₂ sqrtU) := by
      rw [cfcₙ_mul (fun t : ℂ => t) (fun t : ℂ => t) (ρ₁ sqrtU * ρ₂ sqrtU),
        cfcₙ_id' ℂ (ρ₁ sqrtU * ρ₂ sqrtU)]
    rw [U_eq_mul_self hc, ← hyy,
      cfcₙ_map_quasispectrum (fun t : ℂ => t * t) (ρ₁ sqrtU * ρ₂ sqrtU)] at h1
    obtain ⟨t, ht, hte⟩ := h1
    obtain ⟨r, -, rfl⟩ := hy.quasispectrumRestricts.algebraMap_image.symm ▸ ht
    have : z.re = r * r := by
      have := congrArg Complex.re hte
      simpa using this.symm
    rw [this]; exact mul_self_nonneg r
  · -- `(im z)² = h(re z)` from `V² = h(U)` and injectivity of the calculus
    have heq : cfcₙ (fun x : ℂ => (x.im : ℂ) * (x.im : ℂ) - hC (x.re : ℂ)) (Z ρ₁ ρ₂) =
        cfcₙ (fun _ : ℂ => (0 : ℂ)) (Z ρ₁ ρ₂) := by
      rw [cfcₙ_sub (fun x : ℂ => (x.im : ℂ) * (x.im : ℂ)) (fun x : ℂ => hC (x.re : ℂ)) (Z ρ₁ ρ₂),
        cfcₙ_mul (fun x : ℂ => (x.im : ℂ)) (fun x : ℂ => (x.im : ℂ)) (Z ρ₁ ρ₂),
        cfcₙ_im_id (Z ρ₁ ρ₂), imaginaryPart_Z hc,
        cfcₙ_comp' hC (fun x : ℂ => (x.re : ℂ)) (Z ρ₁ ρ₂), cfcₙ_re_id (Z ρ₁ ρ₂), realPart_Z hc,
        V_mul_V_eq hc, sub_self]
      exact (cfcₙ_zero ℂ (Z ρ₁ ρ₂)).symm
    have h3 := eqOn_of_cfcₙ_eq_cfcₙ heq
    have h4 := h3 hz
    simp only [hC_ofReal] at h4
    have h2 : ((z.im ^ 2 : ℝ) : ℂ) = (hfun z.re : ℂ) := by
      push_cast; linear_combination h4
    exact_mod_cast h2

lemma continuousOn_Gfun_Z (f : 𝒮) : ContinuousOn (Gfun f) (quasispectrum ℂ (Z ρ₁ ρ₂)) :=
  (continuousOn_Gfun f).mono (quasispectrum_Z_subset hc)

omit hc in
lemma Gfun_zero_fun : Gfun (0 : 𝒮) = fun _ => 0 := by funext z; simp [Gfun]

/-- The graded ⋆-homomorphism `χ(f) = cfcₙ (Gfun f) Z`: the graded sum of `ρ₁` and `ρ₂`, before
`Δ` is available. -/
def gsum : 𝒮 →⋆ᵍ D where
  toFun f := cfcₙ (Gfun f) (Z ρ₁ ρ₂)
  map_smul' c f := by
    have hZ := isStarNormal_Z hc
    have hcont := continuousOn_Gfun_Z hc f
    change cfcₙ (Gfun (c • f)) (Z ρ₁ ρ₂) = c • cfcₙ (Gfun f) (Z ρ₁ ρ₂)
    rw [show Gfun (c • f) = fun z => c * Gfun f z from funext (Gfun_smul c f),
      cfcₙ_const_mul c (Gfun f) (Z ρ₁ ρ₂)]
  map_zero' := by
    change cfcₙ (Gfun 0) (Z ρ₁ ρ₂) = 0
    rw [Gfun_zero_fun]; exact cfcₙ_zero ℂ _
  map_add' f g := by
    have hZ := isStarNormal_Z hc
    have hf := continuousOn_Gfun_Z hc f
    have hg := continuousOn_Gfun_Z hc g
    change cfcₙ (Gfun (f + g)) (Z ρ₁ ρ₂) = cfcₙ (Gfun f) (Z ρ₁ ρ₂) + cfcₙ (Gfun g) (Z ρ₁ ρ₂)
    rw [show Gfun (f + g) = fun z => Gfun f z + Gfun g z from funext (Gfun_add f g),
      cfcₙ_add (Gfun f) (Gfun g) (Z ρ₁ ρ₂)]
  map_mul' f g := by
    have hZ := isStarNormal_Z hc
    have hf := continuousOn_Gfun_Z hc f
    have hg := continuousOn_Gfun_Z hc g
    change cfcₙ (Gfun (f * g)) (Z ρ₁ ρ₂) = cfcₙ (Gfun f) (Z ρ₁ ρ₂) * cfcₙ (Gfun g) (Z ρ₁ ρ₂)
    rw [show Gfun (f * g) = fun z => Gfun f z * Gfun g z from funext (Gfun_mul f g),
      cfcₙ_mul (Gfun f) (Gfun g) (Z ρ₁ ρ₂)]
  map_star' f := by
    have hZ := isStarNormal_Z hc
    have hf := continuousOn_Gfun_Z hc f
    change cfcₙ (Gfun (star f)) (Z ρ₁ ρ₂) = star (cfcₙ (Gfun f) (Z ρ₁ ρ₂))
    rw [show Gfun (star f) = fun z => star (Gfun f z) from funext (Gfun_star f),
      cfcₙ_star (Gfun f) (Z ρ₁ ρ₂)]
  map_grading' f := by
    have hZ := isStarNormal_Z hc
    have hf := continuousOn_Gfun_Z hc f
    change cfcₙ (Gfun (grading f)) (Z ρ₁ ρ₂) = grading (cfcₙ (Gfun f) (Z ρ₁ ρ₂))
    have hgZ : grading (Z ρ₁ ρ₂) = star (Z ρ₁ ρ₂) := by
      have hU : grading (U ρ₁ ρ₂) = U ρ₁ ρ₂ := by
        rw [U, map_mul, ← GradedHom.map_grading, ← GradedHom.map_grading, isEven_u]
      have hV : grading (V ρ₁ ρ₂) = -V ρ₁ ρ₂ := by
        rw [V, map_add, map_mul, map_mul, ← GradedHom.map_grading, ← GradedHom.map_grading,
          ← GradedHom.map_grading, ← GradedHom.map_grading, isEven_u, isOdd_v, map_neg, map_neg,
          neg_mul, mul_neg, neg_add]
      rw [Z, map_add, map_smul, hU, hV, star_add, star_smul, (isSelfAdjoint_U hc).star_eq,
        (isSelfAdjoint_V hc).star_eq, Complex.star_def, conj_I, smul_neg, neg_smul]
    have hstar : ContinuousOn (Gfun f) (star '' quasispectrum ℂ (Z ρ₁ ρ₂)) := by
      refine (continuousOn_Gfun f).mono ?_
      rintro _ ⟨z, hz, rfl⟩; exact star_mem_Γ (quasispectrum_Z_subset hc hz)
    rw [(grading : D →⋆ₙₐ[ℂ] D).map_cfcₙ (Gfun f) (Z ρ₁ ρ₂) (hφ := continuous_grading)
      (hφa := by rw [hgZ]; exact hZ.star), hgZ, ← cfcₙ_comp_star (Gfun f) (Z ρ₁ ρ₂)]
    congr 1; funext z; exact Gfun_grading f z

lemma gsum_apply (f : 𝒮) : gsum hc f = cfcₙ (Gfun f) (Z ρ₁ ρ₂) := rfl

lemma gsum_u : gsum hc u = U ρ₁ ρ₂ := by
  have hZ := isStarNormal_Z hc
  rw [gsum_apply, cfcₙ_congr (g := fun z : ℂ => (z.re : ℂ)) fun z hz =>
    Gfun_u (quasispectrum_Z_subset hc hz), cfcₙ_re_id (Z ρ₁ ρ₂), realPart_Z hc]

lemma gsum_v : gsum hc v = V ρ₁ ρ₂ := by
  have hZ := isStarNormal_Z hc
  rw [gsum_apply, cfcₙ_congr (g := fun z : ℂ => (z.im : ℂ)) fun z hz =>
    Gfun_v (quasispectrum_Z_subset hc hz), cfcₙ_im_id (Z ρ₁ ρ₂), imaginaryPart_Z hc]

end GradedSumCfc

/-! ### The comultiplication `Δ : 𝒮 → 𝒮 ⊗̂ 𝒮` -/

/-- `Δ` with values in the ambient algebra `T(𝒮̃, 𝒮̃)`: the functional calculus of the factor
maps. -/
def comulAux : 𝒮 →⋆ᵍ MaxGradedTensor.Amb 𝒮 𝒮 :=
  GradedSumCfc.gsum (gradedCommute_left_right (A := 𝒮) (B := 𝒮))

lemma comulAux_mem (f : 𝒮) : comulAux f ∈ subalgebra 𝒮 𝒮 :=
  mem_of_u_v comulAux.toNonUnitalStarAlgHom (subalgebra 𝒮 𝒮) isClosed_subalgebra
    (by
      change comulAux u ∈ _
      rw [comulAux, GradedSumCfc.gsum_u (gradedCommute_left_right (A := 𝒮) (B := 𝒮))]
      exact tmul_mem u u)
    (by
      change comulAux v ∈ _
      rw [comulAux, GradedSumCfc.gsum_v (gradedCommute_left_right (A := 𝒮) (B := 𝒮))]
      exact add_mem (tmul_mem v u) (tmul_mem u v))
    f

/-- The **spectral comultiplication** `Δ : 𝒮 → 𝒮 ⊗̂ 𝒮` (vault `spectral_comultiplication`). -/
def comul : 𝒮 →⋆ᵍ MaxGradedTensor 𝒮 𝒮 where
  toNonUnitalStarAlgHom := NonUnitalStarAlgHom.codRestrict comulAux.toNonUnitalStarAlgHom
    (subalgebra 𝒮 𝒮) comulAux_mem
  map_grading' f := Subtype.ext (comulAux.map_grading f)

@[inherit_doc] scoped notation "Δ" => comul

lemma coe_comul (f : 𝒮) : ((Δ f : MaxGradedTensor 𝒮 𝒮) : Amb 𝒮 𝒮) =
    comulAux f := rfl

/-- `Δ(u) = u ⊗̂ u`. -/
theorem comul_u : Δ u = tmul u u :=
  Subtype.ext (GradedSumCfc.gsum_u (gradedCommute_left_right (A := 𝒮) (B := 𝒮)))

/-- `Δ(v) = v ⊗̂ u + u ⊗̂ v`. -/
theorem comul_v : Δ v = tmul v u + tmul u v :=
  Subtype.ext (GradedSumCfc.gsum_v (gradedCommute_left_right (A := 𝒮) (B := 𝒮)))

/-- Vault `spectral_comultiplication_existence`: `Δ` is the unique ⋆-homomorphism with these
values on `u, v`. -/
theorem comul_unique (Δ' : 𝒮 →⋆ₙₐ[ℂ] MaxGradedTensor 𝒮 𝒮) (hu : Δ' u = tmul u u)
    (hv : Δ' v = tmul v u + tmul u v) : Δ' = (Δ).toNonUnitalStarAlgHom :=
  ext_of_u_v (hu.trans comul_u.symm) (hv.trans comul_v.symm)

/-! ### Graded sums -/

section GradedSum

variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]

/-- The **graded sum** `φ ⋆ ψ = m_{φ,ψ} ∘ Δ` of graded ⋆-homomorphisms with graded-commuting
images (vault `graded_sum_of_homomorphisms`). -/
def gradedSum (φ ψ : 𝒮 →⋆ᵍ C) (h : GradedHom.GradedCommute φ ψ) : 𝒮 →⋆ᵍ C :=
  (lift φ ψ h).comp Δ

variable (φ ψ : 𝒮 →⋆ᵍ C) (h : GradedHom.GradedCommute φ ψ)

/-- `(φ ⋆ ψ)(u) = φ(u) ψ(u)`. -/
theorem gradedSum_u : gradedSum φ ψ h u = φ u * ψ u := by
  rw [gradedSum, GradedHom.comp_apply, comul_u, lift_tmul]

/-- `(φ ⋆ ψ)(v) = φ(v) ψ(u) + φ(u) ψ(v)`. -/
theorem gradedSum_v : gradedSum φ ψ h v = φ v * ψ u + φ u * ψ v := by
  rw [gradedSum, GradedHom.comp_apply, comul_v, map_add, lift_tmul, lift_tmul]

/-- Vault `graded_sum_existence` (uniqueness): `φ ⋆ ψ` is the only ⋆-homomorphism with these
values on `u, v`. -/
theorem gradedSum_unique (χ : 𝒮 →⋆ₙₐ[ℂ] C) (hu : χ u = φ u * ψ u)
    (hv : χ v = φ v * ψ u + φ u * ψ v) : χ = (gradedSum φ ψ h).toNonUnitalStarAlgHom :=
  ext_of_u_v (hu.trans (gradedSum_u φ ψ h).symm) (hv.trans (gradedSum_v φ ψ h).symm)

/-- Vault `graded_sum_properties`, part 5: if all `φ(a) ψ(b)` lie in a closed ⋆-subalgebra
(e.g. a closed ideal), so does the image of `φ ⋆ ψ`. -/
theorem gradedSum_mem (S : NonUnitalStarSubalgebra ℂ C) (hS : IsClosed (S : Set C))
    (hφψ : ∀ a b, φ a * ψ b ∈ S) (f : 𝒮) : gradedSum φ ψ h f ∈ S :=
  lift_mem φ ψ h S hS hφψ _

variable {X : Type*} [TopologicalSpace X] (Φ Ψ : X → 𝒮 →⋆ᵍ C)
  (hΦΨ : ∀ s, GradedHom.GradedCommute (Φ s) (Ψ s))

/-- Vault `graded_sum_properties`, part 6. -/
theorem continuous_gradedSum_family (hc : ∀ a b, Continuous fun s => Φ s a * Ψ s b) (f : 𝒮) :
    Continuous fun s => gradedSum (Φ s) (Ψ s) (hΦΨ s) f :=
  continuous_lift_family Φ Ψ hΦΨ hc _

omit [TopologicalSpace X] in
/-- Vault `graded_sum_properties`, part 7 (in the stronger form used in the vault proof of
`k_group_is_abelian_group`). -/
theorem tendsto_gradedSum_family {l : Filter X}
    (hc : ∀ a b, Tendsto (fun s => Φ s a * Ψ s b) l (𝓝 0)) (f : 𝒮) :
    Tendsto (fun s => gradedSum (Φ s) (Ψ s) (hΦΨ s) f) l (𝓝 0) :=
  tendsto_lift_family Φ Ψ hΦΨ hc _

end GradedSum

/-! ### The counit and the unit property -/

section Counit

variable {C : Type*} [CStarAlgebra C] [Grading C]

/-- The counit `ε(f) = f(0) · 1` as a graded ⋆-homomorphism into a unital graded C⋆-algebra. -/
def counit : 𝒮 →⋆ᵍ C where
  toFun f := f 0 • (1 : C)
  map_smul' c f := by simp [smul_smul]
  map_zero' := by simp
  map_add' f g := by simp [add_smul]
  map_mul' f g := by rw [SpectralAlgebra.mul_apply, smul_mul_smul, mul_one]
  map_star' f := by simp [star_smul]
  map_grading' f := by simp [map_smul]

@[simp] lemma counit_apply (f : 𝒮) : (counit : 𝒮 →⋆ᵍ C) f = f 0 • (1 : C) := rfl

lemma gradedCommute_counit (φ : 𝒮 →⋆ᵍ C) : GradedHom.GradedCommute φ counit where
  even_left a b _ := by simp
  even_right a b _ := by simp
  odd_odd a b _ hb := by
    have hb0 : b 0 = 0 := by
      have := congrArg (fun f : 𝒮 => f 0) hb
      simp only [SpectralAlgebra.grading_apply, neg_zero, SpectralAlgebra.neg_apply] at this
      linear_combination this / 2
    simp [hb0]

/-- Vault `graded_sum_properties`, part 4: `φ ⋆ ε = φ`. -/
theorem gradedSum_counit (φ : 𝒮 →⋆ᵍ C) : gradedSum φ counit (gradedCommute_counit φ) = φ := by
  have h := ext_of_u_v (ρ₁ := (gradedSum φ counit (gradedCommute_counit φ)).toNonUnitalStarAlgHom)
    (ρ₂ := φ.toNonUnitalStarAlgHom)
    (by simp [gradedSum_u])
    (by simp [gradedSum_v])
  exact GradedHom.ext fun f => congrArg (fun χ : 𝒮 →⋆ₙₐ[ℂ] C => χ f) h

end Counit

/-! ### Scalar Clifford homomorphisms -/

section ScalarClifford

variable {C : Type*} [CStarAlgebra C] [Grading C] (X : C) (hX1 : X * X = 1) (hXs : star X = X)
  (hXo : grading X = -X)

/-- The even part `f₀(s) = (f(s) + f(-s))/2`. -/
def evenPart (f : 𝒮) (s : ℝ) : ℂ := (f s + f (-s)) / 2

/-- The odd part `f₁(s) = (f(s) - f(-s))/2`. -/
def oddPart (f : 𝒮) (s : ℝ) : ℂ := (f s - f (-s)) / 2

include hX1 hXs hXo in
/-- Vault `scalar_clifford_homomorphisms`: `ψ_s(f) = f₀(s) · 1 + f₁(s) X` for an odd self-adjoint
unitary `X`. -/
def scalarClifford (s : ℝ) : 𝒮 →⋆ᵍ C where
  toFun f := evenPart f s • (1 : C) + oddPart f s • X
  map_smul' c f := by
    simp only [evenPart, oddPart, SpectralAlgebra.smul_apply, smul_add,
      smul_smul, MonoidHom.id_apply]
    congr 2 <;> ring
  map_zero' := by simp [evenPart, oddPart]
  map_add' f g := by
    simp only [evenPart, oddPart, SpectralAlgebra.add_apply]
    rw [show (f s + g s + (f (-s) + g (-s))) / 2 = (f s + f (-s)) / 2 + (g s + g (-s)) / 2 by
      ring, show (f s + g s - (f (-s) + g (-s))) / 2 = (f s - f (-s)) / 2 + (g s - g (-s)) / 2 by
      ring, add_smul, add_smul]
    abel
  map_mul' f g := by
    simp only [evenPart, oddPart, SpectralAlgebra.mul_apply, add_mul, mul_add, smul_mul_smul,
      one_mul, mul_one, hX1]
    rw [show (f s * g s + f (-s) * g (-s)) / 2 =
        (f s + f (-s)) / 2 * ((g s + g (-s)) / 2) + (f s - f (-s)) / 2 * ((g s - g (-s)) / 2) by
      ring,
      show (f s * g s - f (-s) * g (-s)) / 2 =
        (f s + f (-s)) / 2 * ((g s - g (-s)) / 2) + (f s - f (-s)) / 2 * ((g s + g (-s)) / 2) by
      ring, add_smul, add_smul]
    abel
  map_star' f := by
    simp only [evenPart, oddPart, SpectralAlgebra.star_apply, star_add, star_smul, star_one, hXs,
      star_div₀, star_sub, star_add, star_ofNat]
  map_grading' f := by
    simp only [evenPart, oddPart, SpectralAlgebra.grading_apply, neg_neg, map_add, map_smul,
      grading_one, hXo, smul_neg]
    rw [add_comm (f (-s)) (f s), show (f (-s) - f s) / 2 = -((f s - f (-s)) / 2) by ring,
      neg_smul, sub_eq_add_neg]

variable {X hX1 hXs hXo}

@[simp] lemma scalarClifford_apply (s : ℝ) (f : 𝒮) :
    scalarClifford X hX1 hXs hXo s f = evenPart f s • (1 : C) + oddPart f s • X := rfl

lemma scalarClifford_zero : scalarClifford X hX1 hXs hXo 0 = counit (C := C) := by
  ext f
  simp [evenPart, oddPart]

lemma continuous_scalarClifford (f : 𝒮) :
    Continuous fun s => scalarClifford X hX1 hXs hXo s f := by
  simp only [scalarClifford_apply, evenPart, oddPart]
  have hf := SpectralAlgebra.continuous f
  fun_prop

lemma tendsto_scalarClifford (f : 𝒮) :
    Tendsto (fun s => scalarClifford X hX1 hXs hXo s f) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => f s) atTop (𝓝 0) := SpectralAlgebra.tendsto_atTop f
  have h2 : Tendsto (fun s : ℝ => f (-s)) atTop (𝓝 0) :=
    (SpectralAlgebra.tendsto_atBot f).comp tendsto_neg_atTop_atBot
  have he : Tendsto (fun s => evenPart f s) atTop (𝓝 0) := by
    simpa [evenPart] using (h1.add h2).div_const 2
  have ho : Tendsto (fun s => oddPart f s) atTop (𝓝 0) := by
    simpa [oddPart] using (h1.sub h2).div_const 2
  simpa using (he.smul_const (1 : C)).add (ho.smul_const X)

end ScalarClifford

end IndexTheory.KTheory

end
