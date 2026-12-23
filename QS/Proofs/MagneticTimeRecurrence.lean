module

public import QS.Defs.MagneticTime
public import QS.Lib.MagneticTimeTaylor
public import QS.Lib.MagneticTimeFormal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-! The magnetic Taylor recurrences for `MagneticTimeAnalytic`.

With `bₙ = lieCoeff B n = (B·∇)ⁿ⁻¹B`, the time-Taylor coefficients of the flow are `aₙ = bₙ / n!`
and their Jacobian matrices are `Xₙ = jac B n`, `(Xₙ)_{ab} = ∂_b (aₙ)_a`. Formally
`DΦₜ = I + Σ tⁿ Xₙ`, and the two identities `det DΦₜ = 1` and
`skew((DΦₜ)ᵀ ∂ₜ DΦₜ) = skew(DB)` give, coefficient by coefficient:

* `trace_jac_rec` (R1, `n ≥ 1`):
  `tr Xₙ = −Σ_{0<i<n} σ₂(Xᵢ, Xₙ₋ᵢ) − Σ_{0<i,j, i+j<n} mixed(Xᵢ, Xⱼ, Xₙ₋ᵢ₋ⱼ)`.
* `skew_jac_rec` (R2, `n ≥ 2`): `n (Xₙ − Xₙᵀ) = −Σ_{0<i<n} (n−i) (XᵢᵀXₙ₋ᵢ − Xₙ₋ᵢᵀXᵢ)`.
* `lieCoeff_succ_apply` (R0): `aₙ₊₁ = Xₙ B / (n+1)`.

R1 and R2 follow from the generic `formal_det` and `formal_skew`
(`QS/Lib/MagneticTimeFormal.lean`) and three proved physical inputs: the Lie-series recursion
`isLieSeries_jac` (`(k+1) Xₖ₊₁ = L Xₖ + Xₖ X₁`), `tr X₁ = div B = 0`, and the vorticity
transport `vorticity_transport` (`L Ω + Ω DB + DBᵀ Ω = 0`, `Ω = DB − DBᵀ`, from the force
balance). -/

public section

namespace QS.MagneticTime

open Set
open scoped Nat ContDiff InnerProductSpace

/-- Jacobian matrix of the Taylor coefficient `aₙ = bₙ / n!`: `jac B n y a b = ∂_b (aₙ)_a (y)`. -/
@[expose] noncomputable def jac (B : E3 → E3) (n : ℕ) (y : E3) (a b : Fin 3) : ℝ :=
  ((n ! : ℝ))⁻¹ * fderiv ℝ (lieCoeff B n) y (EuclideanSpace.single b 1) a

private theorem eq_sum_single (v : E3) : v = ∑ b, v b • EuclideanSpace.single b (1 : ℝ) := by
  ext c
  simp [Pi.single_apply]

/-- **(R0)** `aₙ₊₁ = Xₙ B / (n + 1)`, componentwise. -/
theorem lieCoeff_succ_apply (B : E3 → E3) (n : ℕ) (y : E3) (a : Fin 3) :
    (((n + 1)! : ℝ))⁻¹ * lieCoeff B (n + 1) y a =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ b, jac B n y a b * B y b := by
  have hB : B y = ∑ b, B y b • EuclideanSpace.single b (1 : ℝ) := eq_sum_single _
  rw [lieCoeff_succ]
  conv_lhs => rw [hB]
  simp only [map_sum, map_smul, jac]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- The entries of `Xₙ` are smooth on `U`. -/
theorem contDiffOn_jac {U : Set E3} {B : E3 → E3} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (n : ℕ) (a b : Fin 3) : ContDiffOn ℝ ∞ (fun y => jac B n y a b) U := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (lieCoeff B n) y (EuclideanSpace.single b 1)) U :=
    ((contDiffOn_lieCoeff hU hB n).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞
      (fun y => (fderiv ℝ (lieCoeff B n) y (EuclideanSpace.single b 1)) a) U :=
    ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn h1)
  exact contDiffOn_const.mul h2

/-- `X₁ = DB` entrywise. -/
theorem jac_one (B : E3 → E3) (y : E3) (a b : Fin 3) :
    jac B 1 y a b = fderiv ℝ B y (EuclideanSpace.single b 1) a := by
  have : lieCoeff B 1 = B := funext (lieCoeff_one B)
  simp [jac, this]

/-- **The Lie-series recursion** `(k+1) Xₖ₊₁ = L Xₖ + Xₖ X₁` for the Taylor coefficients. -/
theorem isLieSeries_jac {U : Set E3} {B : E3 → E3} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    IsLieSeries U B (jac B) where
  isOpen := hU
  smooth := contDiffOn_jac hU hB
  zero := by
    intro y _ a b
    simp only [jac, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, lieCoeff_zero, fderiv_id]
    simp
  succ := by
    intro k y hy a b
    have hb := contDiffOn_lieCoeff hU hB k
    have hbat : ContDiffAt ℝ ∞ (lieCoeff B k) y := hb.contDiffAt (hU.mem_nhds hy)
    have hD2 : HasFDerivAt (fderiv ℝ (lieCoeff B k)) (fderiv ℝ (fderiv ℝ (lieCoeff B k)) y) y :=
      ((hbat.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    -- derivative of the entry function
    have hent : HasFDerivAt (fun z => jac B k z a b)
        (((k ! : ℝ))⁻¹ • (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp
          ((fderiv ℝ (fderiv ℝ (lieCoeff B k)) y).flip (EuclideanSpace.single b 1))) y := by
      have h1 := hD2.clm_apply (hasFDerivAt_const (EuclideanSpace.single b (1 : ℝ)) y)
      have h2 := ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt).comp y h1
      have h3 := h2.const_mul ((k ! : ℝ))⁻¹
      refine h3.congr_fderiv ?_
      ext v
      simp
    have key : (fderiv ℝ (lieCoeff B k) y) (fderiv ℝ B y (EuclideanSpace.single b 1)) a =
        ∑ c, (fderiv ℝ B y (EuclideanSpace.single b 1)) c *
          (fderiv ℝ (lieCoeff B k) y (EuclideanSpace.single c 1)) a := by
      conv_lhs => rw [eq_sum_single (fderiv ℝ B y (EuclideanSpace.single b 1))]
      simp only [map_sum, map_smul]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hent.fderiv]
    simp only [jac_one]
    simp only [jac]
    rw [fderiv_lieCoeff_succ hU hB k hy]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
      PiLp.proj_apply, WithLp.ofLp_add, Pi.add_apply]
    rw [key, Nat.factorial_succ]
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk1, one_mul, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring

/-- `tr X₁ = div B = 0`. -/
theorem trace_jac_one {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (h : IsScalarMHD U B p) :
    ∀ y ∈ U, ∑ a, jac B 1 y a a = 0 := by
  intro y hy
  simpa [jac_one, divergence, partialDeriv] using h.solenoidal y hy

private theorem gradient_apply_single (f : E3 → ℝ) (x : E3) (a : Fin 3) :
    gradient f x a = fderiv ℝ f x (EuclideanSpace.single a 1) := by
  have h1 : ⟪gradient f x, EuclideanSpace.single a (1 : ℝ)⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single a 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [real_inner_comm, EuclideanSpace.inner_single_left] at h1
  simpa using h1

/-- `((curl F) × F)ₐ = Σ_c F_c ∂_c Fₐ − Σ_c F_c ∂ₐ F_c`. -/
private theorem cross_curl_apply (F : E3 → E3) (x : E3) (a : Fin 3) :
    cross (curl F x) (F x) a =
      ∑ c, F x c * partialDeriv F x c a - ∑ c, F x c * partialDeriv F x a c := by
  fin_cases a <;> simp [cross, curl, cross_apply, Fin.sum_univ_three] <;> ring

/-- `b₂ = DB · B` componentwise. -/
private theorem lieCoeff_two_apply (B : E3 → E3) (y : E3) (a : Fin 3) :
    lieCoeff B 2 y a = ∑ c, B y c * partialDeriv B y c a := by
  have h1 : lieCoeff B 1 = B := funext (lieCoeff_one B)
  show lieCoeff B (1 + 1) y a = _
  rw [lieCoeff_succ, h1]
  conv_lhs => rw [eq_sum_single (B y)]
  simp only [map_sum, map_smul]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, partialDeriv]

/-- The total pressure `H = p + |B|²/2`. -/
private noncomputable def energy (B : E3 → E3) (p : E3 → ℝ) (z : E3) : ℝ :=
  p z + 2⁻¹ * ∑ c, B z c * B z c

private theorem contDiffOn_energy {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (h : IsScalarMHD U B p) : ContDiffOn ℝ ∞ (energy B p) U := by
  have hc : ∀ c : Fin 3, ContDiffOn ℝ ∞ (fun z => B z c) U := fun c =>
    (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn h.field_smooth
  exact h.pressure_smooth.add
    (contDiffOn_const.mul (ContDiffOn.sum fun c _ => (hc c).mul (hc c)))

private theorem fderiv_energy_apply {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (h : IsScalarMHD U B p) {z : E3} (hz : z ∈ U) (a : Fin 3) :
    fderiv ℝ (energy B p) z (EuclideanSpace.single a 1) =
      fderiv ℝ p z (EuclideanSpace.single a 1) + ∑ c, B z c * partialDeriv B z a c := by
  have hn := h.isOpen.mem_nhds hz
  have hp : HasFDerivAt p (fderiv ℝ p z) z :=
    ((h.pressure_smooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt B (fderiv ℝ B z) z :=
    ((h.field_smooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hc : ∀ c : Fin 3, HasFDerivAt (fun w => B w c)
      ((EuclideanSpace.proj c : E3 →L[ℝ] ℝ).comp (fderiv ℝ B z)) z := fun c =>
    (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp z hB
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ => (hc c).fun_mul (hc c)
  have hE := hp.fun_add (hs.const_mul (2⁻¹ : ℝ))
  have e : energy B p = fun w => p w + 2⁻¹ * ∑ c ∈ Finset.univ, B w c * B w c := rfl
  rw [e, hE.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    smul_eq_mul, partialDeriv]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The force balance as `b₂ = ∇H`: `(DB · B)ₐ = ∂ₐ H` on `U`. -/
private theorem lieCoeff_two_eq {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (h : IsScalarMHD U B p) {z : E3} (hz : z ∈ U) (a : Fin 3) :
    lieCoeff B 2 z a = fderiv ℝ (energy B p) z (EuclideanSpace.single a 1) := by
  have hbal := congrArg (fun v : E3 => v a) (h.balance z hz)
  simp only [cross_curl_apply, gradient_apply_single] at hbal
  rw [lieCoeff_two_apply, fderiv_energy_apply h hz]
  linarith

/-- `X₂ = D b₂ / 2` is symmetric: it is half the Hessian of `H` (force balance). -/
private theorem jac_two_symm {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (h : IsScalarMHD U B p) {y : E3} (hy : y ∈ U) (a b : Fin 3) :
    jac B 2 y a b = jac B 2 y b a := by
  have hU := h.isOpen
  have hn := hU.mem_nhds hy
  have hEat : ContDiffAt ℝ ∞ (energy B p) y := (contDiffOn_energy h).contDiffAt hn
  have hsymm : IsSymmSndFDerivAt ℝ (energy B p) y := hEat.isSymmSndFDerivAt (by simp)
  have hD2 : HasFDerivAt (fderiv ℝ (energy B p)) (fderiv ℝ (fderiv ℝ (energy B p)) y) y :=
    ((hEat.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hb2 : HasFDerivAt (lieCoeff B 2) (fderiv ℝ (lieCoeff B 2) y) y :=
    (((contDiffOn_lieCoeff hU h.field_smooth 2).contDiffAt hn).differentiableAt
      (by simp)).hasFDerivAt
  have hent : ∀ a b : Fin 3, (fderiv ℝ (lieCoeff B 2) y (EuclideanSpace.single b 1)) a =
      fderiv ℝ (fderiv ℝ (energy B p)) y (EuclideanSpace.single b 1)
        (EuclideanSpace.single a 1) := by
    intro a b
    have h1 : HasFDerivAt (fun z => lieCoeff B 2 z a)
        ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp (fderiv ℝ (lieCoeff B 2) y)) y :=
      (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt.comp y hb2
    have h2 := hD2.clm_apply (hasFDerivAt_const (EuclideanSpace.single a (1 : ℝ)) y)
    have hev : (fun z => lieCoeff B 2 z a) =ᶠ[nhds y]
        (fun z => fderiv ℝ (energy B p) z (EuclideanSpace.single a 1)) :=
      Filter.eventually_of_mem hn fun z hz => lieCoeff_two_eq h hz a
    have hu := congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single b 1))
      ((h2.congr_of_eventuallyEq hev).unique h1)
    simpa using hu.symm
  simp only [jac]
  rw [hent a b, hent b a, hsymm]

/-- **Vorticity transport** `L Ω + Ω X₁ + X₁ᵀ Ω = 0`, `Ω = X₁ − X₁ᵀ`, from the force balance:
`2 X₂ = L X₁ + X₁²` is symmetric (`jac_two_symm`). -/
theorem vorticity_transport {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (h : IsScalarMHD U B p) :
    ∀ y ∈ U, ∀ a b, fderiv ℝ (fun z => jac B 1 z a b - jac B 1 z b a) y (B y) +
      ∑ c, ((jac B 1 y a c - jac B 1 y c a) * jac B 1 y c b +
        jac B 1 y c a * (jac B 1 y c b - jac B 1 y b c)) = 0 := by
  intro y hy a b
  have hL := isLieSeries_jac h.isOpen h.field_smooth
  have h1 := hL.succ 1 y hy a b
  have h2 := hL.succ 1 y hy b a
  have hs := jac_two_symm h hy a b
  have hd : ∀ a b : Fin 3, DifferentiableAt ℝ (fun z => jac B 1 z a b) y := fun a b =>
    ((hL.smooth 1 a b).contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by simp)
  rw [fderiv_fun_sub (hd a b) (hd b a), ContinuousLinearMap.sub_apply]
  have hsum : ∑ c, ((jac B 1 y a c - jac B 1 y c a) * jac B 1 y c b +
      jac B 1 y c a * (jac B 1 y c b - jac B 1 y b c)) =
      ∑ c, jac B 1 y a c * jac B 1 y c b - ∑ c, jac B 1 y b c * jac B 1 y c a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsum]
  norm_num at h1 h2
  linarith

/-- **(R1) Determinant recurrence**, from `det DΦₜ = 1` (`div B = 0`). -/
theorem trace_jac_rec {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (h : IsScalarMHD U B p)
    {n : ℕ} (hn : 1 ≤ n) {y : E3} (hy : y ∈ U) :
    ∑ a, jac B n y a a =
      -(∑ i ∈ Finset.Ioo 0 n, sigma2 (jac B i y) (jac B (n - i) y)) -
        ∑ i ∈ Finset.Ioo 0 n, ∑ j ∈ Finset.Ioo 0 (n - i),
          mixedDet (jac B i y) (jac B j y) (jac B (n - i - j) y) :=
  formal_det (isLieSeries_jac h.isOpen h.field_smooth) (trace_jac_one h) hn hy

/-- **(R2) Skew recurrence**, from `skew((DΦₜ)ᵀ ∂ₜ DΦₜ) = skew(DB)` (force balance), with weights
`(n − i)/n ≤ 1`. -/
theorem skew_jac_rec {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (h : IsScalarMHD U B p)
    {n : ℕ} (hn : 2 ≤ n) {y : E3} (hy : y ∈ U) (a b : Fin 3) :
    (n : ℝ) * (jac B n y a b - jac B n y b a) =
      -∑ i ∈ Finset.Ioo 0 n, ((n - i : ℕ) : ℝ) *
        ∑ c, (jac B i y c a * jac B (n - i) y c b - jac B (n - i) y c a * jac B i y c b) :=
  formal_skew (isLieSeries_jac h.isOpen h.field_smooth) (vorticity_transport h) hn hy a b

end QS.MagneticTime
