module

public import QS.Proofs.ClosedInvariants
import QS.Lib.Vector3
import QS.Lib.FrenetCross

/-! # The phase of a Fourier coefficient and the field `Z` (steps C4.1 and C4.3)

Where `c = c_n ≠ 0`, `n ≥ 1`, write `c = |c| e^{2πinθ}`. The phase `θ` is
defined locally up to a constant, and `Y(θ) = 1/T`. Lean avoids `θ` and
works with the vector `T∇θ`, written `phaseVector`: the gradient of the
real part of `dc/dc(Y)`, which takes the value one on `Y`. The field

  `Z = Y × T∇θ = (T/F) B × ∇θ`

(`phaseField`) is analytic where `c ≠ 0`, orthogonal to `B`, and
`B × Z = B - T∇θ`. On a level of a regular function `m` on which `c ≠ 0`
and some nonzero frame field for `m` annihilates `c`, the product `Z · ∇m`
is constant. At a critical point `dc` is the multiple `(T∇θ · v) dc(Y)`, and
if also `dc_l = 0` wherever `c_l = 0`, `l > 0`, then `∇F = T Y(F) ∇θ`.
-/

@[expose] public section

namespace QS.Analytic

open Set Filter Topology JointBoozer OpenLine UnitFourier Complex
open scoped ContDiff ComplexConjugate

/-- The vector `T∇θ` for the phase `θ` of `c`: the gradient of the real part
of `dc/dc(Y)`. -/
noncomputable def phaseVector (B : E3 → E3) (c : E3 → ℂ) (z : E3) : E3 :=
  (InnerProductSpace.toDual ℝ E3).symm
    (reCLM.comp ((fderiv ℝ c z (Y B z))⁻¹ • fderiv ℝ c z))

/-- The field `Z = Y × T∇θ`. -/
noncomputable def phaseField (B : E3 → E3) (c : E3 → ℂ) (z : E3) : E3 :=
  cross (Y B z) (phaseVector B c z)

variable {U Γ L : Set E3} {B : E3 → E3} {p s T : E3 → ℝ} {D : Set ℝ}
    {φ : ℝ × E3 → E3} {x : E3} {n : ℤ}

/-- `T∇θ · v` is the real part of `dc(v)/dc(Y)`. -/
theorem phase_apply (B : E3 → E3) (c : E3 → ℂ) (x v : E3) :
    inner ℝ (phaseVector B c x) v = (fderiv ℝ c x v / fderiv ℝ c x (Y B x)).re := by
  rw [phaseVector, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, reCLM_apply]

/-- `Z` is orthogonal to `B`. -/
theorem phase_B (B : E3 → E3) (c : E3 → ℂ) (x : E3) :
    inner ℝ (B x) (phaseField B c x) = 0 := by
  rw [phaseField, Y, cross_smul_left, real_inner_smul_right, real_inner_comm,
    inner_cross_self_left, mul_zero]

/-- `Z` is orthogonal to `∇θ`. -/
theorem phase_normal (B : E3 → E3) (c : E3 → ℂ) (x : E3) :
    inner ℝ (phaseVector B c x) (phaseField B c x) = 0 := by
  rw [phaseField, real_inner_comm, inner_cross_self_right]

/-- `T∇θ · Y = 1`. -/
theorem phase_Y {c : E3 → ℂ} (hd : fderiv ℝ c x (Y B x) ≠ 0) :
    inner ℝ (phaseVector B c x) (Y B x) = 1 := by rw [phase_apply,div_self hd,one_re]

/-- Step C4.3 (a). `B × Z = B - T∇θ`. So `Z = 0` exactly where `B = T∇θ`. -/
theorem phase_cross {c : E3 → ℂ} (hb : B x ≠ 0) (hd : fderiv ℝ c x (Y B x) ≠ 0) :
    cross (B x) (phaseField B c x) = B x - phaseVector B c x := by
  have he : inner ℝ (B x) (Y B x) = 1 := by
    rw [Y, real_inner_smul_right, real_inner_self_eq_norm_sq, F,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))]
  have hv : inner ℝ (B x) (phaseVector B c x) = F B x := by
    rw [B_eq_smul_Y hb, real_inner_smul_left, real_inner_comm, phase_Y hd, mul_one]
  rw [phaseField, cross_cross_eq, he, hv, one_smul, ← B_eq_smul_Y hb]

/-- Step C4.3 (b). On a level of `m` on which `dc(Y) ≠ 0` and a nonzero
frame field for `m` annihilates `c`, the product `Z · ∇m` is constant. -/
theorem phase_const {c : E3 → ℂ} {V : Set E3} {m : E3 → ℝ} {t : ℝ}
    (hd : ∀ z ∈ leaf V m t, fderiv ℝ c z (Y B z) ≠ 0)
    (v : ℝ × ℝ) (hv : v ≠ 0)
    (hk : ∀ z ∈ leaf V m t, fderiv ℝ c z (frameField B m v.1 v.2 z) = 0) :
    ∃ a : ℝ, ∀ z ∈ leaf V m t, inner ℝ (phaseField B c z) (gradient m z) = a := by
  refine ⟨-v.1 / v.2, fun z hz => ?_⟩
  have he : inner ℝ (phaseVector B c z) (frameField B m v.1 v.2 z) = 0 := by
    rw [phase_apply, hk _ hz, zero_div, zero_re]
  have hw : inner ℝ (phaseVector B c z) (frameField B m 0 1 z) =
      inner ℝ (phaseField B c z) (gradient m z) := by
    simp only [frameField, zero_smul, one_smul, zero_add, phaseField, Y, F,
      cross_smul_left, real_inner_smul_left, real_inner_smul_right]
    rw [← inner_cross_eq, real_inner_comm, ← inner_cross_eq]
  rw [frame_split, inner_add_right, real_inner_smul_right, phase_Y (hd _ hz),
    mul_one, real_inner_smul_right, hw] at he
  have hn : v.2 ≠ 0 := by
    intro h0
    rw [h0,zero_mul,add_zero] at he
    exact hv (Prod.ext he h0)
  rw [eq_div_iff hn, mul_comm]
  linarith

private theorem ratio_real {a b c : ℂ} (hc : c ≠ 0) (hb : b ≠ 0)
    (ha : c * conj a + conj c * a = 0) (he : c * conj b + conj c * b = 0) :
    ((a / b).re : ℂ) = a / b := by
  apply conj_eq_iff_re.mp
  rw [map_div₀, div_eq_div_iff (by simpa using hb) hb]
  apply mul_left_cancel₀ hc
  linear_combination b * ha - a * he

namespace WaveBand

variable (w : WaveBand U Γ B p s D φ T)

include w

/-- Where `c_n ≠ 0`, `n > 0`, the derivative `dc_n(Y)` is not zero. -/
theorem dcY_ne (hx : x ∈ U) (hn : 0 < n) (hcn : mode B φ T n x ≠ 0) :
    fderiv ℝ (mode B φ T n) x (Y B x) ≠ 0 := by
  rw [w.per.along_Y w.eq w.an n hx, freq]
  have hp := Real.pi_pos
  have ht := w.per.pos _ hx
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_ne_zero (div_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hp.ne')) I_ne_zero) hne)
    (ofReal_ne_zero.mpr ht.ne')) hcn

/-- The field `Z` is analytic where `c_n ≠ 0`. -/
theorem phase_analytic (hn : 0 < n) :
    AnalyticOnNhd ℝ (phaseField B (mode B φ T n)) {z | z ∈ U ∧ mode B φ T n z ≠ 0} := by
  intro z hz
  have hy : ContDiffAt ℝ ω (Y B) z := (w.per.flow.field _ hz.1).contDiffAt
  have hd : ContDiffAt ℝ ω (fderiv ℝ (mode B φ T n)) z := (w.per.mode_analytic w.an n _ hz.1).fderiv.contDiffAt
  have ha := ((hd.clm_apply hy).inv (w.dcY_ne hz.1 hn hz.2)).smul hd
  have hr := (show ContDiffAt ℝ ω (fun _ : E3 => reCLM) z from contDiffAt_const).clm_comp ha
  have hv : ContDiffAt ℝ ω (phaseVector B (mode B φ T n)) z :=
    (InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp z hr
  exact (contDiffAt_cross hy hv).analyticAt

/-- At a critical point where `c_n ≠ 0`: `dc_n(v) = (T∇θ · v) dc_n(Y)`. -/
theorem phase_slope (hx : x ∈ U) (hc : Critical U Γ s D x) (hn : 0 < n)
    (hcn : mode B φ T n x ≠ 0) (v : E3) :
    fderiv ℝ (mode B φ T n) x v =
      inner ℝ (phaseVector B (mode B φ T n) x) v • fderiv ℝ (mode B φ T n) x (Y B x) := by
  have hd := (w.product n).critical hx hc
  rw [fderiv_fun_mul (w.per.mode_analytic w.an n _ hx).differentiableAt
    (w.per.mode_analytic w.an (-n) _ hx).differentiableAt] at hd
  have he (u : E3) := DFunLike.congr_fun hd u
  simp only [add_apply,smul_apply,smul_eq_mul,mode_neg,w.per.mode_neg_deriv w.an n hx,zero_apply] at he
  have hb := w.dcY_ne hx hn hcn
  rw [phase_apply, real_smul, ratio_real hcn hb (he v) (he (Y B x)), div_mul_cancel₀ _ hb]

/-- Step C4.1, second half. At a critical point where `c_n ≠ 0` and every
vanishing `c_l`, `l > 0`, has `dc_l = 0`, a vector annihilated by `dc_n` is
annihilated by `dF`. That is `∇F = T Y(F) ∇θ`. -/
theorem kill_strength (hx : x ∈ U) (hc : Critical U Γ s D x) (hn : 0 < n)
    (hcn : mode B φ T n x ≠ 0) (hz : ∀ l : ℤ, 0 < l → mode B φ T l x = 0 → fderiv ℝ (mode B φ T l) x = 0)
    {v : E3} (hv : fderiv ℝ (mode B φ T n) x v = 0) : fderiv ℝ (F B) x v = 0 := by
  apply w.per.recover w.an hx
  intro l hl
  rcases hl.eq_or_lt with rfl|hl
  · rw [w.zero_mode.critical hx hc, zero_apply]
  by_cases hcl : mode B φ T l x = 0
  · rw [hz l hl hcl, zero_apply]
  have hd := (w.mixed l n hl hn).critical hx hc
  have d1 := (w.per.mode_analytic w.an l _ hx).differentiableAt
  have d2 := (w.per.mode_analytic w.an (-n) _ hx).differentiableAt
  rw [fderiv_fun_mul (d1.fun_pow _) (d2.fun_pow _), fderiv_fun_pow _ d1, fderiv_fun_pow _ d2] at hd
  have he := DFunLike.congr_fun hd v
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, w.per.mode_neg_deriv w.an n hx,
    hv, map_zero, mul_zero, zero_add, zero_apply, mode_neg] at he
  have hnn : (n.toNat : ℂ) ≠ 0 := by exact_mod_cast (show n.toNat ≠ 0 by omega)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (by simpa using hcn)))).resolve_left (mul_ne_zero hnn (pow_ne_zero _ hcl))

end WaveBand
end QS.Analytic
