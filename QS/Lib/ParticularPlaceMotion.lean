module

public import QS.Lib.ParticularPlacePower
public import QS.Lib.ParticularPlaceGerm
import QS.Lib.PressureRowModelVars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two differential equations valid at every place, in the signed coordinates. The
independent variable in these equations is arclength, without dividing by n. -/

@[expose] public section

namespace QS.PressurePlace

open Pressure PressureRowModel
open scoped LaurentSeries ContDiff WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {n : ℂ} {h : Curve F k}

structure Motion (h : Curve F k) (n : ℂ) (x p Y : F) : Prop where
  nk : k ≠ 0
  nn : n ≠ 0
  speed : h.diff k = k * (p - x)
  tilt : h.diff x = x ^ 2 + (algebraMap ℂ F n) ^ 2 * (1 - ((k ^ 2) ^ 2)⁻¹) +
    2 * algebraMap ℂ F n * Y / k ^ 2

theorem germ_motion_rates {d : PressureData} {U : Set ℝ} {s : ℝ}
    (hr : d.RegularOn U) (hs : s ∈ U) (hR : d.RiccatiOn U)
    (hc : Curve (d.germField s) (d.coord s 0)) :
    Motion hc (d.profiles.n : ℂ) (d.germX s) (d.coord s 2) (d.coord s 3) := by
  refine ⟨k_nonzero hr hs, Complex.ofReal_ne_zero.mpr hr.transverse, Subtype.ext (germ_speed hr hs), ?_⟩
  have hne := (hr.positive s hs).ne'
  have hk := hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)
  have hx := (contDiffOn_x hr).contDiffAt (hr.isOpen.mem_nhds hs)
  have hy := (contDiffOn_Yc hr).contDiffAt (hr.isOpen.mem_nhds hs)
  have hk2 : ContDiffAt ℝ ∞ d.kSq s := hk.pow 2
  have h2 : d.kSq s ≠ 0 := pow_ne_zero _ hne
  have h1 : ContDiffAt ℝ ∞ (fun _ : ℝ => (1 : ℝ)) s := contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ (fun _ : ℝ => 2 * d.profiles.n) s := contDiffAt_const
  have hn : ContDiffAt ℝ ∞ (fun _ : ℝ => d.profiles.n ^ 2) s := contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun t => (d.kSq t ^ 2)⁻¹) s := (hk2.pow 2).inv (pow_ne_zero 2 h2)
  have hdiv : ContDiffAt ℝ ∞ (fun t => 2 * d.profiles.n * d.Yc t / d.kSq t) s := (h3.mul hy).div hk2 h2
  have hr' : taylorAt (deriv d.x) s = taylorAt (fun z =>
      d.x z ^ 2 + d.profiles.n ^ 2 * (1 - (d.kSq z ^ 2)⁻¹) +
        2 * d.profiles.n * d.Yc z / d.kSq z) s :=
    taylor_congr (Filter.eventually_of_mem (hr.isOpen.mem_nhds hs)
      fun z hz => (ratesOn_of_riccatiOn hr hR z hz).2)
  rw [taylor_add ((hx.pow 2).add (hn.mul (h1.sub hi))) hdiv,
    taylor_add (hx.pow 2) (hn.mul (h1.sub hi)), taylor_pow hx,
    taylor_mul hn (h1.sub hi), taylor_sub h1 hi, taylor_inv (hk2.pow 2) (pow_ne_zero 2 h2),
    taylor_pow hk2, taylor_div (h3.mul hy) hk2 h2, taylor_mul h3 hy, taylor_const,
    taylor_const, taylor_const] at hr'
  have tk : taylorAt d.kSq s = taylorAt d.k s ^ 2 := taylor_pow hk _
  rw [tk] at hr'
  apply Subtype.ext
  rw [Curve.coe_diff]
  push_cast
  rw [taylor_x, taylor_k, taylor_Y, taylor_deriv, hr']
  have htwo : ((2 : d.germField s) : ℂ⸨X⸩) = 2 := map_ofNat (d.germField s).val 2
  simp only [htwo, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    map_pow, map_mul, map_ofNat, map_one]

namespace Motion

variable (m : Motion h n x p Y)

include m

theorem log_k : h.diff k / k = p - x := by rw [m.speed, mul_div_cancel_left₀ _ m.nk]

theorem speed_sq : h.diff (k ^ 2) = 2 * k ^ 2 * (p - x) := by
  rw [h.diff_sq, m.speed]
  ring

theorem signed {J : ℂ} (hJ : J ^ 2 = -1) :
    h.diff (x - algebraMap ℂ F (J * n) / k ^ 2) =
      (x - algebraMap ℂ F (J * n) / k ^ 2) ^ 2 + (algebraMap ℂ F n) ^ 2 +
        2 * algebraMap ℂ F (J * n) * (p - algebraMap ℂ F J * Y) / k ^ 2 := by
  have hn := m.nk
  have hJ' : (algebraMap ℂ F J) ^ 2 = -1 := by rw [← map_pow, hJ, map_neg, map_one]
  have hz := h.diff_mul (algebraMap ℂ F (J * n) / k ^ 2) (k ^ 2)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), h.diff_const, m.speed_sq] at hz
  have hquot : h.diff (algebraMap ℂ F (J * n) / k ^ 2) =
      -2 * (algebraMap ℂ F (J * n) / k ^ 2) * (p - x) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    linear_combination -hz
  rw [h.diff_sub, m.tilt, hquot, map_mul]
  field_simp
  linear_combination (2 * algebraMap ℂ F n * Y * k ^ 2 - (algebraMap ℂ F n) ^ 2) * hJ'

theorem small_deriv {v : Valuation F ℤᵐ⁰} (hv : IsPlace v) (hk : 1 < v k)
    (hl : v (p - x) ≤ 1) {f : F} (hf : v f ≤ 1) : v (h.diff f) < 1 := by
  have hd := h.log_lt_of_reg hv m.nk ((ord_neg m.nk).mpr hk).ne hf
  rw [m.log_k] at hd
  exact hd.trans_le hl

end Motion

end QS.PressurePlace
