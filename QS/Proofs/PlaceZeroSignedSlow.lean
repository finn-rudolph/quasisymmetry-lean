module

public import QS.Proofs.PlaceZeroSignedLower
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The slow case at a curvature zero. Bounded W gives the bound on the product directly,
even when the speed itself still has a pole. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F} {X P Z a b : ℂ}

theorem Data.projected (d : Data h u J s L W)
    (hx : s = x - algebraMap ℂ F (J * u 2) / k ^ 2)
    (hl : L = p - x) (hw : W = (p - algebraMap ℂ F J * Y) / k ^ 2)
    (hr : Raw (jet h x p Y u)) :
    Projected (inputs h u J s L W) := by
  have hq := d.raw_zero hx hl hw check_raw_q sign_Q hr.1
  have hc := d.raw_zero hx hl hw check_raw_c sign_C32 hr.2.1
  have hh := d.raw_zero hx hl hw check_raw_h sign_Q3 hr.2.2
  have he := d.pivot_zero hq carry_pivot derivatives_pivot
  refine ⟨hq, eliminate_zero d.valid hc he carry_c, fun hb hi => ?_⟩
  exact eliminate_zero d.valid ((eval_cut hb hi _).trans hh)
    (fun i j => (eval_cut hb hi _).trans (he i j)) carry_h

theorem slow (m : Motion h (u 2) x p Y) (hn : u 2 * u 3 = 1)
    (hr : Raw (jet h x p Y u)) (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1)
    (hz : ZeroData v (u 2) k x p Y J J 1)
    (realK : u 35 ^ 2 - 3 * J * u 26 = 0 → u 26 = 0 ∧ u 35 = 0) :
    v (p ^ 2 + Y ^ 2) ≤ 1 ∧ v (x - algebraMap ℂ F (J * u 2) / k ^ 2) ≤ 1 := by
  let s := x - algebraMap ℂ F (J * u 2) / k ^ 2
  let L := p - x
  let W := (p - algebraMap ℂ F J * Y) / k ^ 2
  have d : Data h u J s L W := by
    refine ⟨m.nk, hn, hj, m.speed, ?_⟩
    unfold s W
    rw [m.signed hj, mul_div_assoc]
  have hp := d.projected (x := x) (p := p) (Y := Y) rfl rfl rfl hr
  have nk := pow_ne_zero 2 m.nk
  have hs : v (k ^ 2 * s) < 1 := by
    unfold s
    rw [mul_sub, mul_div_cancel₀ _ nk]
    exact hz.tilt
  have hl : v (k ^ 2 * L) < 1 := by
    have H := hz.rate.sub hz.tilt
    rw [← mul_sub, sub_self] at H
    exact limit_zero.mp H
  have hw := d.bounded_W hp hv hk hs hl
  constructor
  · have hR := v.map_add_le (hz.rate.reg hv) (reg_mul (hv.const_le J) (hz.spin.reg hv))
    rw [mul_left_comm (algebraMap ℂ F J), ← mul_add] at hR
    have hG := reg_mul hR hw
    unfold W at hG
    rw [mul_comm (k ^ 2), mul_assoc, mul_div_cancel₀ _ nk, ← norm_factor hj] at hG
    exact hG
  · by_contra! hgt
    obtain ⟨P, l⟩ := d.lower hv hk hs hgt hw
    obtain ⟨hW,hK⟩ := l.read d hw hp
    obtain ⟨hb,hi⟩ := realK hK
    exact l.impossible d hp (l.improve d hW hp hb hi) hb hi

end QS.PressurePlace.SignedZero.Slow
