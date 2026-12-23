module

public import QS.Lib.ClockEndBalanceCoupledHigh
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The coefficients of the first phase difference both vanish
at a positive first match. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Coupled

open ActiveClock Cert Envelope Slice.Lift Cap.Boundary Form

noncomputable section

def goalM := prod [num 6,sq Slice.Lift.n,Cap.Boundary.T,
  sum [num 3,prod [num (-7),R,Cap.Boundary.S],times (num 2) (sq R)]]
def goalN := prod [Slice.Lift.J,cube Slice.Lift.n,Cap.Boundary.T,
  sum [times (num 144) Cap.Boundary.S,times (num (-408)) R,
    prod [num 264,Cap.Boundary.S,sq R],times (num (-48)) (cube R)]]

theorem highM : Cap.check Chart.fast.src mid.wt 1 m₁.code 1 standard goalM = true := by decide +kernel
theorem highN : Cap.check Chart.fast.src mid.wt 1 n₁.code 1 standard goalN = true := by decide +kernel

namespace Data

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ} (h : Data w s t a b)
include h

theorem high {f g : Form} (hf : f.ok = true) (hn : absence 23 f.code = true)
    (hc : Cap.check Chart.fast.src mid.wt 1 f.code 1 standard g = true) :
    AtValue w (f.val (jetVars u.d u.s)/u.k) (g.val (rapid w s t a b).env) := by
  let z := rapid w s t a b
  have hs := Point.fast h.fit rfl
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp hc
  have he := hs.row h.sign.hk hb
  rw [Point.masked_value _ _ hn,show (1:ℤ) = ((1:ℕ):ℤ) from rfl,Cap.scaled_nat,pow_one,
    Form.eval_code _ f hf] at he
  have hh := ((Packed.num z.env 1).mul (embed z.env (Cap.plug Chart.fast.src mid.wt 1 f.code))).rewriteAll
    (Point.valid h.fit)
  have hv := hh.checked (embed z.env g) hc
  rw [Int.cast_one,one_mul] at hv
  rw [← hv]
  exact he

theorem coeffM : AtValue w (leadM u)
    (6*u.n^2*t*(3-7*(w.index u.k:ℂ)*s+2*(w.index u.k:ℂ)^2)) := by
  have he := h.high (by decide +kernel) (by decide +kernel) highM
  change AtValue w (leadM u) _ at he
  convert he using 1
  simp only [goalM,Form.prod,Form.sum,Form.sq,Form.val,Slice.Lift.n,Cap.Boundary.T,
    Cap.Boundary.S,R,show (rapid w s t a b).env 2 = u.n from rfl,
    show (rapid w s t a b).env 44 = t from rfl,show (rapid w s t a b).env 41 = s from rfl,
    show (rapid w s t a b).env 40 = w.index u.k from rfl]
  push_cast
  ring

theorem coeffN : AtValue w (leadN u)
    (Complex.I*u.n^3*t*(144*s-408*(w.index u.k:ℂ)+264*s*(w.index u.k:ℂ)^2-48*(w.index u.k:ℂ)^3)) := by
  have he := h.high (by decide +kernel) (by decide +kernel) highN
  change AtValue w (leadN u) _ at he
  convert he using 1
  simp only [goalN,Form.prod,Form.sum,Form.sq,Form.cube,Form.val,Slice.Lift.n,Cap.Boundary.T,
    Cap.Boundary.S,R,Slice.Lift.J,show (rapid w s t a b).env 2 = u.n from rfl,
    show (rapid w s t a b).env 39 = Complex.I from rfl,
    show (rapid w s t a b).env 44 = t from rfl,show (rapid w s t a b).env 41 = s from rfl,
    show (rapid w s t a b).env 40 = w.index u.k from rfl]
  push_cast
  ring

end Data

end

end QS.ClockCurve.Curve.Rates.Coupled
