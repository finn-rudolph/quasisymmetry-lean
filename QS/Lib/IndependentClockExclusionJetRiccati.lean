module

public import QS.Lib.IndependentClockExclusionJetTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First variation of the tilt equation in z = κ/k. -/

public section

namespace QS.ClockExclusion.Frame

open ActiveClock MomentField Parameter Site

variable {u : Site} {i : LinearSpin} {t : Frame u i} {s : ℚ} {a b g : Ser}

theorem rhs (t : Frame u i) (hs : t.toParameter.Step s) :
    t.toParameter.Reg s ((u.lower+2*u.W)*t.z^2) := by
  have hh : Higher u.o (u.k^4)⁻¹ 0 := by
    right
    rw [u.ho.inv (pow_ne_zero _ u.kn),u.ho.pow u.kn,u.ok]
    norm_num
  have hw : Higher u.o u.W 0 := by
    by_cases hy : u.Y = 0
    · exact .inl (by rw [W,hy,mul_zero,zero_div])
    have ho : OrdGe u.o u.Y (-1) := by simpa only [max_self] using t.ordinary.spin
    right
    rw [u.w_ord hy]
    linarith [ho.resolve_left hy]
  have he := (raise hw (.of_eq u.two_ord)).sub u.ho (raise hh (u.bounded (pow_mem u.nm 2)))
  have hf := (he.mul_ge u.ho (u.ho.ge_pow t.ge_z 2)).mono (show s ≤ 0+(2:ℕ)* (1:ℚ) by
    push_cast; linarith [hs.upper])
  have hz := ((t.toParameter.var s).mul (t.toParameter.var s) hs.pos.le hs.upper).smul
    ((u.d.profiles.n:ℂ)^2)
  convert hz.add (Parameter.small hf) using 1
  rw [lower,map_pow,show c (u.d.profiles.n:ℂ) = u.n from rfl]
  ring

theorem Trial.riccati (h : t.Trial s a b g) :
    t.toParameter.Reg s (b-c ((s:ℂ)+1)*a) := by
  have hd := h.tilt.deriv h.step (mul_mem u.xm t.mem) h.am
  have hh := (hd.rem.sub (h.tilt.mul h.tilt h.step).rem).add (h.tilt.mul h.speed h.step).rem
  convert (t.rhs h.step).sub hh using 1
  unfold δ
  rw [TaylorField.derivative_mul,t.dz,u.dtilt,map_add,map_neg,map_one]
  ring

end QS.ClockExclusion.Frame
