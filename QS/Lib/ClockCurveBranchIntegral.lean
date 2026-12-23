module

public import QS.Lib.ClockCurveBranchFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The integer lift, used both to compare L in P and to compare X₂
in Q. It needs only the bounds on the two principal parts. -/

public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField

variable {u : Curve} {w : EndPlace u} {r L t : ℂ} {B : Base w}
variable (h : Frame B t r L) (he : Expansion w r L t)
include h

theorem Frame.clock_mul : B.h*c r*u.z = -1 := by
  rw [h.phase,mul_right_comm,clock_z u h.coeff.nr,← map_mul,
    div_mul_cancel₀ _ h.coeff.nr,map_neg,map_one]

include he in
theorem Frame.kh : u.k*B.h ∈ w.reg := Or.inr (by
  rw [w.law.mul _ _ u.nk B.hn,B.ho,he.eq_ord h.nt h.coeff.nr,add_neg_cancel])

include he in
theorem Frame.second {x : Ser} (hh : x*u.k^2 ∈ w.reg) : OrdGe w.o x (w.o (B.h^2)) := by
  by_cases hn : x = 0
  · exact Or.inl hn
  have hh' := (w.mem.mp hh).resolve_left (mul_ne_zero hn (pow_ne_zero _ u.nk))
  rw [w.law.mul _ _ hn (pow_ne_zero _ u.nk),w.law.pow u.nk,he.eq_ord h.nt h.coeff.nr] at hh'
  right
  rw [w.law.pow B.hn,B.ho]
  push_cast at *
  linarith

include he in
theorem Frame.x_bound : OrdGe w.o (rx B) (w.o (B.h^2)) := by
  apply h.second he
  convert w.reg.add_mem he.riccati (w.reg.mul_mem (w.const (2*Complex.I))
    (w.reg.mul_mem (h.kh he) he.regspeed)) using 1
  simp only [rx,rate,tilt,map_mul,map_ofNat,map_neg]
  linear_combination -2*c Complex.I*u.k*c t*h.clock_mul

include he in
theorem Frame.k_bound (hi : IntegralTop w r L) (hm : B.m = 0) : rk B t L*u.k^2 ∈ w.reg := by
  have hn := u.cn
  convert w.div_const (w.reg.mul_mem (h.kh he) (he.k_bound h.nt h.coeff.nr hi)) u.n using 1
  simp only [rk,hm,mul_zero,add_zero,map_neg,map_mul,map_div₀]
  field_simp
  linear_combination -c t*u.k^2*h.clock_mul

include he in
theorem Frame.y_bound (hi : IntegralTop w r L) (hm : B.m = 0) : ry B L*u.k^2 ∈ w.reg := by
  convert w.reg.add_mem (w.reg.mul_mem (w.const t) (h.k_bound he hi hm))
    (w.reg.mul_mem (h.kh he) (he.y_bound h.nt hi)) using 1
  simp only [ry,rk,hm,mul_zero,add_zero,← h.spin,map_pow,map_mul,map_neg,
    map_div₀,map_sub,map_ofNat]
  ring

include he in
theorem Frame.integral (hi : IntegralTop w r L) (hm : B.m = 0) :
    ∃ x k y, Has (point B.square t r L x k y) B.square := by
  obtain ⟨a,ha⟩ := residue (pow_mem B.hm 2) (pow_ne_zero _ B.hn) (rx_mem B) (h.x_bound he)
  obtain ⟨b,hb⟩ := residue (pow_mem B.hm 2) (pow_ne_zero _ B.hn) (rk_mem B t L)
    (h.second he (h.k_bound he hi hm))
  obtain ⟨d,hd⟩ := residue (pow_mem B.hm 2) (pow_ne_zero _ B.hn) (ry_mem B L)
    (h.second he (h.y_bound he hi hm))
  exact ⟨_,_,_,h.read B.square (Layer.Tail.of_gt ha) (Layer.Tail.of_gt hb) (Layer.Tail.of_gt hd)⟩

omit h in
theorem integral (hc : u.Coeff r L) (hi : IntegralTop w r L) (he : Expansion w r L t) :
    let b := basis w hc.nr 0
    ∃ x k y, Has (point b.square t r L x k y) b.square := by
  have hf : Frame (basis w hc.nr 0) t r L := ⟨rfl,hc,he.spin⟩
  exact hf.integral he hi (by simp only [basis,map_zero,zero_mul])

omit h in
theorem resonant (checks : Check.EndTests) (hc : u.Coeff r L)
    (hi : IntegralTop w r L) (he : Expansion w r L t)
    (hg : u.g = -1) (hd : u.d₀ = 26/3) : 62*L^2+(44*u.W-164)*L+offset u = 0 := by
  obtain ⟨_,_,_,hj⟩ := integral hc hi he
  exact hj.quadratic checks (Base.s2 _) rfl rfl hg hd

end QS.ClockCurve.Curve.Branch
