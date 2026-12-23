module

public import QS.Data.TransverseAlgTaylor
public import QS.Proofs.TransverseAlgCancel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Nonresonant cancellation through order three. Only the logarithmic derivative of the third
radial comparison is needed. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [CharZero F] [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F]
  [CharZero F⸨X⸩] {w : Frame F} {c : Profile}

structure Stage (w : Frame F) (c : Profile) : Prop where
  v : w.v.coeff 1 = 0
  x : w.x.coeff 2 = -(w.x.coeff 1)^2
  x₂ : w.L (w.x.coeff 2) = 0
  x₃ : w.L (w.x.coeff 3) = 0
  u : w.u.coeff 2 = 0
  rate : w.L (w.v.coeff 2) = (6-algebraMap ℝ F c.e)*(w.x.coeff 1)^2/2
  log : w.L (w.L (w.v.coeff 2)) = 0

theorem Rows.linear (h : Rows w c) : w.v.coeff 1 = 0 := by
  have t : -32*w.v.coeff 1 = 0 := ((w.readN c).vanish h.N).1
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

theorem Rows.tilt_low (h : Rows w c) :
    w.x.coeff 2 = -(w.x.coeff 1)^2 ∧ w.L (w.x.coeff 2) = 0 ∧
    w.L (w.x.coeff 3) = 0 := by
  obtain ⟨t,r⟩ := w.riccati c h
  have a := (w.nil 2).1
  have b := (w.nil 3).1
  have e : w.L (-(w.x.coeff 1)^2) = 0 := by
    rw [map_neg,pow_two,w.L.leibniz,w.first.1]; simp
  have f := cancel_log a (by decide) t e
  refine ⟨shift_one a t e,f,cancel_log b (by decide) r ?_⟩
  rw [h.linear,zero_mul,sub_zero]
  simp only [w.L.leibniz,w.first.1,f,map_neg,w.log_num,neg_zero,smul_zero,add_zero]

theorem Rows.turn_low (h : Rows w c) : w.u.coeff 2 = 0 := by
  have e := ((w.readC c).vanish h.C).2.1
  simp only [h.linear,zero_mul,mul_zero,zero_add] at e
  have q : shift w.L 1 (shift w.L (-1) (shift w.L (-2) (w.u.coeff 2))) = 0 := by
    simp only [shift,map_add,w.L.leibniz,w.L.map_intCast,map_zero,smul_eq_mul]
    push_cast
    linear_combination e
  have u := (w.nil 2).2.2
  exact cancel_shift u (by decide : (-2 : ℤ) ≠ 0)
    (cancel_shift (u.shifted _) (by decide : (-1 : ℤ) ≠ 0)
      (cancel_shift ((u.shifted _).shifted _) (by decide : (1 : ℤ) ≠ 0) q))

theorem Rows.stage (h : Rows w c) : Stage w c := by
  obtain ⟨a,b,d⟩ := h.tilt_low
  have t := ((w.readQ c).vanish h.Q).2.1
  simp only [h.linear,b,map_zero,mul_zero,zero_mul,add_zero,zero_add] at t
  rw [a] at t
  have e : shift w.L 1 (w.L (w.v.coeff 2)) =
      (6-algebraMap ℝ F c.e)*(w.x.coeff 1)^2/2 := by
    rw [shift,Int.cast_one]
    linear_combination 3*t/8
  have l : w.L ((6-algebraMap ℝ F c.e)*(w.x.coeff 1)^2/2) = 0 := by
    simp only [div_eq_mul_inv,pow_two,w.L.leibniz,map_sub,w.log_num,log_real w.L,w.first.1,
      log_frac w.L,smul_zero,add_zero,sub_zero]
  have f := stop_log (w.nil 2).2.1
  exact ⟨h.linear,a,b,d,h.turn_low,shift_one f e l,cancel_log f (by decide) e l⟩

namespace Stage

variable (a : Stage w c) (h : Rows w c)
include a h

theorem quadratic : algebraMap ℝ F (profile c) * (w.x.coeff 1)^2 = 0 := by
  have n := ((w.readN c).vanish h.N).2.1
  simp only [a.v,a.x₂,a.log,map_zero,mul_zero,zero_mul,add_zero,zero_add] at n
  rw [a.x,a.rate] at n
  rw [profile,map_sub,map_ofNat]
  linear_combination 5*n/16

theorem speed :
    2*w.L (w.v.coeff 3) = w.x.coeff 1*w.L (w.v.coeff 2) ∧
    w.L (w.L (w.v.coeff 3)) = 0 := by
  have q := ((w.readQ c).vanish h.Q).2.2
  simp only [a.v,a.x₂,a.x₃,a.u,a.log,map_zero,mul_zero,zero_mul,add_zero,zero_add] at q
  have t := congrArg w.L q
  simp only [div_eq_mul_inv,map_neg,map_zero,map_add,w.L.leibniz,w.L.leibniz_pow,
    log_real w.L,w.log_num,log_frac w.L,w.L.map_one_eq_zero,w.first.1,w.first.2.2,
    a.x₂,a.x₃,a.log,smul_eq_mul,mul_zero,zero_mul,add_zero,zero_add,neg_zero,smul_zero] at t
  have e : shift w.L 1 (shift w.L 2 (w.L (w.v.coeff 3))) =
      w.x.coeff 1*w.L (w.v.coeff 2) := by
    simp only [shift,map_add,w.L.leibniz,w.L.map_intCast,map_zero,smul_eq_mul]
    push_cast
    linear_combination 3*t/8
  have l : w.L (w.x.coeff 1*w.L (w.v.coeff 2)) = 0 := by
    rw [w.L.leibniz,w.first.1,a.log]; simp
  have f := stop_log (w.nil 3).2.1
  have u := shift_one (f.shifted _) e l
  exact ⟨shift_two f u l,cancel_log f (by decide) u l⟩

set_option maxHeartbeats 1000000 in -- differentiate the third coefficient of N
theorem cubic : (algebraMap ℝ F (profile c)+4)*(w.x.coeff 1)^3 = 0 := by
  obtain ⟨v,b⟩ := a.speed h
  have q := ((w.readN c).vanish h.N).2.2
  simp only [a.v,a.x₂,a.x₃,a.u,a.log,b,map_zero,mul_zero,zero_mul,add_zero,zero_add] at q
  have t := congrArg w.L q
  simp only [div_eq_mul_inv,map_neg,map_zero,map_add,w.L.leibniz,w.L.leibniz_pow,
    log_real w.L,w.log_num,log_frac w.L,w.L.map_one_eq_zero,w.first.1,w.first.2.2,
    a.x₂,a.x₃,a.log,b,smul_eq_mul,mul_zero,zero_mul,add_zero,zero_add,neg_zero,smul_zero] at t
  rw [profile,map_sub,map_ofNat]
  linear_combination 3*t/16 + (7*algebraMap ℝ F c.e/10-5/8)*v - 2*w.x.coeff 1*a.rate

end Stage

theorem first (h : Rows w c) : First w c :=
  ⟨h.linear,h.stage.quadratic h,h.stage.cubic h⟩

end

end QS.RankTransverse.V.Fast
