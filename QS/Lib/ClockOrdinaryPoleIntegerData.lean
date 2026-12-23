module

public import QS.Lib.ClockOrdinaryPoleIntegerCode
public import QS.Lib.ClockOrdinaryPoleTerms
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Place the integral jet in the comparison. The first three
coefficients of each oscillator are free in these tests. Riccati
gives the two elimination rules used for the tilt and speed. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series

open Polynomial (X C)

variable {u : Curve} {v : Place} {h : OrdinaryPole u v} {a r : ℂ}

private theorem mul₁ (p s : Polynomial ℂ) :
    (p*s).coeff 1 = p.coeff 0*s.coeff 1 + p.coeff 1*s.coeff 0 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

private theorem mul₂ (p s : Polynomial ℂ) :
    (p*s).coeff 2 = p.coeff 0*s.coeff 2 + p.coeff 1*s.coeff 1 + p.coeff 2*s.coeff 0 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

namespace Approx

theorem ric (w : Approx h a r 0 3) :
    w.p.coeff 1 * a = 2*a*w.x.coeff 1 ∧
    w.p.coeff 2 * a - r*w.x.coeff 2 = 2*a*w.x.coeff 2 + (w.x.coeff 1)^2 + u.n^2 := by
  have hn := u.nk
  have hd := nP u
  have hh := w.hp.mul (w.hx.add (w.hx.D (div_mem u.state.2.2.2.1 u.state.1)))
  have ht := Fits.phase h 3
  have he := ((w.hx.mul w.hx).add ((ht.pow 2).mul (Fits.num h 3 (u.n^2)))).add
    (((ht.pow 6).mul (Fits.num h 3 (-u.n^2))).add
      ((ht.pow 3).mul ((Fits.num h 3 (2*u.n)).mul w.hy)))
  have ee : u.P/u.k * (u.x/u.k + derivative ℂ (u.x/u.k) / u.P) =
      u.x/u.k*(u.x/u.k) + q u^2*c (u.n^2) +
        (q u^6*c (-u.n^2) + q u^3*(c (2*u.n)*(u.Y/u.k))) := by
    rw [div_eq_mul_inv u.x,derivative_mul,derivative_inv hn,k_D,u.Dx,q,K,
      map_mul,map_ofNat,map_neg,map_pow]
    field_simp
    ring
  rw [ee] at hh
  have hp := Polynomial.X_pow_dvd_iff.mp (hh.same he)
  have h₁ := hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_X_pow_mul',
    mul₁,mul₂,Probe.flow_coeff,w.x₀,w.p₀] at h₁ h₂
  norm_num at h₁ h₂
  constructor
  · linear_combination h₁
  rw [← map_pow,Polynomial.coeff_C_zero] at h₂
  linear_combination h₂

theorem linear_speed (w : Approx h r r 0 3) (hr : r ≠ 0) : w.p.coeff 1 = 2*w.x.coeff 1 := by
  apply mul_right_cancel₀ hr
  linear_combination w.ric.1

theorem fast_tilt (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) :
    w.x.coeff 2 = 4*r*((w.x.coeff 1)^2 + u.n^2) := by
  linear_combination 4*r*w.ric.2 + 4*w.x.coeff 2*hr

end Approx

namespace Integral

def env (w : Approx h a r 0 3) (i : ℕ) : ℂ :=
  if i = 2 then u.n else if i = 3 then u.n⁻¹ else if i < 25 then (w.modes i).coeff 0 else
  if i < 39 then (PressureRowModel.vars u.d i u.s : ℂ) else
  if i = 39 then r else if i < 43 then w.x.coeff (i-39) else
  if i < 46 then w.p.coeff (i-42) else if i < 49 then w.y.coeff (i-45) else
  (w.modes (i%30)).coeff (i/30)

theorem data {l : Bool} (w : Approx h (if l then r else 0) r 0 3) :
    (state l).Data (.int h 3) (env w) := by
  refine ⟨?_,⟨w.x,w.hx,?_⟩,⟨w.p,w.hp,?_⟩,⟨w.y,w.hy,?_⟩,rfl,rfl,?_⟩
  · exact Int.cast_one
  · intro j hj
    interval_cases j
    · rw [w.x₀]
      cases l
      · exact Int.cast_zero.symm
      rfl
    all_goals rfl
  · intro j hj
    interval_cases j
    · exact w.p₀
    all_goals rfl
  · intro j hj
    interval_cases j
    · exact w.y₀.trans Int.cast_zero.symm
    all_goals rfl
  intro i hi hj
  change (Probe.int h 3).Has (env w) _ (tail i)
  by_cases ht : i < 25
  · refine ⟨_,w.hm i hi ht,?_⟩
    intro j hj'
    interval_cases i <;> interval_cases j <;> rfl
  have he : jetVars u.d u.s i = c (PressureRowModel.vars u.d i u.s) := by
    interval_cases i <;> exact taylor_const _ _
  rw [he,tail,ite_eq_right ht]
  apply Probe.cn
  rw [Form.val,env,ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 3),
    ite_eq_right ht,ite_eq_left hj]

theorem row_zero {l : Bool} (w : Approx h (if l then r else 0) r 0 3)
    {p : CPoly} {d i : ℕ} (hg : p.all (guard d) = true) (hi : i ≤ 3)
    (he : Cert.eval (jetVars u.d u.s) p = 0) : (rowAt l p d i).val (env w) = 0 := by
  have hh := (data (l := l) w).input.eval hg
  rw [he,zero_div] at hh
  exact hh.zero i hi

theorem d_val (w : Approx h a r 0 3) : Code.d.val (env w) = u.d₀ := by
  simp only [Code.d,Form.sum,Form.val,env,PressureRowModel.vars,d₀]
  norm_num
  ring

theorem delta_val (w : Approx h a r 0 3) : Linear.Δ.val (env w) = u.Δ := by
  change (u.d.profiles.b 0 2 : ℂ) + ((-1:ℤ):ℂ)*u.d.profiles.b 2 0 = _
  rw [Int.cast_neg,Int.cast_one,neg_one_mul]
  exact (sub_eq_add_neg _ _).symm

theorem c_val (w : Approx h a r 0 3) : Linear.C₀.val (env w) = u.C₀ := by
  change (u.d.profiles.b 3 0 : ℂ) + ((-1:ℤ):ℂ)*u.d.profiles.b 1 2 = _
  rw [Int.cast_neg,Int.cast_one,neg_one_mul]
  exact (sub_eq_add_neg _ _).symm

theorem pi_val (w : Approx h a r 0 3) : Code.pi.val (env w) = piProfile u := by
  simp only [Code.pi,Form.sum,Form.prod,Form.val,env,PressureRowModel.vars,piProfile,Curve.B,
    Curve.C₂₁]
  norm_num
  ring

end Integral
end Series

end

end QS.ClockCurve.Curve.OrdinaryPole
