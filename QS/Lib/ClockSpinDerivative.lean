module

public import QS.Lib.ClockSpinVariation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Fractional coefficients propagate with logarithmic rate
−in S. This generalizes the derivative rule at full speed. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Fraction w} {t r d a b : ℂ} {x : Ser}

theorem Fraction.Has.deriv (h : f.Has x a d) (hx : x ∈ u.E) (hp : f.Has u.P r b) :
    f.Has (derivative ℂ x) 0 (f.speed*d) := by
  obtain ⟨l,j,hl⟩ := h
  refine ⟨-(l*r),j*(Complex.I*((-3*u.d.profiles.n/2:ℝ):ℂ)),?_⟩
  have he := w.reg.add_mem hl.regular (w.const d)
  rw [sub_add_cancel] at he
  have hh := w.D_small (div_mem (sub_mem (sub_mem (sub_mem hx (C_mem _ _))
    (div_mem (C_mem _ _) u.state.1)) (mul_mem (C_mem _ _) f.skip_mem)) f.alg) he
  have hm := ((hh.add (f.log.mul he)).add
    (hl.mul (w.const f.speed))).sub (hp.lower.mul (w.const l))
  convert hm using 1
  simp only [map_zero,map_neg,map_mul,map_sub,div_eq_mul_inv,derivative_mul,
    derivative_C,derivative_inv u.nk,derivative_inv f.nz,f.D_skip]
  rw [show derivative ℂ u.k = u.P*u.k by rw [P,div_mul_cancel₀ _ u.nk]]
  have hn := u.nk
  have ht := f.nz
  field_simp
  ring

theorem Fraction.Has.deriv_k (h : f.Has (x/u.k) a d) (hx : x ∈ u.E)
    (hp : f.Has u.P r b) :
    f.Has (derivative ℂ x/u.k) (r*a) ((r+f.speed)*d+b*a) := by
  convert (h.deriv (div_mem hx u.state.1) hp).add (hp.mul h) using 1
  · rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,P]
    have hn := u.nk
    field_simp
    ring
  all_goals ring

namespace SpinJet.Variation

def params (t a b : ℂ) (f : Fraction w) : Params u :=
  ⟨Complex.I,t,2/3,3/2,a,b,f.order,0,0⟩

structure Perturb (t : ℂ) (f : Fraction w) (a b : ℂ) : Prop extends Base w t where
  tilt₁ : f.Has u.x (-Complex.I*u.n) 0
  speed₁ : f.Has u.P (speed₀ u) a
  spin₁ : f.Has (u.Y/u.k) t b

theorem order_bound (h : Base w t) (f : Fraction w) : f.order < 4/3 := by
  have hi := h.index
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hi
  rw [Fraction.order,EndPlace.index,← neg_div,div_lt_iff_of_neg w.pole]
  linarith [f.bound]

theorem rate_val (t a b : ℂ) (f : Fraction w) :
    rate.val (params t a b f).env = f.speed := by
  change ((-1:ℤ):ℂ)*(Complex.I*(u.n*(f.order:ℂ))) = _
  rw [Fraction.speed]
  push_cast
  ring

theorem speed_val (t a b : ℂ) (f : Fraction w) :
    speed.hi.val (params t a b f).env = speed₀ u := by
  change Complex.I*(u.n*(2/3)) = _
  rw [speed₀,mul_assoc]

theorem raised_val (v : Form) (z : Params u) (j : ℕ) :
    (Slice.Lift.raised v j).val z.env = (v.val z.env)^j := by
  induction j with
  | zero => simp [Slice.Lift.raised,Form.val]
  | succ i ih => rw [Slice.Lift.raised,Form.val,ih,pow_succ']

namespace Perturb

variable (h : Perturb t f a b)
include h

theorem p_slot (j : ℕ) : f.Has ((derivative ℂ)^[j] u.p)
    ((pSlot j).hi.val (params t a b f).env) (f.speed^j*a) := by
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply,u.pn]
    change f.Has _ (Complex.I*(u.n*(2/3-1))) _
    convert h.speed₁.add h.tilt₁ using 1
    · rw [speed₀]; ring
    · ring
  | succ j ih =>
    rw [Function.iterate_succ_apply',pSlot,Form.val,Int.cast_zero,pow_succ',mul_assoc]
    exact ih.deriv (Expansion.mem_iter u.state.2.2.2.2.1 j) h.speed₁

theorem y_slot (j : ℕ) : f.Has ((derivative ℂ)^[j] u.Y/u.k)
    ((ySlot j).hi.val (params t a b f).env) ((y j).val (params t a b f).env) := by
  induction j with
  | zero => exact h.spin₁
  | succ j ih =>
    rw [Function.iterate_succ_apply',ySlot,y]
    simp only [Form.val,rate_val,speed_val]
    exact ih.deriv_k (Expansion.mem_iter u.state.2.2.2.2.2 j) h.speed₁

end Perturb

end SpinJet.Variation

end

end QS.ClockCurve.Curve
