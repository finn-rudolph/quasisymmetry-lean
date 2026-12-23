module

public import QS.Lib.ClockEndBalanceGrid
public import QS.Lib.ClockCurveExclusionFractionModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Differentiation of an unknown integral polynomial plus one
first variation, without determining the integral coefficients. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Grid

open ActiveClock LaurentSeries TaylorField IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {x y : Ser} {a b d r : ℂ}

def speed (f : Grid w) := EndPlace.rate u (w.index f.e)

theorem Has.neg (h : f.Has x a b) : f.Has (-x) (-a) (-b) := by
  have he := (f.const (-1)).mul h
  rw [map_neg,map_one] at he
  convert he using 1 <;> ring

theorem Has.sub (h : f.Has x a b) (g : f.Has y d r) : f.Has (x-y) (a-d) (b-r) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Has.unique (h : f.Has x a b) (g : f.Has x d r) : b = r := by
  have he := h.sub g
  rw [sub_self] at he
  exact sub_eq_zero.mp he.coeffs.2

theorem Has.D (h : f.Has x a b) (hx : x ∈ u.E) (hp : f.Has u.P d r) :
    f.Has (derivative ℂ x) 0 (f.speed*b) := by
  obtain ⟨l,m,z,hz,he⟩ := h
  have hm : z ∈ u.E := by
    have hh : z = (x-(c a+c l*u.k⁻¹+c m*u.k⁻¹^2))/f.e := by
      rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ f.nz]
    rw [hh]
    exact div_mem (sub_mem hx (add_mem (add_mem (C_mem _ _) (mul_mem (C_mem _ _) (inv_mem u.state.1)))
      (mul_mem (C_mem _ _) (pow_mem (inv_mem u.state.1) _)))) f.alg
  have hg : AtValue w (derivative ℂ f.e/f.e) f.speed := w.log_near f.alg f.nz
  have hh := (hg.mul hz).add (hz.D hm)
  rw [add_zero] at hh
  have ht : f.Has (derivative ℂ (f.e*z)) 0 (f.speed*b) := by
    apply f.lift
    convert hh using 1
    rw [derivative_mul]
    have hn := f.nz
    field_simp
  have h₁ := ((f.const l).mul hp).step
  have h₂ := ((f.const (2*m)).mul hp).step.step
  rw [he]
  have h₃ := (ht.sub h₁).sub h₂
  rw [sub_zero,sub_zero,sub_zero,sub_zero] at h₃
  convert h₃ using 1
  rw [map_add,map_add,map_add,derivative_C,derivative_mul,derivative_mul,derivative_C,derivative_C,
    derivative_pow,derivative_inv u.nk,P,map_mul c,map_ofNat]
  have hn := u.nk
  field_simp
  ring

theorem Has.iter (h : f.Has x a b) (hx : x ∈ u.E) (hp : f.Has u.P d r) (j : ℕ) :
    f.Has ((derivative ℂ)^[j] x) (if j = 0 then a else 0) (f.speed^j*b) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc,ite_eq_right (Nat.succ_ne_zero _)]
    exact ih.D (Expansion.mem_iter hx j) hp

theorem Has.next (h : f.Has (x/u.k) a b) (hx : x ∈ u.E) (hp : f.Has u.P d r) :
    f.Has (derivative ℂ x/u.k) (d*a) ((d+f.speed)*b+r*a) := by
  convert (h.D (div_mem hx u.state.1) hp).add (hp.mul h) using 1
  · rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,P]
    have hn := u.nk
    field_simp
    ring
  · ring
  · ring

theorem Has.spin (h : f.Has (u.Y/u.k) a b) (hp : f.Has u.P d r) (j : ℕ) :
    f.Has ((derivative ℂ)^[j] u.Y/u.k) (d^j*a) (Fraction.response d f.speed a r b j) := by
  induction j with
  | zero => simpa [Fraction.response] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc,Fraction.response]
    exact ih.next (Expansion.mem_iter u.state.2.2.2.2.2 _) hp

end

end QS.ClockCurve.Curve.Grid
