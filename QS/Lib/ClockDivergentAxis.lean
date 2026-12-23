module

public import QS.Lib.ClockDivergentCode
public import QS.Lib.ClockEndBalanceFast
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The velocity is the actual logarithmic derivative, so the positive
coefficients of P are independent inputs. Use HY directly. In terms of
the original spin this variable equals HT + nH³. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock Packed IntegerJet Coeffs LaurentSeries IntermediateField PressureRowModel TaylorField

noncomputable section

variable {u : Curve} {w : EndPlace u} {J : IntegerJet w 1 3} {t b : ℂ}

/-- The first pair vanishes. The second may be matched. No hypotheses
on the third pair, nor any prescribed profile values, are required. -/
structure Frame (J : IntegerJet w 1 3) (t b : ℂ) : Prop where
  ready : J.Ready (u.Y/u.k)
  tilt : AtValue w u.x (-(Complex.I*u.n))
  spin : AtValue w (u.Y/u.k) t
  absent : ¬u.present 1 1
  wave : J.Good (u.cosMode 2 2/(u.K*u.k))
  cos : AtValue w (u.cosMode 2 2/(u.K*u.k)) (Complex.I*(u.n^2*b))

def env (J : IntegerJet w 1 3) (t b : ℂ) (i : ℕ) : ℂ :=
  if 25 ≤ i ∧ i < 39 then vars u.d i u.s else
  match i with
  | 0 => Complex.I
  | 1 => w.index u.k
  | 2 => u.n
  | 3 => u.n⁻¹
  | 4 => t
  | 5 => b
  | 6 => J.coeff 1 u.x
  | 7 => J.coeff 2 u.x
  | 8 => J.coeff 3 u.x
  | 9 => J.coeff 1 u.P
  | 10 => J.coeff 2 u.P
  | 11 => J.coeff 3 u.P
  | 12 => J.coeff 1 (u.Y/u.k)
  | 13 => J.coeff 2 (u.Y/u.k)
  | 14 => J.coeff 3 (u.Y/u.k)
  | 15 => J.coeff 1 (u.cosMode 2 2/(u.K*u.k))
  | 16 => J.coeff 2 (u.cosMode 2 2/(u.K*u.k))
  | 17 => J.coeff 3 (u.cosMode 2 2/(u.K*u.k))
  | 18 => J.coeff 3 (u.sinMode 2 2/(u.K*u.k))
  | 39 => u.d.profiles.b 4 0
  | _ => 0

theorem gives_sub {X : ℕ → ℂ} {p q : Packed} {a b : ℂ} (ha : Gives X p a) (hb : Gives X q b) :
    Gives X (sub p q) (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

namespace Frame

variable (h : Frame J t b)
include h

theorem tilt_fits : J.Fits (env J t b) Divergent.tilt u.x := by
  refine ⟨h.ready.tilt,fun j hj => ?_⟩
  cases j with
  | zero =>
    rw [J.zero h.tilt]
    exact ((var _ 0).mul (var _ 2)).neg
  | succ j =>
    have : j ≤ 2 := by omega
    interval_cases j <;> exact var _ _

theorem speed_fits : J.Fits (env J t b) speed u.P := by
  refine ⟨h.ready.speed,fun j hj => ?_⟩
  cases j with
  | zero =>
    rw [J.zero J.speed]
    exact ((var _ 0).mul (var _ 2)).mul (var _ 1)
  | succ j =>
    have : j ≤ 2 := by omega
    interval_cases j <;> exact var _ _

theorem spin_fits : J.Fits (env J t b) Divergent.spin (u.Y/u.k) := by
  refine ⟨h.ready.spin,fun j hj => ?_⟩
  cases j with
  | zero => rw [J.zero h.spin]; exact var _ 4
  | succ j =>
    have : j ≤ 2 := by omega
    interval_cases j <;> exact var _ _

theorem p_fits (k : ℕ) :
    J.Fits (env J t b) (axial false k) ((derivative ℂ)^[k] u.p) := by
  induction k with
  | zero =>
    rw [u.pn]
    exact h.speed_fits.add h.tilt_fits
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv (Expansion.mem_iter u.state.2.2.2.2.1 _) h.speed_fits

theorem Y_fits (k : ℕ) :
    J.Fits (env J t b) (axial true k) (J.H * (derivative ℂ)^[k] u.Y) := by
  induction k with
  | zero =>
    rw [IntegerJet.H,pow_one,inv_mul_eq_div]
    exact h.spin_fits
  | succ k ih =>
    have hm := mul_mem J.alg (Expansion.mem_iter u.state.2.2.2.2.2 k)
    have hh := (ih.deriv hm h.speed_fits).add (h.speed_fits.mul ih)
    rw [derivative_mul,J.H_D,Nat.cast_one,map_neg,map_one] at hh
    rw [Function.iterate_succ_apply']
    convert hh using 1
    · rfl
    ring

theorem ric_eq (j : ℕ) (hj : j+1 ≤ 3) : Gives (env J t b) (ric j) 0 := by
  have ht := h.tilt_fits
  have hd := (ht.deriv u.state.2.2.2.1 h.speed_fits).get _ hj
  have hm := (ht.mul ht).get _ hj
  have hy : Gives (env J t b) (times (times (const 2) (v 2)) (Divergent.spin j))
      (2*u.n*J.coeff j (u.Y/u.k)) := by
    simpa only [Int.cast_ofNat,show env J t b 2 = u.n from rfl] using ((num (env J t b) 2).mul (var _ 2)).mul
      (h.spin_fits.get j (by omega))
  have hh := gives_sub (gives_sub hd hm) hy
  rw [J.coeff_D hj ht.good u.state.2.2.2.1 h.ready.speed,J.product hj ht.good ht.good,
    h.ready.riccati hj,ite_eq_right (by omega),mul_zero,sub_zero,add_sub_cancel_left,sub_self] at hh
  exact hh

end Frame

end

end QS.ClockCurve.Curve.Divergent
