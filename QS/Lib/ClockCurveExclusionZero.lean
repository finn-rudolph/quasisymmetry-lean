module

public import QS.Lib.ClockCurveExclusionUnitBounds
public import QS.Lib.ActiveClockFieldRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Coefficients of the connection in the null frame at a zero of k over infinity. The symbol j
can be either local sign. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock TaylorField LaurentSeries
open scoped ContDiff

noncomputable section

variable {u : Curve} {w : EndPlace u} {j : ℂ}

def shift (u : Curve) (j : ℂ) := u.x - c (j*u.n)/u.K

structure ZeroFrame {u : Curve} (w : EndPlace u) (j : ℂ) : Prop where
  hk : 0 < w.o u.k
  hj : j^2 = -1
  hx : u.shift j ∈ w.reg

theorem shift_E (u : Curve) (j : ℂ) : u.shift j ∈ u.E :=
  sub_mem u.state.2.2.2.1 (div_mem (C_mem _ _) (pow_mem u.state.1 _))

theorem shift_eq (u : Curve) (hj : j^2 = -1) :
    2*c u.n*(u.T + c j*(u.shift j + u.P)) =
      u.K*(derivative ℂ (u.shift j) - (u.shift j)^2 - c u.n^2) := by
  have he : c j^2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
  have hk := u.nK
  rw [shift, div_eq_mul_inv, map_sub, derivative_mul, derivative_C, laurentD.inv, u.DK,
    u.Dx, u.Yn, map_mul c]
  field_simp
  linear_combination -(c u.n^2) * he

namespace ZeroFrame

variable (h : ZeroFrame w j)
include h

theorem sq : c j ^ 2 = -1 := by rw [← map_pow, h.hj, map_neg, map_one]

theorem curvature : u.d.k ∈ germs w.ring u.s :=
  ⟨u.hr.curvature.contDiffAt (u.hr.isOpen.mem_nhds u.hs), u.state.1, Or.inr h.hk.le⟩

theorem K_mem : u.K ∈ w.ring := pow_mem h.curvature.2 2

theorem shift_mem : u.shift j ∈ w.ring := ⟨u.shift_E j, h.hx⟩

omit h in
theorem speed (w : EndPlace u) : u.P ∈ w.ring :=
  ⟨div_mem (u.E_closed _ u.state.1) u.state.1, w.P_mem⟩

theorem torsion : u.d.τ ∈ germs w.ring u.s := by
  have hd := w.stable _ h.shift_mem
  have hn := scalar_mem w.ring u.n
  have hr := div_scalar_mem
    (mul_mem h.K_mem (sub_mem (sub_mem hd (pow_mem h.shift_mem 2)) (pow_mem hn 2))) (2*u.n)
  rw [← u.shift_eq h.hj, map_mul c, map_ofNat c,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne u.cn)] at hr
  have ht := sub_mem hr (mul_mem (scalar_mem _ j) (add_mem h.shift_mem (speed w)))
  rw [add_sub_cancel_right, T] at ht
  refine ⟨u.hr.torsion.contDiffAt (u.hr.isOpen.mem_nhds u.hs), ?_⟩
  simpa only [sub_add_cancel] using add_mem ht (scalar_mem w.ring u.d.profiles.I₂)

theorem sigma : taylorAt u.d.σ u.s + c j / u.K ∈ w.ring := by
  have he := div_scalar_mem h.shift_mem (-u.n)
  have hp : u.x = -c u.n * taylorAt u.d.σ u.s := x_eq _ _
  convert he using 1
  rw [shift, hp, map_mul c, map_neg c]
  have hn := u.cn
  have hk := u.nK
  field_simp
  ring

end ZeroFrame

end

end QS.ClockCurve.Curve
