module

public import QS.Lib.IndependentClockExclusionStationScalar
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring

/-! Euler differentiation kills every bounded coefficient at the
second place, including all derivatives of the scaled spin jets. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock MomentField LaurentSeries TaylorField Edge

noncomputable section

variable {u : Site} {f : Fibre u}

theorem jet_step (n : ℕ) (hn : n < 6) :
    f.coord (12+(n+1)) = f.j*(f.D (f.coord (12+n))+(f.v-f.x)*f.coord (12+n)) := by
  have he := f.good_slot (12+n)
  have hw : Edge.base.w (12+n) = 1 := by
    unfold Edge.base Edge.Vertex.w Weight.curvature Weight.spin Weight.rate
    split_ifs <;> simp <;> omega
  rw [hw,zpow_one] at he
  rw [f.coord_Y (by omega),f.coord_Y (by omega),← f.Y_step he]
  rw [jets,jet_Y _ _ _ hn,jet_Y _ _ _ hn.le,
    Function.iterate_succ_apply',taylor_deriv]

theorem p_step : f.coord 7 = f.j*f.D (f.coord 6) := by
  have he := f.good_slot 6
  rw [show Edge.base.w 6 = 0 by decide,zpow_zero,mul_one] at he
  rw [f.coord_other (by decide),f.coord_other (by decide),f.diff he,
    ← f.rate_value,← f.rate_good.prod (f.good_diff he),normalized,
    mul_div_cancel₀ _ (u.rate_ne f.r)]
  change u.ρ (u.jets (5+2)) = u.ρ (derivative ℂ (u.jets (5+1)))
  rw [jets,jet_p _ _ 2 (by decide),jet_p _ _ _ (by decide)]
  congr 1
  exact taylor_deriv _ _

namespace Watch

variable (p : Watch f) {r t : p.L}

def J := p.ι (orientation f.r)
def K := p.ι (orientation f.r*u.N)

theorem J_sq : p.J^2 = -1 := by rw [J,← map_pow,j_sq,map_neg,map_one]
theorem K_ne : p.K ≠ 0 := (map_ne_zero_iff _ p.ι.injective).mpr
  (mul_ne_zero (Site.j_ne _) u.N_ne)
theorem rate : Special p.ho f.j p.K := p.val _

theorem at6 : Special p.ho (f.coord 6) 0 := by
  rw [f.coord_dv]
  simpa only [mul_zero] using (p.rate.pow 2).mul (p.deriv p.v_bound)

theorem at7 : Special p.ho (f.coord 7) 0 := by
  rw [p_step]
  simpa only [mul_zero] using p.rate.mul (p.deriv p.at6.bound)

theorem atY (hv : Special p.ho f.v (1-r)) (hy : Special p.ho f.y t)
    (n : ℕ) (hn : n ≤ 6) :
    Special p.ho (f.coord (12+n)) (p.K^n*((-r)^n*t)) := by
  induction n with
  | zero => simpa only [Nat.add_zero,f.coord_y,pow_zero,one_mul] using hy
  | succ n ih =>
    have hh := ih (by omega)
    rw [jet_step n hn]
    convert p.rate.mul ((p.deriv hh.bound).add ((hv.sub p.tilt).mul hh)) using 1
    ring

end Watch
end
end QS.ClockExclusion.Site.Fibre
