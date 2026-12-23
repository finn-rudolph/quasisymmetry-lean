module

public import QS.Lib.ClockEndBalanceIndicialRead
public import QS.Lib.ClockEndBalanceMatchedRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! First variation with a nonzero leading second oscillator.
Use the Riccati correction itself as a fourth axial variable. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock IntermediateField LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b v j : ℂ}

structure Matched (w : EndPlace u) (t : ℂ) : Prop where
  fast : Fast w 1 t 0 (5*t/18)
  hr : w.index u.k = 2/3
  ht : t^2 = -1/6

structure Trial (f : Grid w) (t a b v j : ℂ) : Prop where
  match₂ : Matched w t
  early : 2*w.o f.e ≤ -3*w.o u.k
  rate : f.Has u.P (EndPlace.rate u (w.index u.k)) (Complex.I*u.n*a)
  spin : f.Has (u.Y/u.k) t (t*b)
  vcos : f.Has (u.cosMode 2 2/(u.K*u.k)) (Complex.I*(u.n^2*(5*t/18))) (Complex.I*u.n^2*(t*v))
  corr : f.Has (u.tiltCorrection u.k) (-3*Complex.I*t/2) (Complex.I*t*j)

theorem select_five {x y z d e : Ser} (hk : w.o u.k < 0) (hx : Grid.Good w x)
    (hy : Grid.Good w y) (hz : Grid.Good w z) (hd : Grid.Good w d)
    (he : Grid.Good w e) (hn : e ≠ 0) (hl : w.o e < -3*w.o u.k) :
    ∃ (f : Grid w) (a b c j r : ℂ), w.o f.e ≤ w.o e ∧
      AtValue w (x/f.e) a ∧ AtValue w (y/f.e) b ∧ AtValue w (z/f.e) c ∧
      AtValue w (d/f.e) j ∧ AtValue w (e/f.e) r ∧
      ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ j = 0 ∧ r = 0) := by
  by_cases hh : d ≠ 0 ∧ w.o d < w.o e
  · obtain ⟨f,a,b,c,j,hf,ha,hb,hc,hj,hv⟩ := Grid.select hk hx hy hz hd hh.1 (hh.2.trans hl)
    have hr : AtValue w (e/f.e) 0 := by
      apply Coupled.zero
      right
      rw [w.law.div hn f.nz]
      linarith [hh.2]
    exact ⟨f,a,b,c,j,0,hf.trans hh.2.le,ha,hb,hc,hj,hr,
      fun h => hv ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩
  obtain ⟨f,a,b,c,r,hf,ha,hb,hc,hr,hv⟩ := Grid.select hk hx hy hz he hn hl
  have hj : d/f.e ∈ w.reg := by
    by_cases h₀ : d = 0
    · rw [h₀,zero_div]; exact w.reg.zero_mem
    right
    rw [w.law.div h₀ f.nz]
    exact sub_nonneg.mpr (hf.trans (le_of_not_gt (fun h => hh ⟨h₀,h⟩)))
  obtain ⟨j,hj⟩ := w.regular_value (div_mem hd.alg f.alg) hj
  exact ⟨f,a,b,c,j,r,hf,ha,hb,hc,hj,hr,fun h => hv ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩⟩

namespace Matched

variable (h : Matched w t)
include h

theorem real_B : u.B = 0 := by
  let z := rapid w 1 t 0 (5*t/18)
  have hv : z.profile u₁ := (Point.fast_rows h.fast.coupled.fit rfl).1
  have h₀ : z.env 27-z.env 25 = u.Δ := rfl
  have h₁ : z.env 26 = u.B := rfl
  simp only [Point.profile,u₁,u₀,Form.sum,Form.sq,Form.prod,Form.val,Slice.Lift.neg,
    z.j_val,z.s_val,z.r_val,z.a_val,z.t_val,h₁] at hv
  rw [show z.r = w.index u.k from rfl,show z.s = 1 from rfl,show z.a = 0 from rfl,
    show z.t = t from rfl,h.hr] at hv
  push_cast at hv
  have he : u.Δ + Complex.I*u.B = 1/9 := by
    rw [← h₀]
    linear_combination -hv/6-5*h.ht/3
  have hc := congrArg (starRingEnd ℂ) he
  have hd : u.Δ-Complex.I*u.B = 1/9 := by simpa [Δ,Curve.B,sub_eq_add_neg,map_ofNat] using hc
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (he-hd)/2

theorem correction : AtValue w (u.tiltCorrection u.k) (-3*Complex.I*t/2) := by
  obtain ⟨z,hz,he⟩ := h.fast.coupled.tilt_residue rfl (by rw [h.hr]; norm_num)
  rw [h.hr] at he
  push_cast at he
  have hh : z = -3*Complex.I*t/2 := by linear_combination 3*Complex.I*he/4 + z*Complex.I_sq
  rwa [← hh]

end Matched

end

end QS.ClockCurve.Curve.Rates.Indicial
