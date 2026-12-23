module

public import QS.Lib.ClockEndBalanceMatchedPolar
public import QS.Lib.ClockEndBalanceMatchedPick
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! M alone suffices for the remaining nonintegral input at 2/3.
The forced variation of the Riccati correction has already been
included. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock IntermediateField LaurentSeries

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t x : ℂ}

theorem Trial.zero (h : Trial f t 0 (-3*x/2) 0 (3*x))
    (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x))
    (hl : w.index f.e = -1/3) : x = 0 := by
  obtain ⟨d,hd⟩ := h.lower hx hl
  have hm := (h.sample hx).residual rfl hd (by
    rw [h.match₂.hr,h.match₂.ht,hl]; unfold elim; push_cast; ring)
  rw [h.match₂.hr,h.match₂.ht,hl] at hm
  unfold mval at hm
  push_cast at hm
  apply mul_left_cancel₀ (pow_ne_zero 2 u.nn)
  linear_combination -18*hm/341+720*u.n^2*x*h.match₂.ht/341

theorem Matched.absent (h : Matched w t) : ¬u.present 1 1 := by
  intro hp
  have hi : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hi hp).1
  let e := u.cosMode 1 1/u.K
  have hk := h.fast.sign.hk
  have hne : e ≠ 0 := div_ne_zero hn u.nK
  have he : w.o e = w.o u.z - 2*w.o u.k := by
    unfold e
    rw [w.law.div hn u.nK,ho,K,w.law.pow u.nk,Nat.cast_one,one_mul,Nat.cast_ofNat]
  have hh := h.hr
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hh
  have hg : Grid.Good w e := by
    refine ⟨div_mem (u.modes (by decide) hi).1 (pow_mem u.state.1 2),fun _ => ?_⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨f,a,b,v,j,r,hf,ha,hb,hv⟩ := h.choose hg hne (by linarith)
  by_cases hr : r = 0
  · rw [hr] at hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.vanish hb
    exact hv ⟨h₁,h₂,h₃,h₄,hr⟩
  let x := r/(Complex.I*u.n)
  have hx : Complex.I*u.n*x = r := mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero u.nn)
  have hl : w.index f.e = -1/3 := by
    have h₀ := (Place.small.unit hb hr).2
    rw [w.law.div hne f.nz] at h₀
    rw [EndPlace.index,div_eq_iff w.pole.ne]
    linarith
  rw [← hx] at hb
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ha.forced hb hl
  exact hr (by rw [← hx,ha.zero hb hl,mul_zero])

end QS.ClockCurve.Curve.Rates.Indicial
