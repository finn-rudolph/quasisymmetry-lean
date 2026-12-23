module

public import QS.Lib.ClockEndBalanceSlowLinearRead
public import QS.Lib.ClockEndBalanceSlowScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Eliminate the first oscillator at speed 2/3. In its own
units the two evaluations of the regular part of M give 70 and 7,
respectively. Their difference multiplies a nonzero amplitude. -/

public section

namespace QS.ClockCurve.Curve.Rates.SlowCase

open ActiveClock IntermediateField Linear

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b x : ℂ}

theorem Linear.Fit.obstruction (h : Fit f t a b x) (hl : w.index f.e = -1/3)
    (ho : w.o f.e ≤ w.o u.z-2*w.o u.k)
    (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x)) :
    x = 0 := by
  have hm := f.lift (h.base.m_shift ho hx)
  have hh := h.read (v := 0) (r := 7*u.n^2*x) checkedM (h.special hl h.system) (by
    rw [Point.masked_value _ _ Coupled.M_no,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,Cap.scaled_nat]
    exact hm)
  simp only [Form.prod,Form.val,Form.sq,Slice.Lift.n,Linear.U,show env f t a b x 2 = u.n from rfl,
    show env f t a b x 48 = x from rfl] at hh
  push_cast at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 u.nn)
  linear_combination hh/(46656*66*63)

namespace Limit

variable (h : Limit w t)
include h

theorem first_missing : ¬u.present 1 1 := by
  intro h₀
  have hi : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hi h₀).1
  let e := u.cosMode 1 1/u.K
  have hne : e ≠ 0 := div_ne_zero hn u.nK
  have hoe : w.o e = w.o u.z-2*w.o u.k := by
    unfold e
    rw [w.law.div hn u.nK,ho,K,w.law.pow u.nk,Nat.cast_one,one_mul,Nat.cast_ofNat]
  have hk := h.signed.hk
  have hr := h.clock
  have hg : Grid.Good w e := by
    refine ⟨div_mem (u.modes (by decide) hi).1 (pow_mem u.state.1 2),fun _ => ?_⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨f,a,b,r,hf,ha,hb,hv⟩ := h.select hg hne (by linarith)
  rw [hoe] at hf
  let x := r/(Complex.I*u.n)
  have hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x) := by
    rw [show Complex.I*u.n*x = r from mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero u.nn)]
    exact hb
  have hh : Fit f t a b x :=
    ⟨h,ha.tilt,ha.rate,ha.spin,f.lift hx,f.lift (h.sine hf hx)⟩
  have hz : r = 0 := by
    by_contra he
    have he' := (Place.small.unit hb he).2
    rw [w.law.div hne f.nz,hoe] at he'
    have hl : w.index f.e = -1/3 := by rw [EndPlace.index,div_eq_iff w.pole.ne]; linarith
    exact div_ne_zero he (mul_ne_zero Complex.I_ne_zero u.nn) (hh.obstruction hl hf hx)
  have hx' : x = 0 := by rw [show x = r/_ from rfl,hz,zero_div]
  obtain ⟨h₁,h₂⟩ := hh.system.trivial (h.min_index f) hx'
  exact hv ⟨h₁,h₂,hz⟩

end Limit

end QS.ClockCurve.Curve.Rates.SlowCase
