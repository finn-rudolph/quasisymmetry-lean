module

public import QS.Lib.ClockSpinLeading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Only the positive determination of the speed can equal 2/3.
Riccati then supplies the first tilt correction. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {t : ℂ}

def speed₀ (u : Curve) := Complex.I*u.n*(2/3)

structure Base (w : EndPlace u) (t : ℂ) : Prop where
  hs : u.Slow
  hk : w.o u.k < 0
  index : w.index u.k = 2/3
  signed : AtValue w u.x (-Complex.I*u.n)
  spin : t^2 = -1
  hy : AtValue w (u.Y/u.k) t

theorem start (hs : u.Slow) (hk : w.o u.k < 0) : ∃ t, Base w t := by
  have hr := hs.2.1.spin_bound hk
  have hy : w.small (u.Y/u.K) := by
    rw [K,pow_two,← div_div,div_eq_inv_mul (u.Y/u.k)]
    exact (w.small_inv hk).mul hr
  obtain ⟨t,ht⟩ := w.residue (u.mem_E.mp (div_mem u.state.2.2.2.2.2 u.state.1))
    hr u.nz w.pole.ne
  rcases w.signed hk hy with hx | hx
  · let z : Params u := ⟨Complex.I,t,w.index u.k,0,0,0,0,0,0⟩
    have h : Lead w z := ⟨hs,hk,Complex.I_sq,hx,w.speed_near,ht⟩
    obtain ⟨h₁,h₂⟩ := h.fixed
    change (w.index u.k:ℂ) = 2/3 at h₁
    exact ⟨t,hs,hk,by apply Rat.cast_injective (α := ℂ); push_cast; exact h₁,hx,h₂,ht⟩
  · let z : Params u := ⟨-Complex.I,t,-(w.index u.k:ℂ),0,0,0,0,0,0⟩
    have h : Lead w z := by
      refine ⟨hs,hk,?_,?_,?_,ht⟩
      · exact (neg_sq Complex.I).trans Complex.I_sq
      · change AtValue w u.x (- -Complex.I*u.n)
        rw [neg_neg]
        exact hx
      · change AtValue w u.P (-Complex.I*u.n*(-(w.index u.k:ℂ)))
        rw [neg_mul,neg_mul_neg]
        exact w.speed_near
    have h₁ := h.fixed.1
    change -(w.index u.k:ℂ) = 2/3 at h₁
    have he : -w.index u.k = 2/3 := by apply Rat.cast_injective (α := ℂ); push_cast; exact h₁
    linarith [w.positive hk]

namespace Base

variable (h : Base w t)
include h

theorem nt : t ≠ 0 := by
  intro hz
  have he := h.spin
  rw [hz] at he
  norm_num at he

theorem speed : AtValue w u.P (speed₀ u) := by
  have hs := w.speed_near
  rw [h.index,EndPlace.rate] at hs
  push_cast at hs
  exact hs

theorem rate : AtValue w (u.P+u.x-c Complex.I*c u.n) (EndPlace.rate u (-4/3)) := by
  convert (h.speed.add h.signed).minus (AtValue.fixed w (Complex.I*u.n)) using 1
  · rw [map_mul]
  · rw [speed₀,EndPlace.rate]
    push_cast
    ring

theorem tilt_reg : u.tilt ∈ w.reg := by
  apply w.no_resonance (s := -4/3) (by norm_num) u.tilt_E h.rate
  rw [u.tilt_D,sub_right_comm,add_sub_cancel_left]
  exact w.reg.sub_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) (w.const _)) h.hy.regular)
    (w.reg.mul_mem (w.reg.pow_mem (w.const _) _) (w.reg.pow_mem (w.inv_mem h.hk.le) _))

theorem tilt : AtValue w u.tilt (-Complex.I*t*(3/2)) := by
  obtain ⟨a,ha⟩ := w.residue (u.mem_E.mp u.tilt_E) h.tilt_reg u.nz w.pole.ne
  have hv := ((h.rate.mul ha).add ((AtValue.fixed w (2*u.n)).mul h.hy)).minus
    ((AtValue.fixed w (u.n^2)).mul ((AtValue.zero (w.small_inv h.hk)).pow 3))
  have hd := w.D_small u.tilt_E h.tilt_reg
  unfold AtValue at hv
  rw [map_mul,map_ofNat,map_pow,← u.tilt_D] at hv
  have he := hd.sub (show w.small _ from hv)
  rw [sub_sub_cancel] at he
  have hg := he.const_zero
  rw [EndPlace.rate] at hg
  push_cast at hg
  have ht : a = -Complex.I*t*(3/2) := by
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero u.nn)
    linear_combination -3*hg/4 + (3/2)*u.n*t*Complex.I_sq
  rwa [← ht]

theorem jet_x : Jet w u.x (-Complex.I*u.n) (-Complex.I*t*(3/2)) := by
  rw [Jet,map_mul,map_neg,mul_comm _ u.k,neg_mul (c Complex.I),sub_neg_eq_add]
  exact h.tilt

end Base

end

end QS.ClockCurve.Curve.SpinJet
