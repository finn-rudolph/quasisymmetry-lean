module

public import QS.Lib.ClockEndBalanceCalmSecond
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Differentiate the spin equation once. The second harmonic and
all constant profile terms now disappear modulo 1/K. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Rates MomentField LaurentSeries IntermediateField TaylorField Slice.Lift

noncomputable section

variable {u : Curve} {w : EndPlace u} {t : ℂ}

def shift (w : EndPlace u) := Complex.I*u.n*(2*(w.index u.k:ℂ)-1)
def mass (w : EndPlace u) := u.n^2*(8*(w.index u.k:ℂ)^2-12*w.index u.k+4)

theorem fixed_val : ∃ z : ℂ, fixed.val (X u w) = c z := by
  let r := (w.index u.k:ℂ)
  let p := (u.d.profiles.pp:ℂ)
  let b := (u.d.profiles.b 0 2:ℂ)
  let i := (u.d.profiles.I₂:ℂ)
  refine ⟨u.n*(-60*r-24*b-12*u.n*i*r-12*p+12*u.n*i+18*p*r+24+36*b*r+36*r^2),?_⟩
  have hb : X u w 27 = c b := by rw [raw u w (by decide) rfl]; exact taylor_const _ _
  have hi : X u w 35 = c i := by rw [raw u w (by decide) rfl]; exact taylor_const _ _
  have hp : X u w 37 = c p := by rw [raw u w (by decide) rfl]; exact taylor_const _ _
  have hr : R.val (X u w) = c r := rfl
  have hn : Slice.Lift.n.val (X u w) = c u.n := n_val u w
  simp only [fixed,Form.sum,Form.prod,Form.sq,Form.val,hb,hi,hp,hr,hn,
    Int.cast_ofNat,Int.cast_neg,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]
  ring

theorem spin_val : ∃ z : ℂ, spin.val (X u w) =
    c z + c (12*Complex.I)*X u w 21 - c 6*
      (derivative ℂ (derivative ℂ u.Y)-c (shift w)*derivative ℂ u.Y+c (mass w)*u.Y) := by
  obtain ⟨z,hz⟩ := fixed_val (w := w)
  have hy : X u w 12 = u.Y := by rw [raw u w (by decide) rfl]; rfl
  have hd : X u w 13 = derivative ℂ u.Y := by rw [raw u w (by decide) rfl]; exact taylor_deriv _ _
  have he : X u w 14 = derivative ℂ (derivative ℂ u.Y) := by
    rw [raw u w (by decide) rfl,Y,← taylor_deriv,← taylor_deriv]; rfl
  have hs : speed.val (X u w) = c (Complex.I*u.n) := by
    rw [speed,Form.val,Slice.Lift.J,Slice.Lift.n,Form.val,Form.val,j_val,n_val,map_mul]
  have hn : Slice.Lift.n.val (X u w) = c u.n := n_val u w
  have hj : Slice.Lift.J.val (X u w) = c Complex.I := j_val u w
  have hr : R.val (X u w) = c (w.index u.k:ℂ) := rfl
  refine ⟨z,?_⟩
  simp only [spin,Form.sum,Form.prod,Form.sq,Form.val,hz,hy,hd,he,hs,hn,hj,hr,
    Int.cast_ofNat,Int.cast_neg,Int.cast_one,shift,mass,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat]
  ring

namespace Data

variable (h : Data w t)
include h

theorem spin_equation (ha : ¬u.present 1 1) :
    OrdGe w.o (derivative ℂ (derivative ℂ (derivative ℂ u.Y)) -
      c (shift w)*derivative ℂ (derivative ℂ u.Y) + c (mass w)*derivative ℂ u.Y)
      (-2*w.o u.k) := by
  have he := h.c_bound ha
  obtain ⟨z,hz⟩ := spin_val (w := w)
  rw [hz] at he
  have hy := u.state.2.2.2.2.2
  have hd := u.E_closed _ hy
  have hf := w.D_ge (sub_mem (add_mem (C_mem _ _) (mul_mem (C_mem _ _) second_mem))
    (mul_mem (C_mem _ _) (add_mem (sub_mem (u.E_closed _ hd) (mul_mem (C_mem _ _) hd))
      (mul_mem (C_mem _ _) hy)))) he
  simp only [map_sub,map_add,derivative_mul,derivative_C,zero_mul,zero_add] at hf
  have ht := w.law.ge_mul (w.mem.mp (w.const (12*Complex.I))) (h.second_bound ha)
  rw [zero_add] at ht
  have hh := w.law.ge_sub ht hf
  rw [sub_sub_cancel] at hh
  have hn : c 6 ≠ 0 := (map_ne_zero c).mpr (by norm_num)
  exact w.cancel hn (w.ord_c hn) hh

end Data

end

end QS.ClockCurve.Curve.Calm
