module

public import QS.Lib.ClockEndBalanceValues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Control the small tiltCorrection to the growing tilt at the scale
of any prescribed upper bound for the spin. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock LaurentSeries IntermediateField TaylorField

noncomputable section

variable {u : Curve} {w : EndPlace u} {x y : Ser} {a : ℂ}

theorem AtValue.ratio_D (h : AtValue w (x/y) a) (he : x ∈ u.E)
    (hf : y ∈ u.E) (hy : y ≠ 0) :
    AtValue w (derivative ℂ x/y) (EndPlace.rate u (w.index y)*a) := by
  have hp : AtValue w (derivative ℂ y/y) (EndPlace.rate u (w.index y)) := w.log_near hf hy
  convert (h.D (div_mem he hf)).add (hp.mul h) using 1
  · rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv hy]
    field_simp
    ring
  · rw [zero_add]

theorem AtValue.ratio_iter (h : AtValue w (x/y) a) (he : x ∈ u.E)
    (hf : y ∈ u.E) (hy : y ≠ 0) (j : ℕ) :
    AtValue w ((derivative ℂ)^[j] x/y) (EndPlace.rate u (w.index y)^j*a) := by
  induction j with
  | zero => rwa [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.ratio_D (Expansion.mem_iter he _) hf hy

def tiltCorrection (u : Curve) (y : Ser) := (u.x+c (Complex.I*u.n))*u.K/y
def drift (u : Curve) (y : Ser) := 2*u.P-derivative ℂ y/y+u.x-c (Complex.I*u.n)

theorem correction_D (u : Curve) (hy : y ≠ 0) :
    derivative ℂ (u.tiltCorrection y) - u.drift y*u.tiltCorrection y =
      2*c u.n*(u.Y/y)-c u.n^2*(u.K⁻¹*y⁻¹) := by
  have hd : derivative ℂ u.x = (u.x-c (Complex.I*u.n))*(u.x+c (Complex.I*u.n)) +
      2*c u.n*u.Y/u.K - c u.n^2*u.K⁻¹^2 := by
    rw [u.Dx,map_mul]
    linear_combination c u.n^2*ci_sq
  unfold tiltCorrection drift
  rw [div_eq_mul_inv,derivative_mul,derivative_mul,map_add,derivative_C,
    derivative_inv hy,u.DK,hd]
  have hn := u.nK
  field_simp
  ring

namespace EndPlace

variable (v : EndPlace u)

theorem drift_val (hx : AtValue v u.x (-Complex.I*u.n)) (hy : y ≠ 0) (he : y ∈ u.E) :
    AtValue v (u.drift y) (rate u (2*v.index u.k-v.index y-2)) := by
  have hp : AtValue v u.P (rate u (v.index u.k)) := v.speed_near
  have ht : AtValue v (derivative ℂ y/y) (rate u (v.index y)) := v.log_near he hy
  have hh := ((((AtValue.fixed v 2).mul hp).sub ht).add hx).sub (AtValue.fixed v (Complex.I*u.n))
  rw [map_ofNat] at hh
  unfold drift
  convert hh using 1
  simp only [rate,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  ring

theorem correction_mem (he : y ∈ u.E) : u.tiltCorrection y ∈ u.E :=
  div_mem (mul_mem (add_mem u.state.2.2.2.1 (C_mem _ _)) (pow_mem u.state.1 2)) he

theorem correction_bound (hk : v.o u.k < 0) (hx : AtValue v u.x (-Complex.I*u.n))
    (hy : y ≠ 0) (he : y ∈ u.E) (ho : v.o y ≤ 0) (hs : u.Y/y ∈ v.reg)
    (hr : 2*v.index u.k-v.index y-2 ≤ 0) : u.tiltCorrection y ∈ v.reg := by
  apply v.no_resonance hr (correction_mem he) (v.drift_val hx hy he)
  rw [correction_D u hy]
  exact v.reg.sub_mem (v.reg.mul_mem (v.reg.mul_mem (ofNat_mem _ 2) (v.const _)) hs)
    (v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (v.reg.mul_mem (v.inv_K hk).regular (v.inv_mem ho)))

end EndPlace

end

end QS.ClockCurve.Curve
