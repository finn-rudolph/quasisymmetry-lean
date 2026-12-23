module

public import QS.Lib.ClockCurveExclusionFrameTrial
public import QS.Proofs.DiskRowsPivot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A free coefficient is controlled by the column of index zero
at a longitudinal zero of k. This uses a unit after shifting the tilt. -/

public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock DiskRows TaylorField LaurentSeries MomentField
open scoped ContDiff

variable {u : Curve} {w : EndPlace u} {j : ℂ} {m : ℕ}

theorem raw_free (u : Curve) (hm : 2 ≤ m) (h5 : m ≤ 5) :
    free u.d m (pre u.d m) ∈ germs u.E.toSubalgebra u.s :=
  u.ambient.free_mem (u.ambient.before_mem (u.ambient.shape_mem (by omega)) h5) h5 hm

theorem var_eq (u : Curve) {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f u.s) :
    taylorAt (var0 u.d m f) u.s = c m * (u.k * derivative ℂ (taylorAt f u.s) -
      (2*u.k*u.x + derivative ℂ u.k) * taylorAt f u.s) := by
  have hk := u.ambient.k.1
  have hs := u.ambient.σ.1
  have h₁ := hk.mul (contDiffAt_deriv hf)
  have h₂ := (((contDiffAt_const (c := 2*u.d.profiles.n)).mul hk).mul hs).sub (contDiffAt_deriv hk)
  unfold var0
  rw [taylor_const_mul, taylor_add h₁ (h₂.mul hf), taylor_mul hk (contDiffAt_deriv hf),
    taylor_mul h₂ hf, taylor_sub ((contDiffAt_const.mul hk).mul hs) (contDiffAt_deriv hk),
    taylor_mul (contDiffAt_const.mul hk) hs, taylor_const_mul, taylor_deriv, taylor_deriv,
    x, x_eq, k, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat,
    map_mul, map_ofNat]
  ring

namespace ZeroFrame

variable (a : ZeroFrame w j)
include a

theorem solve {b : Ser} (hb : b ∈ u.E)
    (he : u.k*derivative ℂ b - (2*u.k*u.x+derivative ℂ u.k)*b ∈ w.reg) :
    b/u.k ∈ w.ring := by
  let f := b/u.k
  have hf : f ∈ u.E := u.E.div_mem hb u.state.1
  refine ⟨hf,?_⟩
  change f ∈ w.reg
  by_cases h0 : f = 0
  · exact Or.inl h0
  have hd : derivative ℂ f / f ∈ w.reg := by
    simpa only [sub_self] using! w.law.ge_div (w.D_ge hf (OrdGe.of_eq rfl)) h0
  let B := u.K * (derivative ℂ f / f - 2*u.shift j) + c (-2*j*u.n)
  have hK : w.small u.K := Or.inr (by rw [K,w.law.pow u.nk]; exact mul_pos (by norm_num) a.hk)
  have ht : w.small (B - c (-2*j*u.n)) := by
    unfold B
    rw [add_sub_cancel_right]
    exact hK.mul (w.reg.sub_mem hd (w.reg.mul_mem (ofNat_mem _ _) a.hx))
  have hj : j ≠ 0 := by
    intro hz
    have h := a.hj
    rw [hz, zero_pow (by decide)] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  obtain ⟨hn,ho⟩ := ht.unit (mul_ne_zero (mul_ne_zero (by norm_num) hj) u.nn)
  have hm : u.k * f = b := mul_div_cancel₀ _ u.nk
  have hv : B * f ∈ w.reg := by
    convert he using 1
    rw [← hm, derivative_mul]
    unfold B shift K
    simp only [map_mul, map_neg, map_ofNat]
    have hk := u.nk
    field_simp
    ring
  simpa only [mul_div_cancel_left₀ _ hn] using w.div_mem hv ho.le

theorem var_control {f g : ℝ → ℝ} (hm : 2 ≤ m)
    (hf : f ∈ germs u.E.toSubalgebra u.s) (hg : g ∈ germs u.E.toSubalgebra u.s)
    (he : taylorAt (var0 u.d m f) u.s - taylorAt (var0 u.d m g) u.s ∈ w.reg) :
    taylorAt (f-g) u.s/u.k ∈ w.ring := by
  apply a.solve (sub_mem hf hg).2
  rw [u.var_eq hf.1, u.var_eq hg.1, ← mul_sub] at he
  have hn := (map_ne_zero c).mpr (Nat.cast_ne_zero.mpr (show m ≠ 0 by omega))
  have h := w.div_const he m
  rw [mul_div_cancel_left₀ _ hn] at h
  rw [Pi.sub_def, taylor_sub hf.1 hg.1, map_sub]
  convert h using 1
  ring

end ZeroFrame

end QS.ClockCurve.Curve
