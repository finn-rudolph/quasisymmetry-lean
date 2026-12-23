module

public import QS.Lib.ClockCurveExclusionFrameFree
public import QS.Proofs.DiskRowsDirect
import QS.Lib.ActiveClockFieldRemoval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The column of index zero completes a regular trial shape. Only
the previous oscillator inputs are needed to construct a trial. -/

public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock DiskRows TaylorField LaurentSeries
open scoped ContDiff

variable {u : Curve} {w : EndPlace u} {j : ℂ} {m n : ℕ}

theorem var_smooth (u : Curve) (m : ℕ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f u.s) :
    ContDiffAt ℝ ∞ (var0 u.d m f) u.s := by
  have hk := u.ambient.k.1
  exact contDiffAt_const.mul ((hk.mul (contDiffAt_deriv hf)).add
    ((((contDiffAt_const.mul hk).mul u.ambient.σ.1).sub (contDiffAt_deriv hk)).mul hf))

theorem zero_column (u : Curve) (hm : 2 ≤ m) (h5 : m ≤ u.lvl + 1) :
    taylorAt (Pressure.C u.d m 0) u.s = 0 := by
  have h := (u.rows.2 m hm h5).1
  unfold Pressure.Q at h
  rw [taylor_const_mul] at h
  have ht : 1 < (m:ℝ) := by exact_mod_cast hm
  exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero c).mpr
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr ht.ne') u.hr.transverse)))

namespace ZeroFrame

variable (a : ZeroFrame w j)
include a

theorem regular_slot (hm : 2 ≤ m) (h5 : m ≤ u.lvl + 1) (b : ThroughModes u.d w.ring u.s n)
    (hb : m ≤ n+1) {g : ℝ → ℝ} (hg : FrameOver w j (trial (pre u.d m) m g)) :
    taylorAt (free u.d m (pre u.d m)-g) u.s / u.k ∈ w.ring := by
  let f := free u.d m (pre u.d m)
  have hf := u.raw_free hm (h5.trans (Nat.succ_le_succ u.le_four))
  have hs := hg.free_slot hm
  apply a.var_control hm hf hs
  have h₀ : Pressure.C u.d m 0 ∈ germs w.ring u.s :=
    ⟨(u.ambient.C_mem (h5.trans (Nat.succ_le_succ u.le_four)) _).1, by rw [u.zero_column hm h5]; exact zero_mem _⟩
  have h₁ := a.column_mem b hg hb 0
  have he : var0 u.d m f - var0 u.d m g ∈ germs w.ring u.s := by
    convert mul_mem (constant_mem ((m:ℝ)+1)) (sub_mem h₀ h₁) using 1
    ext l
    rw [Pi.sub_apply,Pi.mul_apply,Pi.sub_apply,Pressure.C,shape_eq u.d hm,
      column_trial u.d hm _ (by omega), column_trial u.d hm _ (by omega)]
    simp only [↓reduceIte, f]
    have hn : (m:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  have ht := he.2.2
  rw [Pi.sub_def, taylor_sub (u.var_smooth m hf.1) (u.var_smooth m hs.1)] at ht
  exact ht

theorem advance (hm : 2 ≤ m) (h5 : m ≤ u.lvl + 1) (b : ThroughModes u.d w.ring u.s n)
    (hb : m ≤ n+1) (h : FrameOver w j (shape u.d (m-1))) :
    FrameOver w j (shape u.d m) := by
  obtain ⟨g,hg⟩ := a.trial_exists b hm (by omega) h
  have hr := a.regular_slot hm h5 b hb hg
  let f := free u.d m (pre u.d m)
  have he : Normal w j 0 (f-g) := by
    refine ⟨contDiffAt_const,(u.raw_free hm (h5.trans (Nat.succ_le_succ u.le_four))).1.sub (hg.free_slot hm).1,?_,?_⟩ <;>
      simp only [Pi.zero_def,taylor_const,Complex.ofReal_zero,map_zero,mul_zero,zero_mem,add_zero]
    exact hr
  rw [shape_eq u.d hm]
  refine ⟨?_,hg.tan⟩
  have hn := hg.normal.add ((FramePair.axial_pair he).mul (pow_mem disk_u m))
  convert hn using 1 <;> simp only [trial, axial, map_zero, mul_zero, add_zero, map_sub, f]; ring

theorem shape_mem (b : ThroughModes u.d w.ring u.s n) (hb : m ≤ n+1) (h5 : m ≤ u.lvl + 1) :
    FrameOver w j (shape u.d m) := by
  induction m with
  | zero => exact ⟨FramePair.zero, zero_mem _⟩
  | succ m ih =>
    cases m with
    | zero => exact a.leading_mem
    | succ m => exact a.advance (by omega) h5 b hb (ih (by omega) (by omega))

end ZeroFrame

end QS.ClockCurve.Curve
