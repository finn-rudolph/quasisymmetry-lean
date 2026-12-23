module

public import QS.Lib.ClockCurveExclusionFrameArea
public import QS.Lib.ClockCurveExclusionFrameRows
import QS.Lib.ActiveClockFieldRemoval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Tentative regular shapes, leaving the pure u^m coefficient free.
Before applying the area step we lift the normal choice along the
tilted first axis of the disk. -/

public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock DiskRows FrameArea RankDisk
open scoped ContDiff

variable {u : Curve} {w : EndPlace u} {j : ℂ} {X : Triple} {n m : ℕ}

theorem ambient (u : Curve) : DiskData u.d u.E.toSubalgebra u.s 4 := by
  have nh := u.hr.isOpen.mem_nhds u.hs
  refine ⟨u.E_closed,⟨u.hr.curvature.contDiffAt nh,u.state.1⟩,u.E.inv_mem u.state.1,
    ⟨u.hr.tilt.contDiffAt nh,u.state.2.1⟩,⟨u.hr.torsion.contDiffAt nh,u.state.2.2.1⟩,
    (u.hr.positive _ u.hs).ne',u.hr.transverse,?_⟩
  intro l i _ hl hi
  obtain ⟨ha,hb⟩ := smooth_pair u.hr u.hs hl hi
  exact ⟨⟨ha,(u.modes hl hi).1⟩,⟨hb,(u.modes hl hi).2⟩⟩

theorem Normal.second {f g : ℝ → ℝ} (h : Normal w j f g) : g ∈ germs u.E.toSubalgebra u.s := by
  refine ⟨h.lf, ?_⟩
  change taylorAt g u.s ∈ u.E
  have hn := u.E.div_mem h.U.1 u.state.1
  change _ / u.k ∈ u.E at hn
  rw [mul_div_cancel_left₀ _ u.nk] at hn
  have hl := u.E.mul_mem h.V.1 u.state.1
  change _ * u.k ∈ u.E at hl
  rw [div_mul_cancel₀ _ u.nk] at hl
  simpa only [add_sub_cancel_right] using sub_mem hl (mul_mem (C_mem u.E j) hn)

theorem FrameOver.free_slot {f : ℝ → ℝ} (h : FrameOver w j (trial (pre u.d m) m f))
    (hm : 2 ≤ m) : f ∈ germs u.E.toSubalgebra u.s := by
  have he : coeff (trial (pre u.d m) m f).L m 0 ∈ germs u.E.toSubalgebra u.s :=
    (h.normal _).second
  change coeff ((pre u.d m).L + axial f * Pressure.u^m) m 0 ∈ _ at he
  simpa only [cf_add, cf_free, (pre_bounds u.d hm).2, and_self, ↓reduceIte, zero_add] using he

namespace ZeroFrame

variable (a : ZeroFrame w j)
include a

theorem adjust_mem (h : FrameOver w j X) (m : ℕ) : FrameOver w j (adjust u.d m X) := by
  have hl := a.alongL.mul (disk_integral (disk_part (a.jac_mem h) (m := m-1) le_top))
  rw [mul_zero,mul_comm] at hl
  have hs := h.normal.sub hl
  rw [sub_zero] at hs
  exact ⟨hs,h.tan⟩

theorem trial_exists (b : ThroughModes u.d w.ring u.s n) (hm : 2 ≤ m) (hb : m ≤ n+2)
    (h : FrameOver w j (shape u.d (m-1))) :
    ∃ f : ℝ → ℝ, FrameOver w j (trial (pre u.d m) m f) := by
  let X := shape u.d (m-1)
  let Y := { X with T := X.T - scalar (1/(m:ℝ)) * degreePart (Pressure.euler u.d X) m }
  have hE : Pressure.euler u.d X ∈ disk w.ring u.s ↑(n+2) :=
    add_mem (disk_X_mul (a.pu b h) 0) (disk_X_mul (a.pv b h) 1)
  have hY : FrameOver w j Y :=
    ⟨h.normal, sub_mem h.tan (mul_mem (disk_scalar _)
      (disk_part hE (WithTop.coe_le_coe.mpr hb)))⟩
  let B := longResidual u.d Y
  let Z := { Y with N := Y.N + axial (fun l => 1/(2*u.d.k l)) * degreePart B m }
  let P := axial (fun l => u.d.σ l/2) * B
  let T := { Z with L := Z.L + degreePart (axial u.d.k * P) m }
  have hT : FrameOver w j T := by
    refine ⟨?_,hY.tan⟩
    have hh := (FramePair.axial_pair a.half_tilted).mul (disk_part (a.long_mem hY) (m := m) le_top)
    convert hY.normal.add hh using 1
    · change Y.N + _ = Y.N + _
      rw [mul_comm (degreePart _ m)]
    · change Y.L + degreePart (axial u.d.k * P) m = Y.L + _
      unfold P B
      rw [part_axial_mul,part_axial_mul,mul_comm (degreePart _ m), axial, axial, axial, map_mul,
        mul_assoc]
  have hz : Close 2 (leading u.d) Z := by
    have h₀ := (pre_bounds u.d hm).1
    have h₁ := shape_bounds u.d (m-2)
    rw [show m - 2 + 1 = m - 1 by omega] at h₁
    exact ⟨h₀.N,h₁.1.L,h₀.T⟩
  have hr := a.adjust_mem hT m
  change FrameOver w j (adjust u.d m { Z with L := Z.L + degreePart (axial u.d.k * P) m }) at hr
  rw [FrameArea.shift u.d hm Z hz P] at hr
  exact ⟨_,hr⟩

end ZeroFrame

end QS.ClockCurve.Curve
