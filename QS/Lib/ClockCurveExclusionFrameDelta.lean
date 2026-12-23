module

public import QS.Lib.ClockCurveExclusionFrameStep
public import QS.Lib.ActiveClockFieldTerminal

/-! Recover the newest C increments before the free solve. Earlier
shapes are regular by the zero-column argument. -/

public section

namespace QS.ClockCurve.Curve.ZeroFrame

open Pressure ActiveClock DiskRows

variable {u : Curve} {w : EndPlace u} {j : ℂ} {n : ℕ}

theorem without (b : ThroughModes u.d w.ring u.s n) :
    ThroughModes (u.d.without (n+1)) w.ring u.s (n+1) := by
  intro l i hl h4 hi
  by_cases he : l = n+1
  · simp [PressureData.without, TransportPairs.without, he]
  · simpa only [PressureData.without, TransportPairs.without, ite_eq_right he] using
      b _ _ (by omega) h4 hi

variable (a : ZeroFrame w j)
include a

theorem previous (b : ThroughModes u.d w.ring u.s n) {X : Triple}
    (h : FrameOver w j X) (i : ℕ) :
    column (u.d.without (n+1)) X (n+2) i ∈ germs w.ring u.s := by
  let d := u.d.without (n+1)
  have hu : Pu d X ∈ disk w.ring u.s ↑(n+2) :=
    sub_mem (disk_all ((a.move h).dot_mem a h.xu))
      (mul_mem (disk_all (disk_density _))
        (sub_mem (disk_X_mul (disk_radial (without b)) 0) (mul_mem disk_v (disk_all (disk_angular _)))))
  have hv : Pv d X ∈ disk w.ring u.s ↑(n+2) :=
    sub_mem (disk_all ((a.move h).dot_mem a h.xv))
      (mul_mem (disk_all (disk_density _))
        (add_mem (disk_X_mul (disk_radial (without b)) 1) (mul_mem disk_u (disk_all (disk_angular _)))))
  have ht : terminal d X (n+2) ∈ disk w.ring u.s ⊤ :=
    mul_mem (disk_scalar _) (disk_part
      (sub_mem (disk_pderiv_low hv 0) (disk_pderiv_low hu 1)) le_rfl)
  exact disk_coeff ht _ _

theorem delta_mem (b : ThroughModes u.d w.ring u.s n) (hn : n+1 ≤ u.lvl)
    (i : ℕ) (hi : 2 ≤ i) (hi' : i < n+2) : deltaC u.d (n+2) i ∈ germs w.ring u.s := by
  have hm : 2 ≤ n+2 := by omega
  have h5 : n+2 ≤ 5 := Nat.succ_le_succ (hn.trans u.le_four)
  obtain ⟨g,hg⟩ := a.trial_exists b hm le_rfl (a.shape_mem b (by omega) (by omega))
  have h0 := (u.rows.2 (n+2) hm (by omega)).2 i hi hi'
  have hc : Pressure.C u.d (n+2) i ∈ germs w.ring u.s :=
    ⟨(u.ambient.C_mem h5 i).1, by rw [h0]; exact zero_mem _⟩
  have he : Pressure.C (u.d.without (n+1)) (n+2) i =
      column (u.d.without (n+1)) (trial (pre u.d (n+2)) (n+2) g) (n+2) i := by
    ext l
    rw [Pressure.C,shape_eq _ hm,pre_same u.d hm h5]
    change column _ (trial _ _ _) _ _ _ = column _ (trial (pre (u.d.without (n+1)) (n+2)) (n+2) g) _ _ _
    rw [column_trial _ hm _ hi',column_trial _ hm _ hi']
    simp only [ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i ≠ 1 by omega)]
  have ho : Pressure.C (u.d.without (n+1)) (n+2) i ∈ germs w.ring u.s := by
    rw [he]
    exact a.previous b hg i
  exact sub_mem hc ho

end QS.ClockCurve.Curve.ZeroFrame
