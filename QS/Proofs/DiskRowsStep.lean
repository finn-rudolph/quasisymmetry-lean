module

public import QS.Proofs.DiskRowsPivot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Comparison estimates for two Frenet displacements. The argument parallels the
rank-one comparison in RankDiskReconstructStep, with the orthonormal pressure frame. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

def origin : Triple := ⟨0,0,0⟩
def unitT : Triple := ⟨0,0,1⟩

variable {X Y : Triple} {m : ℕ} {d : PressureData}

theorem leading_center (d : PressureData) : Close 1 origin (leading d) := by
  unfold leading origin
  refine ⟨?_,?_,?_⟩ <;> simp only [sub_zero]
  · exact highOrder_u.mul_left _
  · exact ((highOrder_u.mul_left _).add highOrder_v).mul_left _
  · exact HighOrder.zero _

theorem frame_close (d : PressureData) (h : Close m X Y) : Close m (Xl d X) (Xl d Y) := by
  constructor <;> simp only [Xl]
  · rw [sub_sub_sub_comm, add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact ((highOrder_D_sub h.N).add (h.T.mul_left _)).sub (h.L.mul_left _)
  · rw [add_sub_add_comm, ← mul_sub]
    exact (highOrder_D_sub h.L).add (h.N.mul_left _)
  · rw [sub_sub_sub_comm, add_sub_add_left_eq_sub, ← mul_sub]
    exact (highOrder_D_sub h.T).sub (h.N.mul_left _)

theorem vel_close (d : PressureData) (h : Close m X Y) : Close m (W d X) (W d Y) := by
  have hf := frame_close d h
  constructor <;> simp only [W, add_sub_add_comm, ← mul_sub, ← rot_sub]
  · exact hf.N.add ((rot_order h.N).mul_left _)
  · exact hf.L.add ((rot_order h.L).mul_left _)
  · exact hf.T.add ((rot_order h.T).mul_left _)

theorem centered (d : PressureData) (h : Close 1 origin X) :
    Close 1 unitT (Xl d X) ∧ Close 1 unitT (W d X) := by
  have hd : D 0 = 0 := poly_ext fun i j => by rw [cf_D, cf_zero, deriv_zero_fun]
  have hf : Xl d origin = unitT := by simp [Xl, origin, unitT, hd]
  have hw : W d origin = unitT := by
    simp [W, Xl, origin, unitT, R, du_zero, dv_zero, hd]
  exact ⟨hf ▸ frame_close d h, hw ▸ vel_close d h⟩

/-- In the disk pairing only the exact differential of the tangent difference survives. -/
theorem dot_step {A A' B B' : Triple} (ha : Close 1 unitT A)
    (hA : Close (m+1) A A') (hB : Close m B B') :
    HighOrder (m+1) (dot A' B' - dot A B - (B'.T - B.T)) := by
  have hn : HighOrder 1 A.N := by simpa [unitT] using ha.N
  have hl : HighOrder 1 A.L := by simpa [unitT] using ha.L
  have ht : HighOrder 1 (A.T - 1) := ha.T
  have e : dot A' B' - dot A B - (B'.T - B.T) =
      ((A'.N - A.N) * B'.N + A.N * (B'.N - B.N)) +
      ((A'.L - A.L) * B'.L + A.L * (B'.L - B.L)) +
      ((A'.T - A.T) * B'.T + (A.T - 1) * (B'.T - B.T)) := by
    rw [dot, dot]; ring
  rw [e]
  exact (((hA.N.mul_right _).add (hn.mul_of_le hB.N (by omega))).add
    ((hA.L.mul_right _).add (hl.mul_of_le hB.L (by omega)))).add
    ((hA.T.mul_right _).add (ht.mul_of_le hB.T (by omega)))

theorem du_close (h : Close (m+1) X Y) : Close m (Xu X) (Xu Y) := by
  constructor <;> simp only [Xu, ← du_sub]
  · exact highOrder_du h.N
  · exact highOrder_du h.L
  · exact highOrder_du h.T

theorem dv_close (h : Close (m+1) X Y) : Close m (Xv X) (Xv Y) := by
  constructor <;> simp only [Xv, ← dv_sub]
  · exact highOrder_dv h.N
  · exact highOrder_dv h.L
  · exact highOrder_dv h.T

theorem pairing_step (d : PressureData) (h0 : Close 1 origin X) (h : Close (m+1) X Y) :
    HighOrder (m+1) (Pu d Y - Pu d X - du (Y.T-X.T)) ∧
    HighOrder (m+1) (Pv d Y - Pv d X - dv (Y.T-X.T)) := by
  have hv := (centered d h0).2
  rw [Pu,Pu,Pv,Pv,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,du_sub,dv_sub]
  exact ⟨dot_step hv (vel_close d h) (du_close h),dot_step hv (vel_close d h) (dv_close h)⟩

theorem euler_step (d : PressureData) (hm : 1 ≤ m) (h0 : Close 1 origin X) (h : Close m X Y) :
    HighOrder (m+1) (Pressure.euler d Y - Pressure.euler d X - RankDisk.euler (Y.T-X.T)) := by
  obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  have hp := pairing_step d h0 h
  rw [Pressure.euler,Pressure.euler,RankDisk.euler,add_sub_add_comm,add_sub_add_comm,
    ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub]
  exact (highOrder_u.mul_of_le hp.1 (by omega)).add (highOrder_v.mul_of_le hp.2 (by omega))

theorem col_stable (d : PressureData) (h0 : Close 1 origin X) (h : Close (m+1) X Y)
    {i : ℕ} (hi : i < m) : column d Y m i = column d X m i := by
  obtain ⟨hu,hv⟩ := pairing_step d h0 h
  have hc : HighOrder m ((du (Pv d Y) - dv (Pu d Y)) - (du (Pv d X) - dv (Pu d X))) := by
    convert (highOrder_du hv).sub (highOrder_dv hu) using 1
    simp only [du_sub,dv_sub,du_dv_comm]
    ring
  rw [cf_column d _ hi,cf_column d _ hi, cf_eq_of_highOrder hc (by omega)]

theorem dot_long {A A' B B' : Triple} (ha : Close 1 unitT A) (hb : Close 1 unitT B')
    (hA : Close m A A') (hB : Close m B B') :
    HighOrder (m+1) (dot A' B' - dot A B - ((A'.T - A.T) + (B'.T - B.T))) := by
  have hn : HighOrder 1 A.N := by simpa [unitT] using ha.N
  have hl : HighOrder 1 A.L := by simpa [unitT] using ha.L
  have hn' : HighOrder 1 B'.N := by simpa [unitT] using hb.N
  have hl' : HighOrder 1 B'.L := by simpa [unitT] using hb.L
  have ht : HighOrder 1 (A.T - 1) := ha.T
  have ht' : HighOrder 1 (B'.T - 1) := hb.T
  convert (((hA.N.mul hn').add (hn.mul_of_le hB.N (by omega))).add
    ((hA.L.mul hl').add (hl.mul_of_le hB.L (by omega)))).add
    ((hA.T.mul ht').add (ht.mul_of_le hB.T (by omega))) using 1
  rw [dot, dot]; ring

theorem long_step (d : PressureData) (hm : 1 ≤ m) (h0 : Close 1 origin X) (h : Close m X Y)
    (ht : HighOrder (m+1) (Y.T - X.T)) :
    HighOrder (m+1) (longResidual d Y - longResidual d X +
      2 * axial d.k * (Y.N - X.N)) := by
  have he := dot_long (centered d h0).2 (centered d (h0.trans (h.of_le hm))).1
    (vel_close d h) (frame_close d h)
  have hF : HighOrder (m+1) ((Xl d Y).T - (Xl d X).T + axial d.k * (Y.N-X.N)) := by
    convert highOrder_D_sub ht using 1
    simp only [Xl]; ring
  have hV : HighOrder (m+1) ((W d Y).T - (W d X).T + axial d.k * (Y.N-X.N)) := by
    convert hF.add ((rot_order ht).mul_left (speed d.profiles)) using 1
    simp only [W,rot_sub]; ring
  convert (he.add hV).add hF using 1
  rw [longResidual,longResidual]; ring

end

end QS.DiskRows
