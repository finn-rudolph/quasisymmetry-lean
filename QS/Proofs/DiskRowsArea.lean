module

public import QS.Proofs.DiskRowsStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Area change after the tangent and normal have been fixed. Only the binormal
component can still vary at the tested degree. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {m : ℕ} {P P' Q Q' A : Poly}

theorem mul_close (hp : HighOrder m (P'-P)) (hq : HighOrder m (Q'-Q)) :
    HighOrder m (P'*Q'-P*Q) := by
  convert (hp.mul_right Q').add (hq.mul_left P) using 1; ring

theorem sub_close (hp : HighOrder m (P'-P)) (hq : HighOrder m (Q'-Q)) :
    HighOrder m ((P'-Q')-(P-Q)) := by rw [sub_sub_sub_comm]; exact hp.sub hq

theorem same (m : ℕ) (P : Poly) : HighOrder m (P-P) := by rw [sub_self]; exact HighOrder.zero _

theorem link {T : Poly} (h₁ : HighOrder m (P-Q)) (h₂ : HighOrder m (Q-T)) :
    HighOrder m (P-T) := by simpa using h₁.add h₂

theorem swap (h : HighOrder m (P-Q)) : HighOrder m (Q-P) := by simpa using h.neg

theorem mul_shift (hm : 1 ≤ m) (hp : HighOrder (m-1) (P'-P)) (hq : HighOrder m (Q'-Q))
    (ha : HighOrder 1 (Q-A)) : HighOrder m (P'*Q'-P*Q - A*(P'-P)) := by
  convert (hq.mul_left P').add (hp.mul_of_le ha (by omega)) using 1; ring

theorem det_shift (hm : 1 ≤ m) {a b c a' b' c' : Triple}
    (haN : HighOrder m (a'.N-a.N)) (haL : HighOrder (m-1) (a'.L-a.L))
    (haT : HighOrder m (a'.T-a.T)) (hbN : HighOrder m (b'.N-b.N))
    (hbL : HighOrder (m-1) (b'.L-b.L)) (hbT : HighOrder m (b'.T-b.T))
    (hc : Close m c c') (ha : HighOrder 1 (a.N-A)) (hb : HighOrder 1 (b.N-0))
    (hc0 : Close 1 unitT c) : HighOrder m (det a' b' c' - det a b c - A*(b'.L-b.L)) := by
  have cn : HighOrder 1 (c.N-0) := hc0.N
  have ct : HighOrder 1 (c.T-1) := hc0.T
  have h1 := sub_close (mul_close hbT hc.N) (mul_close hbN hc.T)
  have h2 := sub_close (mul_close haN hc.T) (mul_close haT hc.N)
  have h3 := mul_close (sub_close (mul_close haT hbN) (mul_close haN hbT)) hc.L
  have h4 : HighOrder 1 (b.T*c.N - b.N*c.T - 0) := by
    simpa using sub_close (mul_close (same 1 b.T) cn) (mul_close hb ct)
  have h5 : HighOrder 1 (a.N*c.T - a.T*c.N - A) := by
    simpa using sub_close (mul_close ha ct) (mul_close (same 1 a.T) cn)
  convert ((mul_shift hm haL h1 h4).add (mul_shift hm hbL h2 h5)).add h3 using 1
  simp only [det]; ring

variable {d : PressureData} {X Y : Triple}

theorem area_step (hm : 2 ≤ m) (hx : Close 2 (leading d) X) (h : Close m X Y)
    (hn : HighOrder (m+1) (Y.N-X.N)) (ht : HighOrder (m+1) (Y.T-X.T)) :
    HighOrder m (jacResidual d Y - jacResidual d X -
      axial (fun l => (d.k l)⁻¹) * dv (Y.L-X.L)) := by
  have hL : HighOrder (m-1+1) (Y.L-X.L) := by rw [Nat.sub_add_cancel (by omega)]; exact h.L
  have h0 := (centered d ((leading_center d).trans (hx.of_le (by decide)))).1
  rw [jacResidual,jacResidual,sub_sub_sub_cancel_right,dv_sub]
  refine det_shift (by omega) ?_ ?_ ?_ ?_ ?_ ?_ (frame_close d h) ?_ ?_ h0
  · rw [Xu_N,Xu_N,← du_sub]; exact highOrder_du hn
  · rw [Xu_L,Xu_L,← du_sub]; exact highOrder_du hL
  · rw [Xu_T,Xu_T,← du_sub]; exact highOrder_du ht
  · rw [Xv_N,Xv_N,← dv_sub]; exact highOrder_dv hn
  · rw [Xv_L,Xv_L,← dv_sub]; exact highOrder_dv hL
  · rw [Xv_T,Xv_T,← dv_sub]; exact highOrder_dv ht
  · simpa only [Xu,leading,du_mul,du_axial,zero_mul,zero_add,du_u,mul_one] using
      (du_close hx).N
  · simpa only [Xv,leading,dv_mul,dv_axial,zero_mul,zero_add,dv_u,mul_zero] using
      (dv_close hx).N

end

end QS.DiskRows
