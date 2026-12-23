module

public import QS.Proofs.AlgFastRowsChecks
import Mathlib.Tactic.Ring

/-! Reading the simple indicial factors and cancelling them on
locally nilpotent elements. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F} {y : ℕ → F} {q r : Packed} {a : F} {zs : List ℕ}
  {L : Derivation ℂ F F} {j i : ℕ} {m n k : ℤ}

theorem end_diff (h : Ends L a) : Ends L (L a) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',hd,map_zero]⟩

theorem cancel_shift (h : Ends L a) (hn : n ≠ 0) (he : shift L n a = 0) : a = 0 := by
  obtain ⟨d,hd⟩ := h
  exact nil_cancel L hn he hd

theorem cancel_two (h : Ends L a) (hm : m ≠ 0) (hn : n ≠ 0)
    (he : shift L m (shift L n a) = 0) : a = 0 :=
  cancel_shift h hn (cancel_shift (h.shifted _) hm he)

theorem lin_val (w : Frame p s F) (hj : 39 ≤ j) (m : ℤ) :
    Gives (point w) (lin j m) (shift w.L m (point w j)) := by
  rw [shift,next w hj]
  exact (scaled_val _ (var _ _)).add (var _ _)

theorem quad_val (w : Frame p s F) (hj : 39 ≤ j) (m n : ℤ) :
    Gives (point w) (quad j m n) (shift w.L m (shift w.L n (point w j))) := by
  rw [shift,shift_diff,next w hj]
  exact (scaled_val _ (lin_val w hj n)).add (lin_val w (j := j+9) (by omega) n)

theorem cubic_val (w : Frame p s F) (hj : 39 ≤ j) (m n k : ℤ) :
    Gives (point w) (cubic j m n k) (shift w.L m (shift w.L n (shift w.L k (point w j)))) := by
  rw [shift,shift_diff,shift_diff,next w hj]
  exact (scaled_val _ (quad_val w hj n k)).add (quad_val w (j := j+9) (by omega) n k)

theorem read_zero (h : Gives y q 0) (hr : Gives y r a)
    (hc : check q (scale k r) = true) (hk : k ≠ 0) : a = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  exact (mul_eq_zero.mp (same h (scaled_val k hr) hc).symm).resolve_left (Int.cast_ne_zero.mpr hk)

theorem d1 (hz : Vanish w zs) (h : Gives (point w) (pick i q) 0) :
    Gives (point w) (deriv1 zs i q) 0 := killed hz (dot_zero (killed hz (at_row h)))

theorem d2 (hz : Vanish w zs) (h : Gives (point w) (pick i q) 0) :
    Gives (point w) (deriv2 zs i q) 0 := killed hz (dot_zero (d1 hz h))

def en (w : Frame p s F) := (w.X.coeff 1)^2 + point w 6 ^ 2

theorem energy_val (w : Frame p s F) : Gives (point w) energy (en w) :=
  (var _ 1).square.add (var _ 6).square

theorem en_fixed (w : Frame p s F) : w.L (en w) = 0 := by
  simp only [en,pow_two,map_add,w.L.leibniz,w.first.1,profile_fixed w (by decide : 6 < 39),
    smul_zero,add_zero]

theorem subst_energy (he : w.X.coeff 2 = -en w) (h : Gives (point w) q a) :
    Gives (point w) (q.subst 39 (Packed.neg energy)) a := by
  have hg : Gives (point w) (Packed.neg energy) (point w 39) := by
    change Gives _ _ (w.X.coeff 2)
    rw [he]
    exact (energy_val w).neg
  intro ho
  exact (subst_val q hg ho).trans (h (substs_ok (cs := [(39,Packed.neg energy)]) ho))

end

end QS.ParticularAlg.Fast.Rows.Code.Low
