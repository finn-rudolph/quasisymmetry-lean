module

public import QS.Proofs.AlgFastRowsPivot
public import QS.Proofs.AlgFastRowsResidualChecks
import Mathlib.Tactic.Ring

/-! Recover the necessary log degree bounds before imposing N₂ and N₄. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F}


theorem ric_parts : ((r2Test = true ∧ r3Test = true) ∧ r4Test = true) ∧ r4Once = true := by
  simpa only [Bool.and_eq_true] using ricChecks

theorem q_parts : ((q2Test = true ∧ q3Test = true) ∧ q4Test = true) ∧ q3Once = true := by
  simpa only [Bool.and_eq_true] using qChecks

theorem c_parts : c2Test = true ∧ c3Test = true := by
  simpa only [Bool.and_eq_true] using cChecks

theorem r2 (h : Tests w) (hz : Vanish w s0) :
    w.L (w.X.coeff 2) = 0 ∧ w.X.coeff 2 = -en w := by
  have he := read_zero (killed hz (at_row (h.ric 2 (by decide))))
    ((energy_val w).add (lin_val w (j := 39) (by decide) 1)) ric_parts.1.1.1 (by decide)
  change en w + shift w.L 1 (w.X.coeff 2) = 0 at he
  have hd := congrArg w.L he
  rw [map_add,en_fixed,shift_diff,map_zero,zero_add] at hd
  have hx := cancel_shift (end_diff (w.nil 2).1) (by decide : (1:ℤ) ≠ 0) hd
  rw [shift,Int.cast_one,one_mul,hx,add_zero] at he
  exact ⟨hx,eq_neg_of_add_eq_zero_right he⟩

theorem u2 (h : Tests w) (hz : Vanish w s0) : w.U.coeff 2 = 0 := by
  have he := read_zero (killed hz (at_row (h.spin 2 (by decide))))
    (cubic_val w (j := 41) (by decide) 1 (-1) (-2)) c_parts.1 (by decide)
  have hu := (w.nil 2).2.2
  exact cancel_shift hu (by decide : (-2:ℤ) ≠ 0)
    (cancel_two (hu.shifted _) (by decide : (1:ℤ) ≠ 0) (by decide : (-1:ℤ) ≠ 0) he)

theorem vanish1 (h : Tests w) (hz : Vanish w s0) : Vanish w s1 :=
  (hz.append (follows (j := 48) (by decide) (r2 h hz).1)).append
    (follows (j := 41) (by decide) (u2 h hz))

theorem vanish2 (h : Tests w) (hz : Vanish w s1) : Vanish w s2 := by
  have he := read_zero (d1 hz (h.radial 2 (by decide)))
    (lin_val w (j := 58) (by decide) 1) q_parts.1.1.1 (by decide)
  have hf := read_zero (d1 hz (h.ric 3 (by decide)))
    (lin_val w (j := 51) (by decide) 2) ric_parts.1.1.2 (by decide)
  have hv := cancel_shift (end_diff (end_diff (w.nil 2).2.1)) (by decide : (1:ℤ) ≠ 0) he
  have hx := cancel_shift (end_diff (w.nil 3).1) (by decide : (2:ℤ) ≠ 0) hf
  exact (hz.append (follows (j := 58) (by decide) hv)).append (follows (j := 51) (by decide) hx)

theorem vanish3 (h : Tests w) (hz : Vanish w s2) : Vanish w s3 := by
  have he := read_zero (d2 hz (h.radial 3 (by decide)))
    (quad_val w (j := 61) (by decide) 2 1) q_parts.1.1.2 (by decide)
  have hf := read_zero (d1 hz (h.spin 3 (by decide)))
    (quad_val w (j := 62) (by decide) 2 (-1)) c_parts.2 (by decide)
  have hg := read_zero (d2 hz (h.ric 4 (by decide)))
    (lin_val w (j := 63) (by decide) 3) ric_parts.1.2 (by decide)
  have hv := cancel_two (end_diff (end_diff (w.nil 3).2.1))
    (by decide : (2:ℤ) ≠ 0) (by decide : (1:ℤ) ≠ 0) he
  have hu := cancel_two (end_diff (end_diff (w.nil 3).2.2))
    (by decide : (2:ℤ) ≠ 0) (by decide : (-1:ℤ) ≠ 0) hf
  have hx := cancel_shift (end_diff (end_diff (w.nil 4).1)) (by decide : (3:ℤ) ≠ 0) hg
  exact ((hz.append (follows (j := 61) (by decide) hv)).append
    (follows (j := 62) (by decide) hu)).append (follows (j := 63) (by decide) hx)

theorem q4 (h : Tests w) (hz : Vanish w s3) :
    ((6:ℤ):F) * point w 49 ^ 2 + shift w.L 3 (shift w.L 2 (point w 64)) = 0 :=
  read_zero (d2 hz (h.radial 4 (by decide)))
    ((scaled_val 6 (var (point w) 49).square).add (quad_val w (j := 64) (by decide) 3 2))
    q_parts.1.2 (by decide)

theorem vanish4 (h : Tests w) (hz : Vanish w s3) : Vanish w s4 := by
  have he := congrArg w.L (q4 h hz)
  have hp : w.L (point w 49) = 0 :=
    hz 58 (by decide +kernel)
  rw [map_add,w.L.leibniz,w.L.map_intCast,pow_two,w.L.leibniz,hp,smul_zero,add_zero,
    smul_zero,smul_zero,add_zero,zero_add,shift_diff,shift_diff,map_zero] at he
  have hv := cancel_two (end_diff (end_diff (end_diff (w.nil 4).2.1)))
    (by decide : (3:ℤ) ≠ 0) (by decide : (2:ℤ) ≠ 0) he
  exact hz.append (follows (j := 73) (by decide) hv)

theorem vanish5 (h : Tests w) (hz : Vanish w s2) (hg : Vanish w s3) (hk : Vanish w s4)
    (hp : point w 49 = 0) : Vanish w s5 := by
  have hp' := follows (j := 49) (by decide) hp
  have he := read_zero (d1 (hz.append hp') (h.radial 3 (by decide)))
    (quad_val w (j := 52) (by decide) 2 1) q_parts.2 (by decide)
  have hf := read_zero (d1 (hz.append hp') (h.ric 4 (by decide)))
    (lin_val w (j := 54) (by decide) 3) ric_parts.2 (by decide)
  have hv := cancel_two (end_diff (w.nil 3).2.1)
    (by decide : (2:ℤ) ≠ 0) (by decide : (1:ℤ) ≠ 0) he
  have hx := cancel_shift (end_diff (w.nil 4).1) (by decide : (3:ℤ) ≠ 0) hf
  have ht := q4 h hg
  rw [hp,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at ht
  have hv' := cancel_two (end_diff (end_diff (w.nil 4).2.1))
    (by decide : (3:ℤ) ≠ 0) (by decide : (2:ℤ) ≠ 0) ht
  exact (((hk.append hp').append (follows (j := 52) (by decide) hv)).append
    (follows (j := 54) (by decide) hx)).append (follows (j := 64) (by decide) hv')

end

end QS.ParticularAlg.Fast.Rows.Code.Low
