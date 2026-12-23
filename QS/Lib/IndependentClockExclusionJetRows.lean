module

public import QS.Lib.IndependentClockExclusionJetMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the two variations to the actual formal row identities.
All oscillator terms of Q,C are three or more orders down. -/

public section

namespace QS.ClockExclusion.Frame

open ActiveClock MomentField Site Parameter Edge PressurePlace.Face Cert RowLift

variable {u : Site} {i : LinearSpin} {t : Frame u i} {s : ℚ} {a b g : Ser}

theorem row_bound (t : Frame u i) {p : CPoly} {d : ℤ}
    (hg : good point.w point.w d d p = true) : OrdGe u.o (eval u.jets p) (-(d:ℚ)) := by
  have he : Between point point (1/2) (1/2) 1 1 := by constructor <;> norm_num [point]
  have hx : OrdGe u.o u.x (-1) := by
    rcases t.ordinary.tilt with h|h
    · exact h.mono (by norm_num)
    exact .of_eq h.2.1
  have hy : OrdGe u.o u.Y (-1) := by simpa only [max_self] using t.ordinary.spin
  have hh (n : ℕ) : u.Lead (u.jets n) (u.jets n) (Weight.cost 1 1 n) :=
    Lead.refl (u.jet_bounds zero_le_one t.ordinary.drift.ge t.ordinary.speed.bound hx hy n)
  exact (he.face hh hg).bound.mono (by linarith)

theorem Trial.coeff (h : t.Trial s a b g) {p : CPoly} {d : ℕ}
    (hg : good point.w point.w d d p = true)
    (hl : good point.w point.w ((d:ℤ)-3) ((d:ℤ)-3) (modeRow p) = true)
    (hz : eval u.jets p = 0) :
    t.toParameter.Reg s (eval (t.tab s a b g) (peak d (pureRow p))).snd := by
  obtain ⟨_,_,he⟩ := h.table.row h.step p hg
  have hr := he.rem
  rw [zpow_natCast] at hr
  have hc : eval u.jets (pureRow p)+eval u.jets (modeRow p) = 0 :=
    (split_eval pureTerm p u.jets).trans hz
  have hs : Higher u.o (eval u.jets (pureRow p)*t.z^d) s := by
    rw [eq_neg_of_add_eq_zero_left hc]
    exact Higher.of_ge (u.ho.ge_mul (u.ho.ge_neg (t.row_bound hl)) (u.ho.ge_pow t.ge_z d))
      (by push_cast; linarith [h.step.upper])
  simpa only [sub_sub_cancel] using (Parameter.small (t := t.toParameter) hs).sub hr

theorem Trial.radial (h : t.Trial s a b g) :
    t.toParameter.Reg s (c (qa (t.κ^2) t.S s)*a+c (qb (t.κ^2) t.S s)*b+c (qg t.S s)*g) := by
  have hg := unit_q
  simp only [Edge.test,Bool.and_eq_true] at hg
  have he := h.coeff (d := 4) hg.1 q_low u.data.four_rows.1.q
  rw [show (((4:ℕ):ℤ)) = 4 by rfl] at he
  rwa [ParticularAlg.Symbols.Form.checked (t.tab s a b g) radial_ok,t.q_variation] at he

theorem Trial.angular (h : t.Trial s a b g) :
    t.toParameter.Reg s (c (ca (t.κ^2) t.S s)*a+c (cb (t.κ^2) t.S s)*b+c (cg (t.κ^2) t.S s)*g) := by
  have hg := unit_c
  simp only [Edge.test,Bool.and_eq_true] at hg
  have he := h.coeff (d := 5) hg.1 c_low u.data.four_rows.1.c
  rw [show (((5:ℕ):ℤ)) = 5 by rfl] at he
  rwa [ParticularAlg.Symbols.Form.checked (t.tab s a b g) angular_ok,t.c_variation] at he

end QS.ClockExclusion.Frame
