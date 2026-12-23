module

public import QS.Lib.IndependentClockExclusionRapidTable
public import QS.Lib.IndependentClockExclusionRapidTilt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! The indicial equations at the bounded-tilt initial point.
The three diagonal factors are (1−r), 8(1−r)(2−r), and
−24(1−r)(3−r)(4−r). -/

public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Parameter Edge Site TrivSqZeroExt ParticularAlg

variable {u : Site} {w : Rapid u} {n : ℕ} {s : ℚ} {a b g : Ser}

theorem Trial.radial (h : w.Trial n s a b g) :
    Higher u.o (((8*(1-rate n s)^2:ℚ):Ser)*a +
      ((8*(1-rate n s)*(2-rate n s):ℚ):Ser)*b) s := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hg := unit_q
  simp only [Edge.test,Bool.and_eq_true] at hg
  have hh := h.table.poly h.speed.smooth h.upper hg.1
  rw [show Cert.eval u.jets RowLift.jet_Q2_0 = 0 from u.data.four_rows.1.q,zero_mul] at hh
  have he := hh.at_zero
  have hx := (w.base n s a b g).radial
  rw [Symbols.Form.checked _ Fast.q_ok] at hx
  rw [Symbols.Form.checked _ face_q,hx] at he
  convert he using 1
  simp only [tab,jetData,initialJet,changeJet,TrivSqZeroExt.snd,Nat.reduceEqDiff,
    Nat.reduceLeDiff,Nat.reduceLT,Nat.reduceSub,and_self,false_and,map_mul,
    map_add,map_natCast,map_one]
  push_cast
  ring

theorem Trial.angular (h : w.Trial n s a b g) :
    Higher u.o (((-24*(1-rate n s)*(3-rate n s)*(4-rate n s):ℚ):Ser)*g) s := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hg := unit_c
  simp only [Edge.test,Bool.and_eq_true] at hg
  have hh := h.table.poly h.speed.smooth h.upper hg.1
  rw [show Cert.eval u.jets RowLift.jet_C_0 = 0 from u.data.four_rows.1.c,zero_mul] at hh
  have he := hh.at_zero
  have hx := (w.base n s a b g).angular
  rw [Symbols.Form.checked _ Fast.c_ok] at hx
  rw [Symbols.Form.checked _ face_c,hx] at he
  convert he using 1
  simp only [tab,jetData,initialJet,changeJet,TrivSqZeroExt.snd,Nat.reduceEqDiff,
    Nat.reduceLeDiff,Nat.reduceLT,Nat.reduceSub,and_self,and_false,map_mul,
    map_add,map_natCast,map_one,map_zero]
  push_cast
  ring

theorem Trial.solve (h : w.Trial n s a b g) :
    Higher u.o a s ∧ Higher u.o b s ∧ Higher u.o g s := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn (j : ℕ) : (j:ℚ)-rate n s ≠ 0 := by
    unfold rate
    have hl := h.lower
    have hu := h.upper
    rcases le_or_gt j n with hj|hj
    · have he : (j:ℚ) ≤ n := by exact_mod_cast hj
      linarith
    have he : (n:ℚ)+1 ≤ j := by exact_mod_cast hj
    linarith
  have h₁ : 1-rate n s ≠ 0 := by simpa using hn 1
  have h₂ : 2-rate n s ≠ 0 := by simpa using hn 2
  have h₃ : 3-rate n s ≠ 0 := by simpa using hn 3
  have h₄ : 4-rate n s ≠ 0 := by simpa using hn 4
  have ha := kill (u.rational _) (by exact_mod_cast h₁) h.variation
  have hb := h.radial.sub u.ho (show Higher u.o (((8*(1-rate n s)^2:ℚ):Ser)*a) s by
    rw [mul_comm]
    exact raise ha (u.bounded (u.rational _)))
  rw [add_sub_cancel_left] at hb
  refine ⟨ha,kill (u.rational _) ?_ hb,kill (u.rational _) ?_ h.angular⟩
  · exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (8:ℚ) ≠ 0) h₁) h₂
  exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-24:ℚ) ≠ 0) h₁) h₃) h₄

end QS.ClockExclusion.Rapid
