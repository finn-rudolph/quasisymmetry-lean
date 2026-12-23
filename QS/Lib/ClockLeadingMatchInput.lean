module

public import QS.Lib.ClockLeadingMatchCode
public import QS.Lib.ClockDiskInputCurve
import QS.Lib.ClockDiskInputLong
import QS.Lib.ClockDiskInputJac
import QS.Lib.ClockDiskInputCompare
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases

/-! The two quartic columns on one set of Taylor data. Keep the P4 numbering below 39, and take
the additional entries from diskVars. The four profile slots 31–34 are cleared only in the
unrestricted row, which already carries their replacements at 44–47. -/

@[expose] public section

namespace QS.ClockCurve.Curve.LeadingMatch

open ActiveClock Packed Cert RowLift Slice.Lift LaurentSeries TaylorField
open PressurePlace.Quartic

noncomputable section

variable (u : Curve)

def entries (i : ℕ) := if i < 39 then jetVars u.d u.s i else u.diskVars i

private theorem agrees {i : ℕ} (hi : i < 31 ∨ 35 ≤ i) :
    entries u i = u.diskVars i := by
  unfold entries
  split
  · interval_cases i <;> first | rfl | omega
  · rfl

private theorem kept {m : ℕ} (hm : keep m = true) :
    mono (entries u) m = mono u.diskVars m := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i < 31 ∨ 35 ≤ i
  · rw [agrees u hi]
  have hz := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hm (i-31) (List.mem_range.mpr (by omega)))
  rw [show 31+(i-31) = i by omega] at hz
  rw [hz,pow_zero,pow_zero]

private theorem deleted {m : ℕ} (hm : ¬keep m = true) : mono u.diskVars m = 0 := by
  have he : ∃ j < 4, digit m (31+j) ≠ 0 := by
    by_contra! h
    exact hm (List.all_eq_true.mpr (fun j hj => by rw [h j (List.mem_range.mp hj)]; decide))
  obtain ⟨j,hj,hne⟩ := he
  rw [mono_sub_unit _ hne,show u.diskVars (31+j) = 0 by interval_cases j <;> rfl,mul_zero]

private theorem specialize (p : CPoly) :
    eval (entries u) (p.filter fun a => keep a.2) = eval u.diskVars p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.filter_cons,eval_cons]
    split
    · next h => rw [eval_cons,kept u h,ih]
    · next h => rw [deleted u h,mul_zero,zero_add,ih]

theorem base_zero : eval (entries u) base = 0 :=
  (specialize u row42).trans (u.c42_input_of_checks checked_long checked_jac checked_curl)

private theorem pilot {p : CPoly} (h : Nat.blt (orAll p) (256^39) = true) :
    eval (entries u) p = eval (jetVars u.d u.s) p := by
  apply eval_match
  intro i hi
  rw [entries,ite_eq_left]
  by_contra! hh
  have hl := (Nat.blt_eq.mp h).trans_le (Nat.pow_le_pow_right (by decide : 0 < 256) hh)
  exact hi (by rw [digit,Nat.div_eq_of_lt hl,Nat.zero_mod])

theorem m_zero : eval (entries u) jet_M_0 = 0 :=
  (pilot u (by decide +kernel)).trans u.four_rows.1.m

theorem n_zero : eval (entries u) jet_N_0 = 0 :=
  (pilot u (by decide +kernel)).trans u.four_rows.2

private theorem model : Model (entries u) laurentD.intDeriv := by
  have h := jet_model u.hr u.hs u.rows
  exact ⟨h.d_k,h.d_ki,h.d_x,h.d_P0,h.d_P1,h.d_P2,h.d_P3,h.d_P4,h.d_P5,h.d_T0,h.d_T1,
    h.d_T2,h.d_T3,h.d_T4,h.d_T5,h.d_a,h.d_b,h.d_c,h.d_d,h.d_nu,h.d_ni,h.d_b20,h.d_b11,
    h.d_b02,h.d_c30,h.d_c21,h.d_c12,h.d_I2,h.d_I4,h.d_pp,h.guard_k,h.guard_nu⟩

private theorem extended {b : ℕ × CPoly} (hb : b ∈ extendedRates) :
    eval (entries u) b.2 = laurentD.intDeriv (entries u b.1) := by
  obtain ⟨r,hr,hb⟩ := List.mem_flatMap.mp hb
  have he : b = r ∨ b = (11, (v 42).terms) ∨ b = (18, (v 43).terms) := by
    split_ifs at hb <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb <;> tauto
  rcases he with rfl|rfl|rfl
  · exact (model u).rates_ok _ hr
  · exact ((var (entries u) 42) rfl).trans
      ((Tilt.taylor_iter u.d.pD u.s 7).trans (jet_advance _ _ 6).symm)
  · exact ((var (entries u) 43) rfl).trans
      ((Tilt.taylor_iter u.d.Yc u.s 7).trans (jet_advance _ _ 6).symm)

private theorem advanced {p : CPoly} (hp : eval (entries u) p = 0) :
    Gives (entries u) (advance p) 0 := by
  have h := (raw p).diff_val (cs := extendedRates.map fun r => (r.1,raw r.2))
    laurentD.intDeriv (x := entries u) (by
      intro c hc
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
      exact fun _ => extended u hr) (model u).consts_ok
  rw [Packed.val,raw,hp,map_zero] at h
  exact h

private theorem jets : ∀ b ∈ ops, Gives (entries u) b.2 0 := by
  have hq : eval (entries u) jet_Q2_0 = 0 := (pilot u (by decide +kernel)).trans u.four_rows.1.q
  have hc : eval (entries u) jet_C_0 = 0 := (pilot u (by decide +kernel)).trans u.four_rows.1.c
  have hr := (model u).rates_ok
  have hf := (model u).consts_ok
  have h₄ := eval_jet_Q2_4 _ _ hr hf
  have h₂ := eval_jet_C_2 _ _ hr hf
  rw [hq,map_zero,map_zero,map_zero,map_zero] at h₄
  rw [hc,map_zero,map_zero] at h₂
  intro b hb
  simp only [ops,List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun _ => hq
  · exact fun _ => (eval_jet_Q2_1 _ _ hr hf).trans (by rw [hq,map_zero])
  · exact fun _ => (eval_jet_Q2_2 _ _ hr hf).trans (by simp only [hq,map_zero])
  · exact fun _ => (eval_jet_Q2_3 _ _ hr hf).trans (by simp only [hq,map_zero])
  · exact fun _ => h₄
  · exact advanced u h₄
  · exact fun _ => hc
  · exact fun _ => (eval_jet_C_1 _ _ hr hf).trans (by rw [hc,map_zero])
  · exact fun _ => h₂
  · exact advanced u h₂

private theorem sum_zero {l : List Packed} (hl : ∀ p ∈ l, Gives (entries u) p 0) :
    Gives (entries u) (collect l) 0 := by
  intro ho
  rw [collect_val ho]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact hl p hp (List.all_eq_true.mp ho _ hp)

theorem adjusted_zero : Gives (entries u) adjusted 0 := by
  apply Gives.rewriteAll
  · apply sum_zero
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact fun _ => base_zero u
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    have hm : Gives (entries u) (asPacked c.1) (c.1.val (entries u)) := fun h =>
      Form.eval_code _ _ h
    simpa only [mul_zero] using hm.mul (jets u _ hc)
  intro r hr
  have he : r = inverseK ∨ r = rn := by simpa [simplify] using hr
  rcases he with rfl|rfl
  · change Gives (entries u) (const 1) (((1:ℤ):Ser)*(entries u 0*(entries u 1*1)))
    rw [mul_one,(model u).guard_k,mul_one]
    exact num _ 1
  · change Gives (entries u) (const 1) (((1:ℤ):Ser)*(entries u 2*(entries u 3*1)))
    rw [mul_one,(model u).guard_nu,mul_one]
    exact num _ 1

end

end QS.ClockCurve.Curve.LeadingMatch
