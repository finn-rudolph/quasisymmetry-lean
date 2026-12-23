module

public import QS.Proofs.AlgFastRowsTaylor
import QS.Lib.CertSum
import QS.Proofs.DiskRowsDelta
import Mathlib.Tactic.Ring

/-! The fast residual uses d.without 3. The lower equations are
unchanged because their input rows omit the third transported modes. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Bridge

open HahnSeries LaurentSeries Cert RowLift PressureRowModel

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ} {J : Set ℝ}
  {w : Frame d s F}


open Pressure ParticularAlg.Rows Symbols

theorem regular (h : Chart d J s) : (d.without 3).RegularOn J := DiskRows.regular_without h.regular 3

def earlySlots := [9,10,16,17] ++ slots

theorem unchanged {p : CPoly} (hs : suppOk earlySlots 39 (orAll p) = true) (d : PressureData)
    (l : ℝ) : inputValue (auxData (d.without 3)) p l = inputValue (auxData d) p l := by
  have he (i : ℕ) (hi : i ∈ earlySlots) : vars (auxData (d.without 3)) i = vars (auxData d) i := by
    simp only [earlySlots,List.mem_append,slots,List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rfl
  unfold inputValue eval
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  unfold mono
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hd : digit t.2 i = 0
  · rw [hd,pow_zero,pow_zero]
  · dsimp only
    rw [he i (suppOk_spec hs i (ne_of_gt ((Nat.pos_of_ne_zero hd).trans_le
      (digit_le_orAll ht i))))]

theorem lower (h : Chart d J s) : P4 (d.without 3) J := by
  have hr := regular h
  have hh := ratesOn_of_riccatiOn h.regular h.rows.1
  have hk := ratesOn_of_riccatiOn hr h.rows.1
  refine ⟨h.rows.1,fun l hl => ?_⟩
  have he := q_identity hr hk hl
  have hf := c_identity hr hk hl
  have hg := q3_identity hr hk hl
  rw [unchanged (p := jet_Q2_0) (by decide +kernel),q_identity h.regular hh hl,(h.rows.2 l hl).1,mul_zero] at he
  rw [unchanged (p := jet_C32_0) (by decide +kernel),
    unchanged (p := correction) (by decide +kernel),c_identity h.regular hh hl,
    (h.rows.2 l hl).2.1,mul_zero] at hf
  rw [unchanged (p := jet_Q3_0) (by decide +kernel),
    unchanged (p := qCorr) (by decide +kernel),q3_identity h.regular hh hl,
    (h.rows.2 l hl).2.2,mul_zero] at hg
  exact ⟨(mul_eq_zero.mp he.symm).resolve_left (by norm_num),
    (mul_eq_zero.mp hf.symm).resolve_left (by norm_num),
    (mul_eq_zero.mp hg.symm).resolve_left (by norm_num)⟩

end

end QS.ParticularAlg.Fast.Rows.Bridge
