module

public import QS.Lib.ClockZeroPlaceJets
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Checked substitution of rising products in a face. In the auxiliary
variables below 4 through 9 are free parameters. Slot 19 is the sign.
The profile and oscillator parameters can be retained verbatim. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open UnitPlace PressurePlace PressurePlace.Face Cert RowLift

noncomputable section

namespace Code

def params (y : ℕ → ℂ) (j r s t d a b : ℂ) : ℕ → ℂ
  | 0 | 1 => 1
  | 4 => r
  | 5 => s
  | 6 => t
  | 7 => d
  | 8 => a
  | 9 => b
  | 19 => j
  | i => y i

theorem src_val (m : Model) (y : ℕ → ℂ) :
    (fun i => (src m i).val y) = vals y (m.x.val y) (m.p.val y) (m.q.val y)
      (m.mu.val y) (m.a.val y) (m.b.val y) := by
  funext i
  simp only [src,vals]
  split_ifs <;> simp only [num,Formula.val,Int.cast_one,jetF_val]

variable {m : Model} {p : CPoly} {f : Formula} {u : Curve} {v : Place}
  {l : Scales} {W : ℕ → Vec} {rs : List Vec} {a : Vec} {z : ℕ → Ser} {y : ℕ → ℂ}

theorem compact_val (y : ℕ → ℂ) (hk : y 0 * y 1 = 1) (hn : y 2 * y 3 = 1)
    (hj : y 19 ^ 2 = -1) (p : CPoly) : eval y (compact p) = eval y p := by
  have hf (l : CPoly) :
      eval y (l.filter fun t => decide (t.1 ≠ 0)) = eval y l := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      simp only [List.filter_cons,decide_eq_true_eq]
      split
      · rw [eval_cons,ih,eval_cons]
      · rename_i he
        rw [ih,eval_cons,not_not.mp he,Int.cast_zero,zero_mul,zero_add]
  rw [compact,hf,reduce_eval y hk hn hj]

theorem reads_ok (hh : reads m p f = true) (y : ℕ → ℂ)
    (hk : y 0 * y 1 = 1) (hn : y 2 * y 3 = 1) (hj : y 19 ^ 2 = -1) :
    eval (vals y (m.x.val y) (m.p.val y) (m.q.val y)
      (m.mu.val y) (m.a.val y) (m.b.val y)) p = f.val y := by
  simp only [reads,Bool.and_eq_true,decide_eq_true_eq] at hh
  rw [← src_val,← val_substitute y (src m) hh.1.1.1]
  change (Plug m p).val y = _
  rw [← Formula.eval_poly _ hh.1.1.2,← Formula.eval_poly _ hh.1.2,
    ← compact_val y hk hn hj,hh.2,compact_val y hk hn hj]

theorem vals_params {j : ℂ} (hj : y 19 = j) (r s t d a b R S T D U V : ℂ) :
    vals (params y j r s t d a b) R S T D U V = vals y R S T D U V := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | _ + 20 => rfl
  | 19 => exact hj.symm

/-- A raw (unsigned) face does not use slots from 19 on. -/
theorem short_eval (hr : p.all (fun e => decide (e.2 < 256^19)) = true)
    (y z : ℕ → ℂ) (h : ∀ i < 19, y i = z i) : eval y p = eval z p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hr
    rw [eval_cons,eval_cons,ih hr.2]
    congr 2
    have hs (x : ℕ → ℂ) : mono x e.2 = ∏ i ∈ Finset.range 19, x i ^ digit e.2 i := by
      rw [mono_eq_prod _ (le_max_left e.2 19)]
      symm
      apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right e.2 19))
      intro i _ hi
      have hi' := le_of_not_gt (mt Finset.mem_range.mpr hi)
      have h' : e.2 < 256 ^ i := hr.1.trans_le (Nat.pow_le_pow_right (by decide) hi')
      rw [digit, Nat.div_eq_of_lt h', Nat.zero_mod, pow_zero]
    rw [hs,hs]
    exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem raw_ok {r s t d u b : ℂ} (hh : raw p f = true) (hn : y 2*y 3 = 1)
    (hz : eval (vals y r s t d u b) p = 0) :
    f.val (params y Complex.I r s t d u b) = 0 := by
  obtain ⟨hs,he⟩ := Bool.and_eq_true_iff.mp hh
  rw [← reads_ok he (params y Complex.I r s t d u b) (one_mul 1) hn Complex.I_sq]
  refine Eq.trans (short_eval hs _ _ ?_) hz
  intro i hi
  interval_cases i <;> rfl

theorem read_ok {j r s t d u b : ℂ} (hh : reads m p f = true) (hn : y 2*y 3 = 1)
    (h19 : y 19 = j) (hj : j^2 = -1) :
    let Y := params y j r s t d u b
    eval (vals y (m.x.val Y) (m.p.val Y) (m.q.val Y)
      (m.mu.val Y) (m.a.val Y) (m.b.val Y)) p = f.val Y := by
  intro Y
  rw [← reads_ok hh Y (one_mul 1) hn hj]
  exact (congrArg (fun z => eval z p) (vals_params h19 r s t d u b _ _ _ _ _ _)).symm

end Code

end

end QS.ClockCurve.Curve.ZeroPlace
