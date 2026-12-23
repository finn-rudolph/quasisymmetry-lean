module

public import QS.Data.QuarticRigidityBoundSum
public import QS.Proofs.QuarticRigidityDeepInput
import Mathlib.Tactic.LinearCombination
import QS.Lib.PressureQuarticChain

/-! Bounded T over infinity, allowing arbitrary derivatives of T.
The two top polynomials are combined before taking the residue. The closed checks in
QS/Data/QuarticRigidityBound* come from gen/quartic_bound.py. -/

public section

namespace QS.Quartic

open QS.Cert PressureInput PressureQuartic Tables

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

namespace Tables

open Pole

theorem bounded_eq {K : Type*} [Field K] (a b : ℕ → K)
    (hs : ∀ i, i ≠ 62 → i ≠ 63 → a i = b i)
    (h3 : eval b bq3 = 0) (h4 : eval a bq4 = 0) :
    balance brest bp7 bp8 b (a 62) (a 63) := by
  unfold balance
  have hu := brest_short
  simp only [Bool.and_eq_true] at hu
  have he := checkSum_sound a _ bsum_check
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, eval_cons,eval_nil,
    atom, mono_zero, mono_unit, topCode_val, short_eval hs hu.1.1.1, short_eval hs hu.1.1.2,
    short_eval hs hu.1.2, short_eval hs hu.2, hs 2 (by decide) (by decide),
    hs 6 (by decide) (by decide), h3, h4, mul_zero] at he
  push_cast at he
  linear_combination he

theorem bound_vanish (h : FixedK d J k) (l : ℝ) (hl : l ∈ J) :
    val (coords d (jets d)) l bq3 = 0 ∧ val (deep d) l bq4 = 0 := by
  have hi := jet_ins_ok h (n := 3) (by decide) (by decide)
  have hg := hi.env.guards l hl
  have ha := finalCheck_sound (rep_row hi (by decide) le_rfl (by decide)) bq3_check (by decide) hl hg.1 hg.2
  have hd := (deep_env h).guards l hl
  have hb := finalCheck_sound (bounded_row h) bq4_check (by decide) hl hd.1 hd.2
  have h3 : Pressure.C d 3 0 l = 0 := (mul_eq_zero.mp (h.rows.1.2 l hl).2.2).resolve_left
    (mul_ne_zero (by norm_num) h.regular.transverse)
  have h4 : Pressure.C d 4 0 l = 0 := (mul_eq_zero.mp (h.rows.2 l hl).2.2).resolve_left
    (mul_ne_zero (by norm_num) h.regular.transverse)
  change (Pressure.terminal d (Pressure.shape d 3) 3).coeff (key 2 0) l = 0 at h3
  change (Pressure.terminal d (Pressure.shape d 4) 4).coeff (key 3 0) l = 0 at h4
  simp only [ha,hb,h3,h4,mul_zero,and_self]

end Tables

open Pole

theorem FixedK.bounded_rows (h : FixedK d J k) : BoundedRows d J := by
  refine ⟨brest,bp7,bp8,brest_weight,bp7_weight,bp8_weight,?_⟩
  intro s hs
  let a := fun i => germ s (deep d i)
  have eq : ∀ i, i ≠ 62 → i ≠ 63 → a i = Pole.chart d s i := by
    intro i r u
    simp only [a, Pole.chart, deep_eq d i r u]
  have h3 : eval (Pole.chart d s) bq3 = 0 :=
    transfer_poly h.regular.isOpen hs (jet_env h).smooth (fun l hl => (bound_vanish h l hl).1)
  have h4 : eval a bq4 = 0 :=
    transfer_poly h.regular.isOpen hs (deep_env h).smooth (fun l hl => (bound_vanish h l hl).2)
  have he := bounded_eq a (Pole.chart d s) eq h3 h4
  rw [show a 62 = ordinary^[7] (germ s d.Yc) from (germ_iterate s d.Yc 7).symm,
    show a 63 = ordinary^[8] (germ s d.Yc) from (germ_iterate s d.Yc 8).symm] at he
  exact he

end QS.Quartic
