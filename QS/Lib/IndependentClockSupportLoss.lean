module

public import QS.Lib.IndependentClockSupportWindow
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Clear the clock poles *within each monomial*. The support certificate then leaves only the
face and the two borderline linear sources. This also applies to the fourth row with its two
cubic slots. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World)
open Cert RowLift PressurePlace.Face Harmonic

noncomputable section

def cost (i : ℕ) : ℕ :=
  if i = 19 ∨ i = 20 then 1 else if i = 21 ∨ i = 22 then 2
  else if i = 23 ∨ i = 24 then 3 else 0

def debt (m : ℕ) := first m + 2 * second m + 3 * third m

variable {M : Type} [Field M] {b : ℕ} {w : Window b}

def cover (t : World M) (z : ℕ → World M) (i : ℕ) := z i * t^cost i

theorem cover_mono (t : World M) (z : ℕ → World M) (m : ℕ) :
    mono (cover t z) m = mono z m * t^debt m := by
  rw [mono_eq_prod _ (le_max_left m 25),mono_eq_prod _ (le_max_left m 25)]
  simp only [cover,mul_pow,Finset.prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right m 25))
    (f := fun i => cost i * digit m i) (by
      intro i _ hi
      simp only [Finset.mem_range] at hi
      rw [show cost i = 0 by unfold cost; split_ifs <;> omega,zero_mul])]
  rw [show 25 = 19+6 by rfl,Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range 19) (by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [show cost i = 0 by unfold cost; split_ifs <;> omega,zero_mul])]
  norm_num [Finset.sum_range_succ,cost,debt,first,second,third]
  ring

variable [CharZero M] {t : World M} {z z' : ℕ → World M}

theorem paid (ht : Small w t) (hz : ∀ i, Good w (cover t z i))
    {m d : ℕ} (h : debt m < d) (e : ℕ) (a : ℤ) :
    Small w ((a : World M)*mono z m*(t*PowerSeries.X^e)^d) := by
  have hm := (Same.monomial (fun i => Same.refl (hz i)) m).good
  rw [cover_mono] at hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show debt m + 1 ≤ d from h)
  rw [mul_pow,← pow_mul,← mul_assoc]
  apply Small.shift
  rw [hk,pow_add,pow_succ]
  convert (((ht.left hm).mul (ht.good.pow k)).left (Good.int a)) using 1
  ring

theorem strip (ht : Small w t) (hz : ∀ i, Same w (cover t z i) (cover t z' i))
    {d l : ℤ} {p : CPoly} (hl : 1 ≤ l) (h : Harmonic.Support d l p) (e : ℕ) :
    let H := t*PowerSeries.X^e
    Small w (row H z d p - eval z' (Site.Fibre.face d p) -
      row H z d (part first d 1 p) - row H z d (part second d 2 p)) := by
  dsimp only
  induction p with
  | nil => simp only [row,Site.Fibre.face,part,List.filter_nil,List.map_nil,List.sum_nil,
      eval_nil,sub_zero]; exact .zero
  | cons v p ih =>
    have hv := h v List.mem_cons_self
    specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    let H := t*PowerSeries.X^e
    let r := (v.1 : World M)*mono z v.2*H^(Harmonic.loss d v.2).toNat
    have hh : Small w (r -
        (if deg Edge.base.w v.2 = d then v.1 * mono z' v.2 else 0) -
        (if first v.2 = 1 ∧ Harmonic.loss d v.2 = 1 then r else 0) -
        (if second v.2 = 1 ∧ Harmonic.loss d v.2 = 2 then r else 0)) := by
      unfold shape at hv
      have hd : Harmonic.loss d v.2 = d - deg Edge.base.w v.2 := rfl
      split_ifs with h₀ h₁ h₂ <;> try omega
      · have he : debt v.2 = 0 := by unfold debt;omega
        have hm := (Same.monomial hz v.2).diff
        rw [cover_mono,cover_mono,he,pow_zero,mul_one,mul_one] at hm
        dsimp only [r]
        rw [show Harmonic.loss d v.2 = 0 by omega,Int.toNat_zero,pow_zero,mul_one,sub_zero,
          sub_zero,← mul_sub]
        exact hm.left (.int _)
      all_goals first
        | simp only [sub_zero,sub_self]; exact .zero
        | simp only [sub_zero]; exact paid ht (fun i => (hz i).good) (by unfold debt; omega) e _
    convert hh.add ih using 1
    unfold r H
    simp only [row,Site.Fibre.face,part,List.filter_cons,Bool.and_eq_true,decide_eq_true_eq,
      List.map_cons,List.sum_cons]
    split_ifs <;> (try simp only [eval_cons,List.map_cons,List.sum_cons]) <;> ring

end
end QS.ClockExclusion.Support
