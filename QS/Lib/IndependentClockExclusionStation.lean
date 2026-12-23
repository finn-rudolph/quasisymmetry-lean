module

public import QS.Lib.IndependentClockExclusionObserveEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! At the endpoint write each retained slot as k^w j^e times a
normalized variable, with k = j n (signed clock rate) and j² = −1.
In particular n = −j k and I₂ = j W/k. Every monomial in a row
has the same weight and even e. This allows checks with ordinary
integer polynomial arithmetic. -/

@[expose] public section

namespace QS.ClockExclusion.Station

open ActiveClock MomentField PressurePlace PressurePlace.Face Cert

noncomputable section

def weight (i : ℕ) : ℤ :=
  if i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 13 then 1
  else if i = 3 ∨ i = 35 then -1
  else if i = 6 ∨ i = 14 then 2
  else if i = 7 ∨ i = 15 then 3 else 0

def phase (i : ℕ) : ℕ :=
  if i = 2 ∨ i = 3 ∨ i = 26 ∨ i = 29 ∨ i = 35 then 1 else 0

def used (i : ℕ) : Prop :=
  i < 8 ∨ 12 ≤ i ∧ i ≤ 15 ∨ 25 ≤ i ∧ i ≤ 30 ∨ i = 35 ∨ i = 37

def angle (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => angle m i + phase i * digit m i

def valid (d : ℤ) (m : ℕ) :=
  decide (m < 256^39 ∧ degN weight m 39 = d ∧ angle m 39 = 2*(angle m 39/2))
    && (List.range 39).all (fun i => decide (digit m i = 0 ∨
      i < 8 ∨ 12 ≤ i ∧ i ≤ 15 ∨ 25 ≤ i ∧ i ≤ 30 ∨ i = 35 ∨ i = 37))

def change (p : CPoly) : CPoly := p.map fun e => (e.1*(-1)^(angle e.2 39/2),e.2)

universe u
variable {K : Type u} [Field K] {o : K → ℚ} {v : IsOrder o}
  {z : ℕ → K} {a : ℕ → Out v} {j k : Out v}

def Slots (v : IsOrder o) (z : ℕ → K) (a : ℕ → Out v) (j k : Out v) :=
  ∀ i, used i → Special v (z i) (k^weight i * j^phase i * a i)

theorem Slots.prefix (h : Slots v z a j k) (hk : k ≠ 0) (m n : ℕ)
    (hu : ∀ i < n, digit m i = 0 ∨ used i) :
    Special v (∏ i ∈ Finset.range n, z i ^ digit m i)
      (k^degN weight m n * j^angle m n * (∏ i ∈ Finset.range n, a i ^ digit m i)) := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.prod_empty,degN,angle,zpow_zero,pow_zero,
      one_mul] using Special.one v
  | succ n ih =>
    have ha := ih (fun i hi => hu i (by omega))
    rw [Finset.prod_range_succ,Finset.prod_range_succ,degN,angle]
    rcases hu n (by omega) with he|he
    · simpa only [he,pow_zero,mul_one,Nat.cast_zero,mul_zero,add_zero] using! ha
    rw [zpow_add₀ hk,zpow_mul,zpow_natCast,pow_add,pow_mul]
    convert ha.mul ((h n he).pow (digit m n)) using 1
    ring

theorem Slots.term (h : Slots v z a j k) (hk : k ≠ 0) (hj : j^2 = -1)
    {d : ℤ} {m : ℕ} (hv : valid d m = true) :
    Special v (mono z m) (k^d * (-1)^(angle m 39/2) * mono a m) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hv
  have hp := h.prefix hk m 39 hv.2
  have he : j^angle m 39 = (-1)^(angle m 39/2) := by
    conv_lhs => rw [hv.1.2.2,pow_mul,hj]
  have hm {L : Type u} [Field L] (b : ℕ → L) : mono b m = ∏ i ∈ Finset.range 39, b i^digit m i := by
    rw [mono_eq_prod _ (le_max_left m 39)]
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 39))
    intro i _ hi
    have ht : m < 256 ^ i := hv.1.1.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [Finset.mem_range] at hi; omega))
    rw [digit,Nat.div_eq_of_lt ht,Nat.zero_mod,pow_zero]
  rw [hv.1.2.1,he] at hp
  rw [hm z,hm a]
  exact hp

theorem Slots.vanish (h : Slots v z a j k) (hk : k ≠ 0) (hj : j^2 = -1)
    {d : ℤ} {p : CPoly} (hv : p.all (fun e => valid d e.2) = true)
    (he : eval z p = 0) : eval a (change p) = 0 := by
  apply mul_left_cancel₀ (zpow_ne_zero d hk)
  rw [mul_zero]
  suffices Special v (eval z p) (k^d * eval a (change p)) from this.drop he
  clear he
  induction p with
  | nil => rw [eval_nil,change,List.map_nil,eval_nil,mul_zero];exact Special.zero _
  | cons e p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hv
    rw [eval_cons,change,List.map_cons,eval_cons]
    have hc : Special v (e.1:K) (e.1:Out v) :=
      ⟨(e.1:Disk v),map_intCast (v.valuationSubring.subtype) _,map_intCast _ _⟩
    convert (hc.mul (h.term hk hj hv.1)).add (ih hv.2) using 1
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,change]
    ring

end
end QS.ClockExclusion.Station
