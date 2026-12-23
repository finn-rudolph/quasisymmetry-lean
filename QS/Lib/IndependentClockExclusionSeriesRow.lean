module

public import QS.Lib.IndependentClockExclusionCoefficients
public import QS.Lib.IndependentClockExclusionRapidInput
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Coefficients of weighted rows via normalized monomials. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open ActiveClock Packed PowerSeries Cert Edge PressurePlace.Face

noncomputable section

def monoAt (f : ℕ → Seq) (m : ℕ) : ℕ → Seq
  | 0 => int 1
  | n+1 => if digit m n = 0 then monoAt f m n
    else mul (monoAt f m n) (pow (f n) (digit m n))

def entry (f : ℕ → Seq) (d : ℤ) (e : ℤ × ℕ) (j : ℕ) :=
  let r := (d-deg point.w e.2).toNat
  if r ≤ j then times (Packed.const e.1) (monoAt f e.2 39 (j-r)) else empty

def row (f : ℕ → Seq) (d : ℤ) (p : CPoly) (j : ℕ) :=
  collect (p.map fun e => entry f d e j)

variable {u : Site} {w : Rapid u} {y : ℕ → u.Res} {f : ℕ → Seq} {d : ℤ}

def Slots (w : Rapid u) (y : ℕ → u.Res) (f : ℕ → Seq) :=
  ∀ i, i < 39 → Represents y (f i) (w.series (w.input i))

theorem Slots.mono (h : Slots w y f) (m n : ℕ) (hn : n ≤ 39) :
    Represents y (monoAt f m n) (w.series (∏ i ∈ Finset.range n, w.input i ^ digit m i)) := by
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty,map_one,monoAt]
    simpa only [Int.cast_one] using integer y 1
  | succ n ih =>
    rw [monoAt,Finset.prod_range_succ]
    split
    next he =>
      rw [he,pow_zero,mul_one]
      exact ih (by omega)
    rw [map_mul,map_pow]
    exact (ih (by omega)).mul ((h n hn).pow _)

def mval (w : Rapid u) (m : ℕ) := ∏ i ∈ Finset.range 39, w.input i ^ digit m i

theorem mval_eq (w : Rapid u) {m : ℕ} (hm : m < 256^39) :
    (mval w m : Ser) = mono u.jets m*w.z^deg point.w m := by
  have hw (i : ℕ) (hi : 19 ≤ i) : point.w i = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> omega
  have he : mono u.jets m = ∏ i ∈ Finset.range 39, u.jets i^digit m i := by
    rw [mono_eq_prod _ (le_max_left m 39)]
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 39))
    intro i _ hi
    have hh : m < 256 ^ i := hm.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [Finset.mem_range] at hi; omega))
    rw [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]
  rw [he,← Weight.deg_large _ hw m 39 (by decide)]
  suffices he : ∀ j, (↑(∏ i ∈ Finset.range j, w.input i ^ digit m i) : Ser) =
      (∏ i ∈ Finset.range j, u.jets i ^ digit m i)*w.z^(degN point.w m j) from he _
  intro j
  induction j with
  | zero => simp [degN]
  | succ j ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,Subring.coe_mul,Subring.coe_pow,
      ih,degN,zpow_add₀ w.nz,zpow_mul,zpow_natCast]
    change _ * (u.jets j*w.z^point.w j)^_ = _
    ring

def term (w : Rapid u) (d : ℤ) (e : ℤ × ℕ) : u.Reg :=
  e.1 * mval w e.2 * w.Z^(d-deg point.w e.2).toNat

theorem Slots.entry (h : Slots w y f) (d : ℤ) (e : ℤ × ℕ) (j : ℕ) :
    Gives y (Series.entry f d e j) (coeff j (w.series (term w d e))) := by
  rw [term,map_mul,map_pow,w.z_eq,coeff_mul_X_pow',map_mul,map_intCast]
  unfold Series.entry
  dsimp only
  split
  · rw [coeff_intCast_mul]
    exact (num y _).mul (h.mono _ 39 le_rfl _)
  exact zero_val _

theorem terms_coe (w : Rapid u) {p : CPoly} (hg : good point.w point.w d d p = true)
    (hc : Triple.small_codes p = true) :
    (↑((p.map (term w d)).sum) : Ser) = eval u.jets p*w.z^d := by
  induction p with
  | nil => simp [eval_nil]
  | cons e p ih =>
    simp only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hg
    simp only [Triple.small_codes,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [List.map_cons,List.sum_cons,Subring.coe_add,ih hg.2 hc.2,eval_cons,add_mul]
    congr 1
    rw [term,Subring.coe_mul,Subring.coe_mul,Subring.coe_intCast,Subring.coe_pow,mval_eq w hc.1]
    change _ * w.z^_ = _
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hg.1.1),mul_assoc,mul_assoc,
      ← zpow_add₀ w.nz,add_sub_cancel,mul_assoc]

theorem Slots.vanish (h : Slots w y f) {p : CPoly} (hg : good point.w point.w d d p = true)
    (hc : Triple.small_codes p = true) (he : eval u.jets p = 0) (j : ℕ) :
    Gives y (row f d p j) 0 := by
  have ht : (p.map (term w d)).sum = 0 := by
    apply Subtype.ext
    rw [terms_coe w hg hc,he,zero_mul]
    rfl
  intro hr
  rw [row,collect_val hr,List.map_map]
  have ha := congrArg (fun t => coeff j (w.series t)) ht
  simp only [map_list_sum,map_zero] at ha
  refine Eq.trans ?_ ha
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e hm
  exact h.entry d e j (List.all_eq_true.mp hr _ (List.mem_map.mpr ⟨e,hm,rfl⟩))

end
end QS.ClockExclusion.Series
