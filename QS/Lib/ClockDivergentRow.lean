module

public import QS.Lib.ClockDivergentJet

/-! Interpretation of the coefficient computation on an existing row,
including the support check against the actual number of input slots. -/

public section

namespace QS.ClockCurve.Curve.IntegerJet.Coeffs

open ActiveClock Packed Cert PressurePlace.DiskWeight

variable {u : Curve} {w : EndPlace u} {m d b : ℕ} {J : IntegerJet w m d}
  {X : ℕ → ℂ} {p : ℕ → Coeffs} {y : ℕ → Ser} {l : CPoly}
  (h : ∀ i < b, Fits J X (p i) (y i))
include h

theorem mon_fits {a : ℕ} (ha : a < 256^b) :
    Fits J X (mon p a b) (mono y a) := by
  have he : mono y a = ∏ i ∈ Finset.range b, y i ^ digit a i := by
    rw [mono_eq_prod y (le_max_right b a)]
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_left _ _))
    intro i _ hi
    have hh : a < 256^i := ha.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_gt (fun e => hi (Finset.mem_range.mpr e))))
    simp only [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]
  rw [he]
  suffices hh : ∀ k ≤ b, Fits J X (mon p a k) (∏ i ∈ Finset.range k, y i ^ digit a i) from
    hh _ le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero,Finset.prod_empty]
    exact Fits.one J X
  | succ k ih =>
    intro hk
    specialize ih (by omega)
    rw [mon,Finset.prod_range_succ]
    split
    · rename_i hz
      rw [Nat.eq_of_beq_eq_true hz,pow_zero,mul_one]
      exact ih
    · exact ih.mul ((h k hk).power _)

theorem term_fits (r : ℕ → ℕ) {a : ℤ × ℕ} (ha : a.2 < 256^b) :
    Fits J X (term p r b a) (a.1 * (J.H ^ r a.2 * mono y a.2)) := by
  have hh := ((mon_fits h ha).byConst (num X a.1)).shift (r a.2)
  rw [map_intCast,mul_left_comm] at hh
  exact hh

theorem row_fits (r : ℕ → ℕ) (hl : within b l = true) :
    Fits J X (row p r b l) (series J.H r y l) := by
  have ht (a : ℤ × ℕ) (ha : a ∈ l) := term_fits h r (a := a)
    (by simpa only [Nat.blt_eq] using List.all_eq_true.mp hl a ha)
  constructor
  · induction l with
    | nil =>
      rw [series,List.map_nil,List.sum_nil]
      exact (zero_fits J X).good
    | cons a l ih =>
      rw [series,List.map_cons,List.sum_cons]
      exact (ht a List.mem_cons_self).good.add
        (ih (Bool.and_eq_true_iff.mp hl).2 fun t h' => ht t (List.mem_cons_of_mem _ h'))
  intro j hj ho
  rw [row,collect_val ho,List.map_map]
  have ok : ∀ a ∈ l, (term p r b a j).ok = true := by
    simpa only [row,collect,List.all_map,List.all_eq_true,Function.comp_apply] using ho
  clear ho
  induction l with
  | nil =>
    rw [series,List.map_nil,List.sum_nil,List.map_nil,List.sum_nil,J.high (Higher.zero _ _)]
  | cons a l ih =>
    rw [series,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,J.add,Function.comp_apply,
      (ht a List.mem_cons_self).get j hj (ok a List.mem_cons_self)]
    exact congrArg (_ + ·) (ih (Bool.and_eq_true_iff.mp hl).2
      (fun t h' => ht t (List.mem_cons_of_mem _ h')) (fun t h' => ok t (List.mem_cons_of_mem _ h')))

end QS.ClockCurve.Curve.IntegerJet.Coeffs
