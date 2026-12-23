module

public import QS.Lib.ClockMixedPoleArithmetic
import QS.Lib.ClockCurveExclusionLiftCheck
import Mathlib.Tactic.Ring

/-! Read any of the weight-checked rows at arbitrary order. Each missing unit of monomial weight
contributes the entire polynomial for 1/k. Neither truncation nor reduction of the input rows
occurs here. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock Slice Cert RowLift

noncomputable section

def row (d : ℤ) (h : Polynomial ℂ) (p : ℕ → Polynomial ℂ) (l : CPoly) : Polynomial ℂ :=
  (l.map fun t => (t.1 : Polynomial ℂ) * (∏ i ∈ Finset.range 39, p i ^ digit t.2 i) *
    h ^ (d - degree t.2 39).toNat).sum

variable {u : Curve} {w : EndPlace u} {m : ℕ}
  {p : ℕ → Polynomial ℂ} {y : ℕ → Ser} {h : Polynomial ℂ}

theorem weight_mono (hp : ∀ i < 39, Fits w m (scale u (weight i) (y i)) (p i))
    {a : ℕ} (ha : a < 256^39) :
    Fits w m (scale u (degree a 39) (mono y a)) (∏ i ∈ Finset.range 39, p i ^ digit a i) := by
  rw [mono_short y ha]
  suffices hh : ∀ j ≤ 39, Fits w m (scale u (degree a j)
      (∏ i ∈ Finset.range j, y i ^ digit a i)) (∏ i ∈ Finset.range j, p i ^ digit a i) from hh 39 le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Finset.range_zero,Finset.prod_empty,degree,scale,neg_zero,zpow_zero,mul_one]
      using Fits.one w m
  | succ j ih =>
    intro hj
    rw [degree,Finset.prod_range_succ,Slice.product,scale_pow,Finset.prod_range_succ]
    exact (ih (by omega)).mul ((hp j (by omega)).pow _)

theorem weight_row (hp : ∀ i < 39, Fits w m (scale u (weight i) (y i)) (p i))
    (hk : Fits w m u.k⁻¹ h) {d : ℤ} {l : CPoly} (hl : l.all (guard d) = true) :
    Fits w m (scale u d (eval y l)) (row d h p l) := by
  induction l with
  | nil =>
    rw [eval_nil,scale,zero_mul]
    exact Fits.zero _ _
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ha
    have hm := weight_mono hp (a := a.2) (by simpa only [Nat.blt_eq] using h₁)
    have hd := of_decide_eq_true h₂
    have he := ((Fits.num w m a.1).mul hm).mul (hk.pow (d-degree a.2 39).toNat)
    rw [map_intCast,map_intCast] at he
    rw [eval_cons,scale,add_mul,row,List.map_cons,List.sum_cons]
    refine Fits.add ?_ (ih hb)
    convert he using 1
    rw [scale,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hd),inv_zpow,← zpow_neg,
      mul_assoc,mul_assoc,mul_assoc,← zpow_add₀ u.nk,show -degree a.2 39 + -(d - degree a.2 39) = -d by ring]

theorem packed (hp : ∀ i < 39, Fits w m (scale u (weight i) (y i)) (p i))
    (hk : Fits w m u.k⁻¹ h) (he : Reduced y) :
    Polynomial.X^(m+1) ∣ row 2 h p jet_Q2_0 ∧
    Polynomial.X^(m+1) ∣ row 3 h p jet_C_0 ∧
    Polynomial.X^(m+1) ∣ row 2 h p jet_M_0 := by
  have hh {l : CPoly} {d : ℤ} (ha : l.all (guard d) = true) (hz : eval y l = 0) :
      Polynomial.X^(m+1) ∣ row d h p l := by
    have ht := weight_row hp hk ha
    rw [hz,scale,zero_mul] at ht
    exact ht.vanishes
  exact ⟨hh (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp Lift.first).1).1 he.q,
    hh (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp Lift.second).1).1 he.c,
    hh (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp Lift.third).1).1 he.m⟩

end

end QS.ClockCurve.Curve.Mixed
