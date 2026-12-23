module

public import QS.Lib.IndependentClockExclusionJetSymbol
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Lift the variation rule to rows, using the same signed degree
for both k and its inverse. Lower terms have zero variation. -/

@[expose] public section

namespace QS.ClockExclusion.Parameter

open Cert Edge PressurePlace.Face ActiveClock MomentField

noncomputable section

def pureTerm (m : ℕ) := (List.range 6).all fun i => decide (digit m (19+i) = 0)
def pureRow (p : CPoly) := splitBy pureTerm p
def modeRow (p : CPoly) := rest pureTerm p
def peak (d : ℤ) (p : CPoly) := top point.w point.w d d p

variable {u : Site} {t : Parameter u} {s : ℚ} {y : ℕ → DualNumber Ser}

def All (t : Parameter u) (s : ℚ) (y : ℕ → DualNumber Ser) :=
  ∀ i, i < 19 ∨ 25 ≤ i → t.Symbol s (u.jets i * t.z ^ (point.w i)) (y i)

theorem pure_digit {m i : ℕ} (hp : pureTerm m = true) (hi : ¬(i < 19 ∨ 25 ≤ i)) :
    digit m i = 0 := by
  simp only [pureTerm,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  simpa only [Nat.add_sub_of_le (show 19 ≤ i by omega)] using hp (i-19) (by omega)

theorem All.monomial (h : t.All s y) (hs : t.Step s) (m : ℕ) (hp : pureTerm m = true) :
    t.Symbol s (mono u.jets m * t.z ^ (deg point.w m)) (mono y m) := by
  have aux (n : ℕ) :
      t.Symbol s ((∏ i ∈ Finset.range n, u.jets i ^ digit m i)*t.z^(degN point.w m n))
        (∏ i ∈ Finset.range n, y i ^ digit m i) := by
    induction n with
    | zero => simpa [degN] using Symbol.one t s
    | succ n ih =>
      have ht : t.Symbol s ((u.jets n*t.z^point.w n)^digit m n) (y n ^ digit m n) := by
        by_cases he : n < 19 ∨ 25 ≤ n
        · exact (h n he).pow hs _
        rw [pure_digit hp he,pow_zero,pow_zero]
        exact Symbol.one t s
      rw [Finset.prod_range_succ,Finset.prod_range_succ,degN,zpow_add₀ t.nz,
        zpow_mul,zpow_natCast]
      convert ih.mul ht hs using 1
      ring
  have hf (i : ℕ) (hi : 19 ≤ i) : point.w i = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> omega
  rw [mono_eq_prod _ (le_max_left m 19),mono_eq_prod _ (le_max_left m 19),
    ← Weight.deg_large _ hf m (max m 19) (le_max_right m 19)]
  exact aux _

theorem All.row (h : t.All s y) (hs : t.Step s) (p : CPoly) {d : ℤ}
    (hg : good point.w point.w d d p = true) :
    t.Symbol s (eval u.jets (pureRow p) * t.z^d) (eval y (peak d (pureRow p))) := by
  induction p with
  | nil => simpa [pureRow,peak,splitBy,top,eval_nil] using Symbol.zero t s
  | cons e p ih =>
    have ht : (deg point.w e.2 ≤ d ∧ deg point.w e.2 ≤ d) ∧ good point.w point.w d d p = true :=
      by simpa [good] using hg
    have hh := ih ht.2
    by_cases hp : pureTerm e.2 = true
    · rw [show pureRow (e::p) = e::pureRow p by simp [pureRow,splitBy,hp],eval_cons,add_mul]
      have he := (Symbol.integer t s e.1).mul (h.monomial hs e.2 hp) hs
      rcases ht.1.1.eq_or_lt with hl|hl
      · rw [hl] at he
        rw [show peak d (e::pureRow p) = e::peak d (pureRow p) by simp [peak,top,hl],
          eval_cons,mul_assoc (e.1:Ser)]
        exact he.add hh
      rw [show peak d (e::pureRow p) = peak d (pureRow p) by simp [peak,top,hl.ne]]
      have hz := he.raise hs (n := (d-deg point.w e.2).toNat) (by omega)
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),mul_assoc,mul_assoc,← zpow_add₀ t.nz,
        add_sub_cancel,← mul_assoc (e.1:Ser)] at hz
      simpa only [zero_add] using hz.add hh
    rw [show pureRow (e::p) = pureRow p by simp [pureRow,splitBy,hp]]
    exact hh

end
end QS.ClockExclusion.Parameter
