module

public import QS.Lib.IndependentClockExpansionLaurent
import QS.Lib.IndependentClockExclusionLogLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Solve the coefficient equation over Laurent series with polynomial
logs. At each H degree we use a single lower bound q for every log level.
LogLift solves for log derivatives at zero, so we divide by i! here. -/

public section

namespace QS.ClockExclusion.Expansion

open HahnSeries

variable {M : Type} [Field M] [CharZero M]

theorem solve (b : ℕ) (hb : 0 < b) (A : PowerSeries M) (w : Logs M) :
    ∃ x : Logs M, delta b x + Polynomial.C (ofPowerSeries ℤ M A) * x = w := by
  obtain ⟨q,hq⟩ := common w
  choose v hv using hq
  let d := w.natDegree+1
  let rhs := fun m i : ℕ => (i.factorial:M) * PowerSeries.coeff m (v i)
  have cut (m : ℕ) : LogLift.Cut d (rhs m) := by
    intro i hi
    have hh := congrArg (fun y : LaurentSeries M => y.coeff (q + m)) (hv i)
    rw [read_start,Polynomial.coeff_eq_zero_of_natDegree_lt hi,HahnSeries.coeff_zero] at hh
    unfold rhs
    rw [hh,mul_zero]
  let a := fun k => PowerSeries.coeff k A
  obtain ⟨y,hy,hy'⟩ := LogLift.lattice ((q:M)/b) 1 (a 0) b
    (Nat.cast_ne_zero.mpr hb.ne') a rhs d cut
  let s (i : ℕ) := PowerSeries.mk (fun m => y m i/(i.factorial:M))
  let p := fun i => start q (s i)
  have hp (i : ℕ) (hi : d+1 ≤ i) : p i = 0 := by
    have hs : s i = 0 := by
      ext k
      rw [show s i = PowerSeries.mk _ from rfl,PowerSeries.coeff_mk,hy k i hi,zero_div,map_zero]
    simp [p,hs,start]
  let x := poly p (d+1)
  have hx (i : ℕ) : x.coeff i = start q (s i) := read_poly p _ hp _
  refine ⟨x,?_⟩
  ext i n
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,HahnSeries.coeff_add,delta_read,hx,hx,← hv i,
    show ofPowerSeries ℤ M A * start q (s i) = start q (s i*A) by
      unfold start; rw [map_mul]; ring]
  rcases lt_or_ge n q with hn|hn
  · simp only [low_start _ hn,mul_zero,add_zero]
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n = q + m :=
    ⟨(n-q).toNat,by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hn),add_sub_cancel]⟩
  have ht := hy' m i
  have hi : (i.factorial:M) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hi' : (i:M)+1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  rw [hm,read_start,read_start,read_start,read_start,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Nat.sub_self]
  simp only [s,PowerSeries.coeff_mk,Int.cast_add,Int.cast_natCast,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  rw [show (∑ k ∈ Finset.range m, y k i/(i.factorial:M)*PowerSeries.coeff (m-k) A) =
      (∑ k ∈ Finset.range m, a (m-k)*y k i)/(i.factorial:M) by
    rw [Finset.sum_div];exact Finset.sum_congr rfl fun k _ => by unfold a; ring]
  change _ = PowerSeries.coeff m (v i)
  rw [← mul_div_cancel_left₀ (PowerSeries.coeff m (v i)) hi]
  change _ = rhs m i / (i.factorial:M)
  rw [← ht]
  unfold a
  field_simp
  ring

end QS.ClockExclusion.Expansion
