module

public import QS.Lib.IndependentClockExpansionOperators
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! A common lower Laurent bound for the finitely many log coefficients
of one H degree, and the convolution with a regular Laurent series. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open TaylorField HahnSeries PowerSeries

noncomputable section

variable {M : Type} [Field M]

def start (q : ℤ) (x : PowerSeries M) : LaurentSeries M :=
  single q 1 * ofPowerSeries ℤ M x

theorem read_start (q : ℤ) (x : PowerSeries M) (m : ℕ) :
    (start q x).coeff (q + m) = PowerSeries.coeff m x := by
  rw [start,coeff_single_mul,one_mul,add_sub_cancel_left,ofPowerSeries_apply_coeff]

theorem low_start {q n : ℤ} (x : PowerSeries M) (hn : n < q) :
    (start q x).coeff n = 0 := by
  rw [start,coeff_single_mul,one_mul]
  change ((x : LaurentSeries M).coeff _) = _
  rw [PowerSeries.coeff_coe,ite_eq_left (sub_neg.mpr hn)]

theorem exists_start (x : LaurentSeries M) {q : ℤ} (h : q ≤ x.order) :
    ∃ a : PowerSeries M, start q a = x := by
  refine ⟨X^(x.order-q).toNat*x.powerSeriesPart,?_⟩
  rw [start,map_mul,ofPowerSeries_X_pow,← mul_assoc,single_mul_single,one_mul,
    Int.toNat_of_nonneg (sub_nonneg.mpr h),add_sub_cancel,
    LaurentSeries.single_order_mul_powerSeriesPart]

theorem common (x : Logs M) :
    ∃ q : ℤ, ∀ i, ∃ a : PowerSeries M, start q a = x.coeff i := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.range (x.natDegree+1))
    (fun i => (x.coeff i).order) ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨(x.coeff k).order,fun i => ?_⟩
  by_cases hi : i < x.natDegree+1
  · exact exists_start _ (hk _ (Finset.mem_range.mpr hi))
  exact ⟨0,by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show x.natDegree < i by omega)];simp [start]⟩

theorem read_clock (b : ℕ) (x : LaurentSeries M) (n : ℤ) :
    (clockD b x).coeff n = n/(b:M)*x.coeff n := by
  rw [clockD,HahnSeries.C_apply,coeff_single_zero_mul,coeff_euler,zsmul_eq_mul]
  ring

theorem delta_at (b : ℕ) (x : Logs M) (i : ℕ) :
    (delta b x).coeff i = clockD b (x.coeff i) + x.coeff (i+1)*(i+1:LaurentSeries M) := by
  rw [delta,Polynomial.coeff_add,read_polyD (clock_rule _),Polynomial.coeff_derivative]

theorem scalar_at (a : M) (x : LaurentSeries M) (n : ℤ) :
    (HahnSeries.C a * x).coeff n = a*x.coeff n := by rw [HahnSeries.C_apply,coeff_single_zero_mul]

theorem delta_read (b : ℕ) (x : Logs M) (i : ℕ) (n : ℤ) :
    ((delta b x).coeff i).coeff n = n/(b:M)*(x.coeff i).coeff n +
      ((i:M)+1)*(x.coeff (i+1)).coeff n := by
  rw [delta_at,HahnSeries.coeff_add,read_clock,mul_comm (x.coeff _),← scalar_at ((i:M)+1),
    map_add HahnSeries.C,map_natCast,map_one]

end
end QS.ClockExclusion.Expansion
