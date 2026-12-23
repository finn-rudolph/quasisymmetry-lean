module

public import QS.Lib.IndependentClockExpansionMotion
import Mathlib.Tactic.Ring

/-! Read Z, t and log coefficients of the output series. Logs are
recorded as derivatives at zero, as in the five comparisons. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open PowerSeries

noncomputable section

variable {M : Type} [Field M]

/-- At Z^(i/e) t^(n/b), the kth log derivative. -/
def entry (x : World M) (i : ℕ) (n : ℤ) (k : ℕ) : M :=
  k.factorial * ((coeff i x).coeff k).coeff n

theorem entry_add (x y : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (x+y) i n k = entry x i n k + entry y i n k := by
  simp only [entry,map_add,Polynomial.coeff_add,HahnSeries.coeff_add,mul_add]

theorem entry_scale (c : M) (x : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (C (number c)*x) i n k = c * entry x i n k := by
  rw [entry,coeff_C_mul,number,Polynomial.coeff_C_mul,scalar_at,entry]
  ring

theorem support (x : World M) (i : ℕ) :
    ∃ (q : ℤ) (d : ℕ), ∀ (n : ℤ) (k : ℕ), n < q ∨ d ≤ k → entry x i n k = 0 := by
  obtain ⟨q,hq⟩ := common (coeff i x)
  refine ⟨q,(coeff i x).natDegree+1,fun n k h => ?_⟩
  rcases h with hn|hk
  · obtain ⟨y,hy⟩ := hq k
    rw [entry,← hy,low_start _ hn,mul_zero]
  · rw [entry,Polynomial.coeff_eq_zero_of_natDegree_lt hk,HahnSeries.coeff_zero,mul_zero]

theorem entry_weight (e : ℕ) (x : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (weight e x) i n k = i/(e:M)*entry x i n k := by
  rw [entry,weight_read,number,Polynomial.coeff_C_mul,scalar_at,entry]
  ring

theorem entry_time (b : ℕ) (x : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (psD (delta b) x) i n k = n/(b:M)*entry x i n k + entry x i n (k+1) := by
  rw [entry,read_psD,delta_read,entry,entry,Nat.factorial_succ]
  push_cast
  ring

/-- Isolate the diagonal and retain the full convolution error. Once
the speed is known to have the requisite support, the final term can
be evaluated from lower coefficients. -/
theorem entry_motion (e b : ℕ) (R : M) (A x : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (motion e b (A-1) x) i n k =
      (n/(b:M)+(R-1)*(i/(e:M)))*entry x i n k + entry x i n (k+1) +
        entry ((A-C (number R))*weight e x) i n k := by
  rw [motion,show (A-1)*weight e x = C (number (R-1))*weight e x +
      (A-C (number R))*weight e x by
        unfold number; rw [map_sub,map_one,map_sub,map_one,map_sub,map_one]; ring,
    entry_add,entry_add,entry_time,entry_scale,entry_weight]
  ring

end
end QS.ClockExclusion.Expansion
