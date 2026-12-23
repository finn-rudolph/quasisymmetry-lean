module

public import QS.Lib.IndependentClockExpansionSolve
import Mathlib.Tactic.Ring

/-! The diagonal action in H and t, including ordinary logarithmic
differentiation. Constants and the two parameters have their exact
differential equations. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open TaylorField PowerSeries

noncomputable section

variable {M : Type} [Field M]

def number (c : M) : Logs M := Polynomial.C (HahnSeries.C c)
def embed (x : LaurentSeries M) : World M := C (Polynomial.C x)

theorem weight_read (e : ℕ) (x : World M) (i : ℕ) :
    coeff i (weight e x) = number ((i:M)/e) * coeff i x := by
  rw [weight,mul_assoc,coeff_C_mul]
  cases i with
  | zero => simp [number]
  | succ i =>
    rw [← pow_one (X : World M), coeff_X_pow_mul, coeff_derivative]
    simp only [number,div_eq_mul_inv,map_mul,Nat.cast_succ,map_add,map_natCast,map_one]
    ring

theorem weight_sub (e : ℕ) (x y : World M) :
    weight e (x-y) = weight e x-weight e y := by rw [weight,map_sub,mul_sub];rfl

theorem weight_dvd (e : ℕ) (x : World M) : X ∣ weight e x := by
  unfold weight
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem weight_bound (e n : ℕ) {x : World M} (h : X^n ∣ x) : X^n ∣ weight e x := by
  rw [X_pow_dvd_iff] at *
  intro i hi
  rw [weight_read,h _ hi,mul_zero]

theorem delta_C (b : ℕ) (x : LaurentSeries M) :
    delta b (Polynomial.C x) = Polynomial.C (clockD b x) := by
  ext i : 2
  rw [delta_at,Polynomial.coeff_C,Polynomial.coeff_C,Polynomial.coeff_C,
    ite_eq_right (Nat.succ_ne_zero i),zero_mul,add_zero]
  split
  · rfl
  exact (clock_rule (M:=M) b).zero

theorem constant_motion (e b : ℕ) (A : World M) (v : Logs M) :
    motion e b A (C v) = C (delta b v) := by
  rw [motion,weight,PowerSeries.derivative_C,mul_zero,mul_zero,add_zero]
  ext i : 1
  rw [read_psD,coeff_C,coeff_C]
  split
  · rfl
  exact (delta_rule (M:=M) b).zero

theorem scalar_motion (e b : ℕ) (A : World M) (c : M) :
    motion e b A (embed (HahnSeries.C c)) = 0 := by
  have hh : clockD b (HahnSeries.C c) = 0 := by
    ext i
    rw [read_clock,HahnSeries.C_apply,HahnSeries.coeff_single,HahnSeries.coeff_zero]
    split <;> simp_all
  rw [embed,constant_motion,delta_C,hh,map_zero,map_zero]

variable [CharZero M]

theorem tick_motion (e b : ℕ) (hb : 0 < b) (A : World M) :
    motion e b A (embed (HahnSeries.single (b:ℤ) 1)) =
      embed (HahnSeries.single (b:ℤ) 1) := by
  have hh : clockD b (HahnSeries.single (b:ℤ) (1:M)) = HahnSeries.single (b:ℤ) 1 := by
    ext i
    rw [read_clock,HahnSeries.coeff_single]
    split
    · subst i
      rw [Int.cast_natCast,div_self (Nat.cast_ne_zero.mpr hb.ne'),one_mul]
    rw [mul_zero]
  rw [embed,constant_motion,delta_C,hh]

theorem param_motion (e b : ℕ) (he : 0 < e) (A : World M) :
    motion e b A (X^e) = A*X^e := by
  have h₀ : psD (delta b) (X^e:World M) = 0 := by
    ext i : 1
    rw [read_psD,coeff_X_pow,map_zero]
    split
    · exact (delta_rule (M:=M) b).one
    exact (delta_rule (M:=M) b).zero
  have h₁ : weight e (X^e:World M) = X^e := by
    ext i : 1
    rw [weight_read,coeff_X_pow]
    split
    · subst i
      rw [number,div_self (Nat.cast_ne_zero.mpr he.ne'),map_one,map_one,one_mul]
    rw [mul_zero]
  rw [motion,h₀,h₁,zero_add]

end
end QS.ClockExclusion.Expansion
