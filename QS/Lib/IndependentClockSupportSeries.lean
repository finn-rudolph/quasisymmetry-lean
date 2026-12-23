module

public import QS.Lib.IndependentClockExpansionApplication
import Mathlib.Tactic.Ring

/-! Support in the two integer indices after ramification. The predicates
below can be unrestricted above a chosen Z degree. The product rule uses
only the individual Hahn supports, even when t orders tend to −∞. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion PowerSeries

noncomputable section

variable {M : Type} [Field M]

def scalar : M →+* World M := C.comp (Polynomial.C.comp HahnSeries.C)

theorem read_scalar (z : M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (scalar z) i n k = if i = 0 ∧ n = 0 ∧ k = 0 then z else 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hk : k = 0
    · subst k
      simp [entry,scalar,HahnSeries.C_apply,HahnSeries.coeff_single]
    simp [entry,scalar,Polynomial.coeff_C,hk]
  simp [entry,scalar,coeff_C,hi]

@[simp] theorem read_zero (i : ℕ) (n : ℤ) (k : ℕ) : entry (0 : World M) i n k = 0 := by
  simp [entry]

theorem read_sub (x y : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (x-y) i n k = entry x i n k - entry y i n k := by
  simp only [entry,map_sub,Polynomial.coeff_sub,HahnSeries.coeff_sub,mul_sub]

theorem read_scale (z : M) (x : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (scalar z*x) i n k = z * entry x i n k := entry_scale _ _ _ _ _

/-- Only indices with potentially nonzero log polynomials. -/
def Fits (P : ℕ → ℤ → Prop) (x : World M) :=
  ∀ ⦃i n k⦄, entry x i n k ≠ 0 → P i n

variable {P Q W : ℕ → ℤ → Prop} {x y : World M}

theorem Fits.out (h : Fits P x) {i : ℕ} {n : ℤ} (hn : ¬P i n) (k : ℕ) :
    entry x i n k = 0 := by_contra fun he => hn (h he)

theorem Fits.mono (h : Fits P x) (le : ∀ ⦃i n⦄, P i n → Q i n) : Fits Q x :=
  fun _ _ _ he => le (h he)

theorem Fits.add (h : Fits P x) (g : Fits P y) : Fits P (x+y) := by
  intro i n k he
  by_contra hn
  exact he (by rw [entry_add,h.out hn,g.out hn,add_zero])

theorem Fits.sub (h : Fits P x) (g : Fits P y) : Fits P (x-y) := by
  intro i n k he
  by_contra hn
  exact he (by rw [read_sub,h.out hn,g.out hn,sub_zero])

theorem Fits.zero : Fits P (0 : World M) := fun _ _ _ he => (he (read_zero ..)).elim

theorem Fits.neg (h : Fits P x) : Fits P (-x) := by
  simpa only [zero_sub] using Fits.zero.sub h

theorem Fits.const (h : P 0 0) (z : M) : Fits P (scalar z) := by
  intro i n k he
  rw [read_scalar] at he
  split at he
  · obtain ⟨rfl,rfl,_⟩ := ‹i = 0 ∧ n = 0 ∧ k = 0›
    exact h
  contradiction

theorem Fits.scale (h : Fits P x) (z : M) : Fits P (scalar z*x) := by
  intro i n k he
  rw [read_scale] at he
  exact h (right_ne_zero_of_mul he)

theorem Fits.unscale {z : M} (h : Fits P (scalar z*x)) (hz : z ≠ 0) : Fits P x :=
  fun i n k he => h (i := i) (n := n) (k := k) (by rw [read_scale]; exact mul_ne_zero hz he)

theorem Fits.weighted (h : Fits P x) (e : ℕ) : Fits P (weight e x) := by
  intro i n k he
  rw [entry_weight] at he
  exact h (right_ne_zero_of_mul he)

theorem Fits.time (h : Fits P x) (b : ℕ) : Fits P (psD (delta b) x) := by
  intro i n k he
  by_contra hn
  exact he (by rw [entry_time,h.out hn,h.out hn,mul_zero,add_zero])

theorem Fits.z (e : ℕ) (h : P e 0) : Fits P ((X : World M)^e) := by
  intro i n k he
  by_cases hi : i = e
  · subst i
    by_cases hn : n = 0
    · exact hn.symm ▸ h
    simp [entry,Polynomial.coeff_one] at he
    split at he <;> simp_all [HahnSeries.coeff_one]
  simp [entry,coeff_X_pow,hi] at he

theorem Fits.tick (b : ℤ) (h : P 0 b) :
    Fits P (Expansion.embed (HahnSeries.single b (1 : M))) := by
  intro i n k he
  by_cases hi : i = 0
  · subst i
    by_cases hn : n = b
    · exact hn.symm ▸ h
    by_cases hk : k = 0 <;>
      simp [entry,Expansion.embed,Polynomial.coeff_C,hk,hn] at he
  simp [entry,Expansion.embed,coeff_C,hi] at he

variable [CharZero M]

theorem Fits.product (h : Fits P x) (g : Fits Q y)
    (join : ∀ ⦃i n j m⦄, P i n → Q j m → W (i+j) (n+m)) : Fits W (x*y) := by
  intro i n k he
  by_contra hn
  apply he
  rw [entry,coeff_mul,Polynomial.finsetSum_coeff]
  apply mul_eq_zero_of_right
  simp only [Polynomial.coeff_mul,HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro d _
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Finset.mem_antidiagonal,HahnSeries.mem_support] at hl
  have hp := h (i := a.1) (n := l.1) (k := d.1)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hl.1)
  have hq := g (i := a.2) (n := l.2) (k := d.2)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hl.2.1)
  have hh := join hp hq
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp ha,hl.2.2] at hh
  exact (hn hh).elim

end
end QS.ClockExclusion.Support
