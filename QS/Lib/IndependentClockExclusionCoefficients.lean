module

public import QS.Lib.IndependentClockExclusionTripleCanon
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-! Finite coefficient arithmetic for the ordinary fast branch.
For each requested power only the contributing coefficients are
computed. No symbolic division or algebraic choice of initial clock. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open ActiveClock Packed PowerSeries Cert

noncomputable section

abbrev Seq := ℕ → Packed
def empty := raw []
def fixed (p : Packed) : Seq := fun j => if j = 0 then p else empty
def int (n : ℤ) := fixed (Packed.const n)
def add (f g : Seq) : Seq := fun j => plus (f j) (g j)
def timesAt (f g : Seq) (j i : ℕ) := times (f i) (g (j-i))
def mul (f g : Seq) : Seq := fun j => collect ((List.range (j+1)).map (timesAt f g j))
def pow (f : Seq) : ℕ → Seq
  | 0 => int 1
  | 1 => f
  | n+2 => mul (pow f (n+1)) f
def shift (f : Seq) (n : ℕ) : Seq := fun j => if n ≤ j then f (j-n) else empty
def scale (f : Seq) (n : ℕ) : Seq := fun j =>
  if n = j then empty else times (Packed.const ((n:ℤ)-j)) (f j)

variable {K : Type*} [Field K] {y : ℕ → K} {a b : K⟦X⟧} {f g : Seq}

def Represents (y : ℕ → K) (f : Seq) (a : K⟦X⟧) := ∀ j, Gives y (f j) (coeff j a)

theorem zero_val (y : ℕ → K) : Gives y empty 0 := fun _ => eval_nil y

theorem fixed_val {p : Packed} {r : K} (h : Gives y p r) :
    Represents y (fixed p) (C r) := by
  intro j
  rw [coeff_C]
  unfold fixed
  split
  · exact h
  exact zero_val _

theorem integer (y : ℕ → K) (n : ℤ) : Represents y (int n) n := by
  simpa only [map_intCast,int] using fixed_val (num y n)

theorem Represents.add (h : Represents y f a) (k : Represents y g b) :
    Represents y (add f g) (a+b) := by
  intro j
  rw [map_add]
  exact (h j).add (k j)

theorem Represents.mul (h : Represents y f a) (k : Represents y g b) :
    Represents y (mul f g) (a*b) := by
  intro n he
  have he' : (collect ((List.range (n+1)).map (timesAt f g n))).ok = true := he
  rw [Series.mul,collect_val he',List.map_map,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b)]
  rw [← List.sum_toFinset _ (show (List.range (n+1)).Nodup from List.nodup_range),List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i hi
  exact (h i).mul (k (n-i)) (List.all_eq_true.mp he' _ (List.mem_map.mpr ⟨i,by simpa using hi,rfl⟩))

theorem Represents.pow (h : Represents y f a) (j : ℕ) :
    Represents y (pow f j) (a^j) := by
  induction j with
  | zero => simpa only [Series.pow,pow_zero,Int.cast_one] using integer y 1
  | succ j ih =>
    cases j
    · simpa only [Series.pow,Nat.zero_add,pow_one] using h
    rw [Series.pow,pow_succ]
    exact ih.mul h

theorem Represents.shift (h : Represents y f a) (n : ℕ) :
    Represents y (shift f n) (a*X^n) := by
  intro j
  rw [coeff_mul_X_pow']
  unfold Series.shift
  split
  · exact h _
  exact zero_val _

theorem Represents.scale (h : Represents y f a) (n : ℕ) :
    Represents y (scale f n) ((n:K⟦X⟧)*a-PowerSeries.derivative a*X) := by
  intro j
  have he : coeff j (PowerSeries.derivative a*X) = coeff j a*j := by
    cases j with
    | zero => simp
    | succ j => rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ]
  rw [map_sub,he,coeff_natCast_mul]
  unfold Series.scale
  split
  next hj =>
    subst j
    rw [mul_comm,sub_self]
    exact zero_val _
  convert (num y ((n:ℤ)-j)).mul (h j) using 1
  push_cast
  ring

end
end QS.ClockExclusion.Series
