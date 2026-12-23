module

public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A way to retain a prescribed place in the expansion. Let D be
e times Euler differentiation, where the order group is (1/e)ℤ.
On integral elements Pᵢ = binom(D,i) has order ≥ i/e. Before taking
that graded piece we need the exact product identity below. The
variable X records i and is independent of the chosen uniformizer. -/

@[expose] public section

namespace QS.ClockExclusion.EulerLift

open PowerSeries

noncomputable section

variable {K : Type*} [Field K] (D : K → K)

def P : ℕ → K → K
  | 0, x => x
  | n+1, x => (P n (D x) - n*P n x)/((n:K)+1)

def series (x : K) : K⟦X⟧ := PowerSeries.mk (fun n => P D n x)

theorem read (x : K) (n : ℕ) : coeff n (series D x) = P D n x := coeff_mk _ _

theorem next (x : K) (n : ℕ) : coeff (n+1) (series D x) =
    (coeff n (series D (D x)) - n*coeff n (series D x))/((n:K)+1) := by
  rw [read,read,read,P]

theorem plus (h : ∀ a b, D (a+b) = D a+D b) (x y : K) :
    series D (x+y) = series D x+series D y := by
  ext n
  induction n generalizing x y with
  | zero => rw [map_add,read,read,read,P,P,P]
  | succ n ih =>
    rw [next,h,ih,ih,map_add,map_add,map_add,next,next]
    ring

def shift (x : K⟦X⟧) := (1+X)*PowerSeries.derivative x

theorem shift_read (x : K⟦X⟧) (n : ℕ) :
    coeff n (shift x) = ((n:K)+1)*coeff (n+1) x + n*coeff n x := by
  rw [shift,add_mul,one_mul,map_add,coeff_derivative]
  cases n with
  | zero => rw [coeff_zero_X_mul]; simp
  | succ n => rw [← pow_one (X : K⟦X⟧),coeff_X_pow_mul,coeff_derivative]; push_cast; ring

variable [CharZero K]

theorem shift_series (x : K) : shift (series D x) = series D (D x) := by
  ext n
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [shift_read,next,mul_div_cancel₀ _ hn,sub_add_cancel]

theorem times (ha : ∀ a b, D (a+b) = D a+D b)
    (hm : ∀ a b, D (a*b) = D a*b+a*D b) (x y : K) :
    series D (x*y) = series D x*series D y := by
  ext n
  induction n generalizing x y with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,map_mul,series,constantCoeff_mk,P]
  | succ n ih =>
    have he : shift (series D x*series D y) =
        series D (D x)*series D y+series D x*series D (D y) := by
      rw [← shift_series D x,← shift_series D y]
      unfold shift
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring
    have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [next,hm,plus D ha,map_add,ih,ih,ih,← map_add,← he,shift_read,
      add_sub_cancel_right,mul_div_cancel_left₀ _ hn]

theorem product (ha : ∀ a b, D (a+b) = D a+D b)
    (hm : ∀ a b, D (a*b) = D a*b+a*D b) (x y : K) (n : ℕ) :
    P D n (x*y) = ∑ ij ∈ Finset.antidiagonal n, P D ij.1 x*P D ij.2 y := by
  rw [← read,times D ha hm,coeff_mul]
  simp only [read]

end
end QS.ClockExclusion.EulerLift
