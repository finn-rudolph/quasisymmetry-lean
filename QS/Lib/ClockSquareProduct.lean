module

public import QS.Lib.ClockSquareSpin
import Mathlib.Tactic.Ring

/-! At the square the Z and clock antidiagonals force two order-one
terms. At full speed the log antidiagonal also forces two slopes.
The second derivative therefore has the factorial 2. -/

@[expose] public section

namespace QS.ClockExclusion.ClockSquare

open Site hiding scalar
open Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i j k : ℕ} {n m : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x y : World M}

variable {b e l : ℕ} {h : Bool}

theorem only_one (hx : region h b e i n) (hy : region h b e j m)
    (hi : i+j = 6*e) (hn : n+m = 2*b) : n = b ∧ m = b := by
  cases h <;> simp only [region,Bool.false_eq_true,↓reduceIte,low] at hx hy <;> omega

theorem only_edge (hx : edge h e i k) (hy : edge h e j l)
    (hi : i+j = 6*e) (hk : Square.level h ≤ k+l) :
    i = 3*e ∧ j = 3*e ∧ k = Square.order h ∧ l = Square.order h := by
  cases h <;> simp only [edge,Square.order,Square.level,Bool.false_eq_true,↓reduceIte]
    at hx hy hk ⊢ <;> omega

open PowerSeries

namespace Ray

variable [CharZero M]

/-- First reduce the Hahn convolution inside each Z and log summand.
The equal-index term is allowed to be absent from the actual support. -/
private theorem hahn (hx : Ray h b e x) (hy : Ray h b e y)
    (hi : i+j = 6*e) (k l : ℕ) :
    (((coeff i x).coeff k)*((coeff j y).coeff l)).coeff (2*b:ℤ) =
      ((coeff i x).coeff k).coeff b * ((coeff j y).coeff l).coeff b := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_single ((b:ℤ),(b:ℤ))
  · intro p hp hne
    simp only [Finset.mem_antidiagonal,HahnSeries.mem_support] at hp
    have hu := hx.1 (i := i) (n := p.1) (k := k)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hp.1)
    have hv := hy.1 (i := j) (n := p.2) (k := l)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hp.2.1)
    obtain ⟨hl,hr⟩ := only_one hu hv hi hp.2.2
    exact (hne (Prod.ext hl hr)).elim
  intro hp
  by_contra he
  apply hp
  simp only [Finset.mem_antidiagonal,HahnSeries.mem_support]
  exact ⟨left_ne_zero_of_mul he,right_ne_zero_of_mul he,by omega⟩

private theorem unique (hx : Ray h b e x) (hy : Ray h b e y)
    {r d : ℕ × ℕ} (hr : r.1+r.2 = 6*e) (hd : d.1+d.2 = k)
    (hk : Square.level h ≤ k)
    (hne : (((coeff r.1 x).coeff d.1)*((coeff r.2 y).coeff d.2)).coeff (2*b:ℤ) ≠ 0) :
    r = (3*e,3*e) ∧ d = (Square.order h,Square.order h) ∧ k = Square.level h := by
  rw [hahn hx hy hr] at hne
  have hu := hx.2 r.1 d.1
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (left_ne_zero_of_mul hne))
  have hv := hy.2 r.2 d.2
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (right_ne_zero_of_mul hne))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := only_edge hu hv hr (by omega)
  refine ⟨Prod.ext h₁ h₂,Prod.ext h₃ h₄,?_⟩
  rw [← hd,h₃,h₄]
  cases h <;> rfl

theorem read (hx : Ray h b e x) (hy : Ray h b e y) (hk : Square.level h ≤ k) :
    entry (x*y) (6*e) (2*b) k =
      if k = Square.level h then (k.factorial:M) *
        (entry x (3*e) b (Square.order h)*entry y (3*e) b (Square.order h)) else 0 := by
  rw [Expansion.entry,coeff_mul,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul,HahnSeries.coeff_sum]
  have h3 : 3*e+3*e = 6*e := by omega
  by_cases he : k = Square.level h
  · rw [ite_eq_left he]
    congr 1
    rw [Finset.sum_eq_single_of_mem (3*e,3*e)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr h3)]
    · have h₂ : Square.order h + Square.order h = k := by rw [he];cases h <;> rfl
      rw [Finset.sum_eq_single_of_mem (Square.order h,Square.order h)
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr h₂)]
      · rw [hahn hx hy h3]
        have hf : (Square.order h).factorial = 1 := by cases h <;> rfl
        simp only [Expansion.entry,hf,Nat.cast_one,one_mul]
      intro d hd hn
      by_contra hf
      exact hn (unique hx hy (r := (3*e,3*e)) (d := d) h3
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hd) hk hf).2.1
    intro r hr hn
    apply Finset.sum_eq_zero
    intro d hd
    by_contra hf
    exact hn (unique hx hy (r := r) (d := d) (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hd) hk hf).1
  rw [ite_eq_right he]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro r hr
  apply Finset.sum_eq_zero
  intro d hd
  by_contra hf
  exact he (unique hx hy (r := r) (d := d) (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hd) hk hf).2.2

end Ray

end
end QS.ClockExclusion.ClockSquare
