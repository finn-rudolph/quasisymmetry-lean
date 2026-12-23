module

public import QS.Lib.IndependentClockExclusionFinalRows
import QS.Lib.ActiveClockFieldActivity
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Orient the clock at either end, with the sign of n unrestricted.
For an active early slot, both normalized coefficients survive. We
give the two eigenvector equations, equivalent to the sine and cosine
expansions. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open Pressure TaylorField IndependentClock ActiveClock LaurentSeries

noncomputable section

variable (u : Site)

def clock (reverse : Bool) := if reverse then (signedClock u.d u.s)⁻¹ else signedClock u.d u.s
def orientation (reverse : Bool) := if reverse then -Complex.I else Complex.I

theorem j_ne (r : Bool) : orientation r ≠ 0 := by
  cases r <;> simp [orientation,Complex.I_ne_zero]

theorem j_sq (r : Bool) : orientation r ^ 2 = -1 := by
  cases r <;> simp [orientation,Complex.I_sq]

theorem clock_ne (r : Bool) : u.clock r ≠ 0 := by
  cases r <;> simp [clock,signed_ne]

theorem clock_D (r : Bool) :
    derivative ℂ (u.clock r) = c (orientation r*u.N)*u.clock r := by
  cases r
  · exact signed_D _ _
  have hh := signed_ne u.d u.s
  simp only [clock,orientation,ite_true,N,derivative_inv hh,signed_D,neg_mul,map_neg,c]
  field_simp

/-- A is the growing coefficient and B is the opposite one. -/
structure Polar (r : Bool) (m : ℕ) (A B : ℂ) : Prop where
  growing : u.a m m - c (orientation r)*u.b m m = c (2*orientation r*u.N^m*A) * (u.clock r)⁻¹ ^ m
  opposite : u.a m m + c (orientation r)*u.b m m = c (2*orientation r*u.N^m*B) * u.clock r ^ m
  pos : A ≠ 0
  neg : B ≠ 0

theorem polar (r : Bool) {m : ℕ} (hm : m = 1 ∨ m = 2) (ha : u.present m m) :
    ∃ A B, u.Polar r m A B := by
  have h₄ : m ≤ 4 := by omega
  have hs : TransportPairs.slot m m := by
    rcases hm with rfl|rfl <;> unfold TransportPairs.slot <;> decide
  obtain ⟨z,hp,hn⟩ := signed_pair u.data.regular u.data.center h₄ hs
  have hz : z ≠ 0 := by
    intro he
    rw [he,map_zero,zero_mul] at hp
    exact active_eigen_ne u.data.regular u.data.center h₄ hs ha hp
  have hc := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hz
  have hu := mul_ne_zero (mul_ne_zero two_ne_zero (j_ne r)) (pow_ne_zero m u.N_ne)
  cases r
  · refine ⟨_,_,?_,?_,div_ne_zero hc hu,div_ne_zero hz hu⟩
    · rw [mul_div_cancel₀ _ hu]; exact hn
    · rw [mul_div_cancel₀ _ hu]; exact hp
  · refine ⟨_,_,?_,?_,div_ne_zero hz hu,div_ne_zero hc hu⟩
    · rw [mul_div_cancel₀ _ hu]
      simp only [clock,orientation,ite_true,inv_inv,map_neg]
      convert hp using 1
      unfold a b c
      ring
    · rw [mul_div_cancel₀ _ hu]
      simp only [clock,orientation,ite_true,map_neg]
      convert hn using 1
      unfold a b c
      ring

end
end QS.ClockExclusion.Site
