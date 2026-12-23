module

public import QS.Proofs.TransverseInvFalling
public import QS.Proofs.TransverseInvEnds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover component estimates from the drift equations at the two ends. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F] {o : F → ℚ}
variable {z : Jet F} {J u I : F} {θ σ : ℚ}

theorem Flow.shifted (h : Flow z) (i : I^2 = -1) :
    z.D (z.X-I*z.r) = (z.X-I*z.r)^2 + 2*I*z.r*(z.p-I*z.T) := by
  rw [h.der.sub,h.der.mul,h.der.deriv_eq_zero_of_sq_eq_neg_one i,h.dX,h.dr]
  linear_combination (2*z.r*z.T-z.r^2)*i

theorem Rates.spin_eq (h : Rates z) :
    z.T = (z.K*(z.D z.X-z.X^2)+z.r)/2 := by
  rw [h.dX]
  linear_combination ((z.r-2*z.T)/2)*h.unit

namespace PlaceData

variable (p : PlaceData z o J u θ σ)
include p

theorem reciprocal : z.r ∈ z.curve J := by
  have m := left_ne_zero_of_mul_eq_one p.flow.unit
  rw [show z.r = z.K⁻¹ from mul_left_cancel₀ m (p.flow.unit.trans (mul_inv_cancel₀ m).symm)]
  exact inv_mem p.K

theorem shift_regular (hk : 0 < o z.K) (h : θ ≤ o z.K) (i : I^2 = -1)
    (x : OrdGe o (z.K*z.X-I) (o z.K)) : OrdGe o (z.p-I*z.T) 0 := by
  have v := p.over
  have im : I ∈ z.curve J := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (i.trans p.imag.symm) with rfl|e
    · exact p.i
    rw [e]
    exact neg_mem p.i
  have k := p.flow.unit
  have s : OrdGe o (z.X-I*z.r) 0 := by
    rw [show z.X-I*z.r = (z.K*z.X-I)*z.r by linear_combination -z.X*k]
    exact (v.ge_mul x (OrdGe.of_eq (v.recip p.flow.toRates))).mono (by linarith)
  have d := p.lower (sub_mem p.X (mul_mem im p.reciprocal)) s
  have eq : z.p-I*z.T =
      ((z.D (z.X-I*z.r)-(z.X-I*z.r)^2)*z.K*(-I))/2 := by
    rw [p.flow.shifted i,add_sub_cancel_left]
    linear_combination (I^2*(z.p-I*z.T))*k + (z.p-I*z.T)*i
  rw [eq]
  have y := v.ge_sub (d.mono (by linarith : -o z.K ≤ 0-θ))
    ((v.sq0 s).mono (by linarith))
  have q := v.ge_mul y (show OrdGe o z.K (o z.K) from Or.inr le_rfl)
  rw [neg_add_cancel] at q
  exact (v.ge_div (v.mul0 q (v.ge_neg (OrdGe.of_eq (v.imaginary_order i)))) two_ne_zero).mono
    (by rw [v.numOrd 2]; norm_num)

theorem at_zero (hk : 0 < o z.K) (h : θ ≤ o z.K) (i : I^2 = -1)
    (x : OrdGe o (z.K*z.X-I) (o z.K)) : AtZero z o := by
  have v := p.over
  have m := p.shift_regular hk h i x
  have j := OrdGe.of_eq (v.imaginary_order i)
  have a : OrdGe o (z.K*z.X) 0 := by simpa using v.ge_add (x.mono hk.le) j
  have b := OrdGe.of_eq (p.speed_order hk.ne')
  have k : OrdGe o z.K (o z.K) := Or.inr le_rfl
  have q : OrdGe o (z.K*z.p) 0 := by
    simpa only [← mul_add,sub_add_cancel] using v.ge_add ((v.ge_mul k b).mono (by linarith)) a
  refine ⟨q,?_,I,i,x,m⟩
  have y := v.ge_mul k m
  have eq : z.K*z.T = (z.K*z.p - z.K*(z.p-I*z.T))*(-I) := by
    linear_combination z.K*z.T*i
  rw [eq]
  exact v.mul0 (v.ge_sub q (y.mono (by linarith))) (v.ge_neg j)

theorem fast_tilt (hk : o z.K < 0) (h : θ = -o z.K/2) (x : Higher o z.X 0)
    (t : OrdGe o z.T 0) : OrdGe o z.X (-3*o z.K/2) := by
  by_cases n : z.X = 0
  · exact Or.inl n
  have v := p.over
  have q := x.lt n
  have a : OrdGe o z.X (o z.X) := Or.inr le_rfl
  have r := OrdGe.of_eq (v.recip p.flow.toRates)
  have b := v.ge_sub (v.ge_mul (v.ge_mul (v.num 2) r) t)
    ((v.ge_pow r 2).mono (by norm_num; linarith))
  have d := v.ge_add ((v.ge_pow a 2).mono (min_le_left _ (0 + -o z.K + 0)))
    (b.mono (min_le_right ((↑(2:ℕ):ℚ) * o z.X) _))
  rw [← add_sub_assoc,← p.flow.dX] at d
  obtain ⟨m,e⟩ := p.leading p.X n q.ne'
  right
  by_contra! y
  apply d.false_of_exact m e
  norm_num
  constructor <;> linarith

theorem bounded_spin (hk : o z.K < 0) (x : OrdGe o z.X (-o z.K/2))
    (l : OrdGe o (z.p-z.X) (-o z.K/2)) : OrdGe o z.T 0 := by
  have v := p.over
  have q := l.resolve_left p.speed.1
  rw [p.speed_order hk.ne] at q
  have e := v.ge_sub ((p.lower p.X x).mono (by linarith : -o z.K ≤ -o z.K/2-θ))
    ((v.ge_pow x 2).mono (by norm_num; linarith))
  have r := OrdGe.of_eq (v.recip p.flow.toRates)
  have t := v.ge_mul (show OrdGe o z.K (o z.K) from Or.inr le_rfl) e
  rw [add_neg_cancel] at t
  rw [p.flow.toRates.spin_eq]
  exact (v.ge_div (v.ge_add t (r.mono (by linarith))) two_ne_zero).mono
    (by rw [v.numOrd 2]; norm_num)

end PlaceData

end

end QS.RankTransverse.V
