module

public import QS.Proofs.PlaceSpinLiftSpinHigh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The resonant Riccati step at r = −1. Write a = jn, H = L+a,
T = zY, W = (x−a)/z. Then
a(E−1)W = zW² + H(EW+W) − n²z³ + 2nT.
Its residue fixes W₀, and its linear coefficient kills W₁. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y z w : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t a n : ℂ}

private theorem first_high (l : AtZero v z) (hj : j^2 = -1)
    (hn : n ≠ 0) {H T : F} (hH : High v z H)
    (hT : High v z (T - algebraMap ℂ F t))
    (hw : High v z (z*w))
    (he : algebraMap ℂ F (j*n)*(E h z w-w) =
      z*w^2+H*(E h z w+w) - (algebraMap ℂ F n)^2*z^3+2*algebraMap ℂ F n*T) :
    High v z (w - algebraMap ℂ F (2*j*t)) := by
  let c := algebraMap ℂ F
  have ha := l.place.const_eq (mul_ne_zero (show j ≠ 0 by intro h; rw [h] at hj; norm_num at hj) hn)
  have hew := E_le h l.place l.nz l.sz w
  have hsmall {b : F} (hb : High v z b) : v b < 1 := by
    by_contra! h
    exact (not_le_of_gt (lt_trans hb l.sz)) (one_le_pow₀ h)
  have hr : v w ≤ 1 := by
    by_contra! hw1
    have hw1₁ : v (z*w^2) < v w := by
      rw [sq,←mul_assoc,map_mul]; exact mul_lt_of_lt_one_left (zero_lt_one.trans hw1) (hsmall hw)
    have hw1₂ : v (H*(E h z w+w)) < v w := by
      rw [map_mul]
      exact (mul_le_mul_right (v.map_add_le hew le_rfl) _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_one.trans hw1) (hsmall hH))
    have hw1₃ := (reg_mul (reg_pow (l.place.const_le n) 2) (reg_pow l.sz.le 3)).trans_lt hw1
    have ht := (show HasLimit v T t from hsmall hT).reg l.place
    have hw1₄ := (reg_mul (reg_mul (l.place.num 2) (l.place.const_le n)) ht).trans_lt hw1
    have hv := v.map_add_lt (v.map_sub_lt (v.map_add_lt hw1₁ hw1₂) hw1₃) hw1₄
    rw [← he,map_mul,ha,one_mul,l.size _ (l.sz.trans hw1)] at hv
    exact lt_irrefl _ hv
  have hs : High v z (z*w^2+H*(E h z w+w) - (c n)^2*z^3+2*c n*(T-c t)) := by
    refine High.add ?_ (hT.mul (reg_mul (l.place.num 2) (l.place.const_le n)))
    rw [sub_eq_add_neg]
    refine High.add (High.add ?_ ?_) ?_
    · rw [mul_comm]; exact l.high.mul (reg_pow hr _)
    · rw [mul_comm]; exact hH.mul (v.map_add_le (hew.trans hr) hr)
    · rw [← neg_mul,pow_succ z 2,← mul_assoc]
      exact l.high.mul (reg_mul (by rw [v.map_neg]; exact reg_pow (l.place.const_le n) 2)
        (reg_pow l.sz.le 2))
  have hs' : High v z (c (j*n)*(E h z (w-c (2*j*t)) - (w-c (2*j*t)))) := by
    convert hs using 1
    rw [E_sub,E_const,sub_zero,show ∀ b : F, E h z w-(w-b) = E h z w-w+b by intro; ring,
      mul_add,he]
    have hi : c j^2 = -1 := by rw [←map_pow,hj,map_neg,map_one]
    simp only [map_mul,map_ofNat]
    linear_combination 2*c n*c t*hi
  unfold High at hs'
  rw [map_mul,ha,one_mul] at hs'
  rcases le_or_gt (v (w-c (2*j*t))) (v z) with hb | hb
  · exact l.high.mono hb
  rw [l.size h hb] at hs'
  exact hs'

namespace Data

variable (l : Data h v x p Y e j t .full)
include l

theorem divided (hw : k⁻¹*w = x - algebraMap ℂ F (j*e 2)) :
    algebraMap ℂ F (j*e 2)*(E h k⁻¹ w-w) =
      k⁻¹*w^2+((p-x)+algebraMap ℂ F (j*e 2))*(E h k⁻¹ w+w) -
      (algebraMap ℂ F (e 2))^2*k⁻¹^3+2*algebraMap ℂ F (e 2)*(k⁻¹*Y) := by
  let c := algebraMap ℂ F
  have hi : c (j*e 2)^2 = -c (e 2)^2 := by rw [←map_pow,mul_pow,l.hj,neg_one_mul,map_neg,map_pow]
  have hz : E h k⁻¹ k⁻¹ = k⁻¹ := by
    have hd := (h.euler l.rows.place l.zero.nz ((ord_pos l.zero.nz).mpr l.zero.sz).ne' l.zero.nz).1
    rw [E,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ hd]
  have hx : x = c (j*e 2)+k⁻¹*w := by rw [hw]; ring
  have he : E h k⁻¹ x = k⁻¹*w + k⁻¹*E h k⁻¹ w := by
    rw [hx,E_add,E_const,E_mul,hz,zero_add]
  have hu := l.equation
  rw [he,show x^2 = (c (j*e 2)+k⁻¹*w)^2 by rw [←hx]] at hu
  apply mul_left_cancel₀ l.zero.nz
  linear_combination hu + hi

theorem high_div (hw : k⁻¹*w = x - algebraMap ℂ F (j*e 2)) :
    High v k⁻¹ (w-algebraMap ℂ F (2*j*t)) := by
  obtain ⟨hx,hh,ht⟩ := l.high
  rw [Case.speed,mul_neg_one,map_neg,sub_neg_eq_add] at hh
  rw [←hw] at hx
  exact first_high l.zero l.hj l.rows.motion.nn hh ht hx (l.divided hw)

end Data
end
end QS.PressurePlace.LiftJet.Spin
