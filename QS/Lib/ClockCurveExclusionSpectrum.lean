module

public import QS.Lib.ClockCurveExclusionPlace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Coefficient comparison for the product of the two Laurent factors

Put w=r z, H=r r*, S=g(L−1). Keep the complex scale in w. The three middle harmonics of the
product force S real and H≠1. There is no need for a global real arc or a choice of argument
of r.
-/

public section

namespace QS.ClockCurve

open TaylorField LaurentSeries
open scoped ComplexConjugate

theorem Phase.middle {z : Ser} (h : Phase z) {r a b d : ℂ} (hr : r ≠ 0)
    (he : c a * (c r * z) + c b + c d * laurentConj (c r * z) = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨v, hv⟩ := h.pole
  let w := c r * z
  have hn : w ≠ 0 := mul_ne_zero ((map_ne_zero c).mpr hr) h.ne
  have hw : v.o w < 0 := by
    unfold w
    rw [v.law.mul _ _ ((map_ne_zero c).mpr hr) h.ne, v.trivial r hr, zero_add]
    exact hv
  have hw' : v.small (laurentConj w) := by
    unfold w
    rw [map_mul, h.star, conj_c, mul_comm]
    exact (v.small_inv hv).mul (v.const _)
  have hd : v.small (c d * laurentConj w) := by
    rw [mul_comm]; exact hw'.mul (v.const _)
  have ha : a = 0 := by
    have he' : c a = w⁻¹ * (-(c b + c d * laurentConj w)) := by
      rw [eq_neg_of_add_eq_zero_left (show c a * w + (c b + c d * laurentConj w) = 0
        by rw [← add_assoc]; exact he) |>.symm, mul_comm w⁻¹, mul_inv_cancel_right₀ hn _]
    apply Place.small.const_zero (v := v)
    rw [he']
    exact (v.small_inv hw).mul (v.reg.neg_mem (v.reg.add_mem (v.const _) hd.regular))
  rw [ha, map_zero, zero_mul, zero_add] at he
  have hb : b = 0 := by
    apply Place.small.const_zero (v := v)
    rw [eq_neg_of_add_eq_zero_left he]
    exact ActiveClock.Higher.neg hd v.law
  rw [hb, map_zero, zero_add] at he
  exact ⟨ha, hb, (map_eq_zero c).mp ((mul_eq_zero.mp he).resolve_right
    ((map_ne_zero laurentConj).mpr hn))⟩

private theorem expand_product {R : Type*} [CommRing R] {w z g t S T a H n : R}
    (hw : w * z = H)
    (hp : (2*g*w^2 + 4*S*w + 2*t)*(2*t*z^2 + 4*T*z + 2*g) =
      (a + 2*g*w + 2*t*z)^2 - n^4) :
    4*g*(2*(S+H*T)-a)*w + (4*g*t*(H-1)^2 + 16*S*T*H - a^2 + n^4) +
      4*t*(2*(T+H*S)-a)*z = 0 := by
  linear_combination hp - (4*g*t*(w*z+H) + 8*g*T*w + 8*t*S*z + 16*S*T - 8*g*t) * hw

theorem product_middle {z : Ser} (hz : Phase z) {r g S a n : ℂ}
    (hr : r ≠ 0) (hg : g ≠ 0) (hn : n ≠ 0) (hnr : conj n = n)
    (hp : let w := c r * z
          let t := conj g
          (2*c g*w^2 + 4*c S*w + 2*c t) *
          (2*c t*laurentConj w^2 + 4*c (conj S)*laurentConj w + 2*c g) =
            (c a + 2*c g*w + 2*c t*laurentConj w)^2 - c n^4) :
    let H := r * conj r
    conj S = S ∧ a = 2 * S * (H + 1) ∧ H ≠ 1 ∧
      n^4 = 4 * (S^2 - g * conj g) * (H - 1)^2 := by
  let H := r * conj r
  have hw : c r * z * laurentConj (c r * z) = c H := by
    rw [map_mul, conj_c, hz.star, mul_mul_mul_comm, mul_inv_cancel₀ hz.ne, mul_one, ← map_mul]
  have he := expand_product hw hp
  have hh := hz.middle (a := 4*g*(2*(S + H*conj S)-a))
    (b := 4*g*conj g*(H-1)^2 + 16*S*conj S*H - a^2 + n^4)
    (d := 4*conj g*(2*(conj S + H*S)-a)) hr (by
      simp only [map_mul c, map_sub c, map_add c, map_pow c, map_ofNat c, map_one c]
      exact he)
  obtain ⟨ha,hb,hd⟩ := hh
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by norm_num) hg))
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (by norm_num) ((map_ne_zero (starRingEnd ℂ)).mpr hg)))
  have hh1 : H ≠ 1 := by
    intro h
    rw [h] at h1 hb
    have hq : n ^ 4 = 4 * (S - conj S)^2 := by
      rw [← h1] at hb
      linear_combination hb
    have he' : n = (n.re : ℂ) := by
      apply Complex.ext
      · simp
      · have hx := congrArg Complex.im hnr
        rw [Complex.conj_im] at hx
        rw [Complex.ofReal_im]
        linarith
    have hn' : n.re ≠ 0 := fun h0 => hn (he'.trans (by rw [h0, Complex.ofReal_zero]))
    rw [he'] at hq
    have hq' := congrArg Complex.re hq
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im] at hq'
    have hp' := sq_pos_of_ne_zero (pow_ne_zero 2 hn')
    nlinarith [sq_nonneg S.im]
  have hs : conj S = S := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hh1)
    linear_combination (h1 - h2) / 2
  have ha' : a = 2*S*(H+1) := by rw [← h1, hs]; ring
  refine ⟨hs, ha', hh1, ?_⟩
  rw [hs, ha'] at hb
  change n^4 = 4 * (S^2 - g * conj g) * (H - 1)^2
  linear_combination hb

end QS.ClockCurve
