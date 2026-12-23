module

public import QS.Lib.ClockSpinHighKill
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first bound needed at the slow signature. This step uses
only the absence of the first and second pairs. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

variable {u : Curve} {w : EndPlace u}

namespace Ridge

theorem high_tilt (ha : u.NoEarly) (hk : w.o u.k < 0) (hy : u.Y ≠ 0)
    (hx : u.x ∉ w.reg) : False := by
  have hn : u.x ≠ 0 := fun hz => hx (Or.inl hz)
  have hx' : w.o u.x < 0 := lt_of_not_ge (fun h => hx (Or.inr h))
  have hs := w.small_inv hx'
  have hl := w.log_near u.state.2.2.2.1 hn
  have hd := w.reg.add_mem hl.regular (w.const (EndPlace.rate u (w.index u.x)))
  rw [sub_add_cancel] at hd
  have hv := w.reg.mul_mem (w.reg.pow_mem (w.const u.n) 2)
    (w.reg.sub_mem w.reg.one_mem (w.reg.pow_mem (w.inv_K hk).regular 2))
  have ht : AtValue w (u.Y/(u.k*u.x^2)/u.k) (-1/(2*u.n)) := by
    rw [AtValue]
    apply Higher.cancel w.law ((map_ne_zero c).mpr (mul_ne_zero two_ne_zero u.nn))
      (w.trivial _ (mul_ne_zero two_ne_zero u.nn))
    have hj := (hs.mul hd).sub (hs.mul (w.reg.mul_mem hv hs.regular))
    unfold Place.small at hj
    convert hj using 1
    rw [map_div₀,mul_sub,mul_div_cancel₀ _ ((map_ne_zero c).mpr (mul_ne_zero two_ne_zero u.nn)),
      map_neg,map_one,map_mul,map_ofNat,u.Dx,K]
    have h₀ := u.nk
    field_simp
    ring
  have hh := (show w.small _ from ht).unit
    (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero two_ne_zero u.nn))
  have hm : w.small (u.Y/(u.k*u.x^2))⁻¹ := by
    have he := (w.small_inv hk).mul (w.inv_mem hh.2.le)
    convert he using 1
    have nk := u.nk
    field_simp
  have hp : AtValue w (u.p/u.x) 1 := by
    rw [AtValue,u.pn,add_div,div_self hn,map_one,add_sub_cancel_right,div_eq_inv_mul]
    exact hs.mul w.P_mem
  have h₁ : AtValue w (u.x/u.x) 1 := by rw [div_self hn]; exact AtValue.one _
  have hi := slots ha (s := true) hk hn u.state.2.2.2.1 hs hl h₁ hp hy
    (w.log_near u.state.2.2.2.2.2 hy) hm ht
  exact hi.steep_false

theorem flat_tilt (ha : u.NoEarly) (hk : w.o u.k < 0) (hy : u.Y ≠ 0)
    (hp : w.small (u.Y/u.k)⁻¹) (hx : u.x ∈ w.reg) : False := by
  obtain ⟨ξ,hξ⟩ := w.residue (u.mem_E.mp u.state.2.2.2.1) hx u.nz w.pole.ne
  let q := -(ξ^2+u.n^2)/(2*u.n)
  have hd : 2*u.n*q+ξ^2+u.n^2 = 0 := by
    unfold q
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero u.nn)]
    ring
  have H : AtValue w u.x ξ := hξ
  have ht : AtValue w (u.Y/u.k/u.k) q := by
    rw [AtValue]
    apply Higher.cancel w.law ((map_ne_zero c).mpr (mul_ne_zero two_ne_zero u.nn))
      (w.trivial _ (mul_ne_zero two_ne_zero u.nn))
    have hj := ((w.D_small u.state.2.2.2.1 hx).sub (show w.small _ from H.pow 2)).add
      ((w.inv_K hk).mul (w.reg.mul_mem (w.inv_K hk).regular (w.const (u.n^2))))
    unfold Place.small at hj
    convert hj using 1
    rw [u.Dx,K,mul_sub,← map_mul c (2*u.n) q,
      show 2*u.n*q = -(ξ^2+u.n^2) by linear_combination hd]
    simp only [map_neg,map_add,map_mul,map_pow,map_ofNat,div_div,← pow_two]
    ring
  have hr : q = 0 ∨ EndPlace.rate u (w.index u.Y) = 2 * EndPlace.rate u (w.index u.k) := by
    by_cases hq : q = 0
    · exact Or.inl hq
    have he := ((show w.small _ from ht).unit hq).2
    rw [w.law.div (div_ne_zero hy u.nk) u.nk,w.law.div hy u.nk] at he
    right
    rw [EndPlace.rate,EndPlace.rate,EndPlace.index,EndPlace.index,
      show w.o u.Y = 2*w.o u.k by linear_combination he]
    push_cast
    ring
  have h₀ : AtValue w (derivative ℂ (1:Ser)/1) 0 := by
    rw [div_one,AtValue,map_zero,sub_zero]
    exact w.D_small (one_mem _) w.reg.one_mem
  have h₁ : AtValue w u.P (EndPlace.rate u (w.index u.k)) := w.speed_near
  have h₂ := h₁.add H
  rw [← u.pn] at h₂
  have hi := slots ha (s := false) hk one_ne_zero (one_mem _) rfl h₀
    (show AtValue w (u.x/1) ξ by rwa [div_one]) (by rw [div_one]; exact h₂)
    hy (w.log_near u.state.2.2.2.2.2 hy) (by rw [one_pow,mul_one]; exact hp)
    (q := q) (by rw [one_pow,mul_one]; exact ht)
  exact hi.flat_false hd hr

end Ridge

theorem NoEarly.spin_bound (ha : u.NoEarly) (hk : w.o u.k < 0) : u.Y/u.k ∈ w.reg := by
  by_contra hn
  have hy : u.Y ≠ 0 := fun hz => hn (Or.inl (by rw [hz,zero_div]))
  have ht : w.o (u.Y/u.k) < 0 := lt_of_not_ge fun h => hn (Or.inr h)
  by_cases hx : u.x ∈ w.reg
  · exact Ridge.flat_tilt ha hk hy (w.small_inv ht) hx
  exact Ridge.high_tilt ha hk hy hx

end QS.ClockCurve.Curve
