module

public import QS.Lib.ClockEndBalanceBoundaryRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed limits at every logarithmic curvature pole. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open ActiveClock Slice.Lift Cap LaurentSeries IntermediateField

variable {u : Curve} (w : EndPlace u)

theorem normalized_mode {j m d : ℕ} (hk : w.o u.k < 0) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) (h : u.cosMode j m/u.k^d ∈ w.reg) (l : ℕ) :
    ∃ a : ℂ, AtValue w (u.cosMode j m/u.k^d) (Complex.I*(u.n^l*a)) ∧
      AtValue w (u.sinMode j m/u.k^d) (u.n^l*a) ∧ (a ≠ 0 → d*w.index u.k = m) := by
  obtain ⟨b,hb,hs,he,_⟩ := w.mode_value hk hj hm h
  have hn := pow_ne_zero l u.nn
  refine ⟨-Complex.I*b/u.n^l,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hn,show Complex.I*(-Complex.I*b) = b by
      linear_combination -b*Complex.I_sq]
    exact hb
  · rw [mul_div_cancel₀ _ hn]
    exact hs
  · exact fun ha => he (by intro h'; apply ha; rw [h',mul_zero,zero_div])

theorem large_riccati (hk : w.o u.k < 0) {s t : ℂ}
    (hx : AtValue w u.x (-(Complex.I*u.n*s))) (hy : AtValue w (u.Y/u.K) (u.n*t)) :
    2*t = s^2-1 := by
  have h₀ : AtValue w u.K⁻¹ 0 := by
    rw [AtValue,map_zero,sub_zero]
    exact w.inv_K hk
  have ha := (hx.pow 2).add (((AtValue.fixed w u.n).pow 2).mul
    ((AtValue.fixed w 1).sub (h₀.pow 2)))
  have hb := ha.add ((AtValue.fixed w (2*u.n)).mul hy)
  rw [map_one,map_mul,map_ofNat,← mul_div_assoc,← u.Dx] at hb
  have hh := hb.unique (hx.D u.state.2.2.2.1)
  apply mul_left_cancel₀ (pow_ne_zero 2 u.nn)
  linear_combination hh - u.n^2*s^2*Complex.I_sq

theorem Y_over_K (hk : w.o u.k < 0) : w.small (u.Y/u.K) := by
  obtain ⟨hx,hy,ha,hb⟩ := w.large_regular hk
  obtain ⟨s,hx'⟩ := w.regular_value u.state.2.2.2.1 hx
  obtain ⟨t,hy'⟩ := w.regular_value (div_mem u.state.2.2.2.2.2 (pow_mem u.state.1 2)) hy
  obtain ⟨a,ha₁,ha₂,ha₃⟩ := w.normalized_mode hk (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) ha 3
  have hcos := (w.normalized_phase (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) 6).mpr hb
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := w.normalized_mode hk (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hcos 5
  let v : Boundary.Args := ⟨u,w.index u.k,-s/(Complex.I*u.n),t/u.n,a,b⟩
  have hX : AtValue w u.x (-(Complex.I*u.n*v.s)) := by
    change AtValue _ _ (-(Complex.I*u.n*(-s/(Complex.I*u.n))))
    rwa [mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero u.nn),neg_neg]
  have hY : AtValue w (u.Y/u.K) (u.n*v.t) := by
    change AtValue _ _ (u.n*(t/u.n))
    rwa [mul_div_cancel₀ _ u.nn]
  have he : v.Fits w := ⟨hk,rfl,hX,hY,w.large_riccati hk hX hY,ha₁,ha₂,hb₁,hb₂,
    by simpa only [Nat.cast_ofNat,Nat.cast_one] using ha₃,
    by simpa only [Nat.cast_ofNat] using hb₃⟩
  rw [v.end_value he,mul_zero,AtValue,map_zero,sub_zero] at hY
  exact hY

theorem signed_pole (hk : w.o u.k < 0) :
    w.small (u.x-c (-Complex.I*u.n)) ∨ w.small (u.x-c (Complex.I*u.n)) :=
  w.signed hk (w.Y_over_K hk)

end QS.ClockCurve.Curve.EndPlace
