module

public import QS.Lib.ClockCurveExclusionShiftRows
public import QS.Lib.ClockCurveExclusionShiftTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Final estimates at a zero of k over the growing end. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure ActiveClock MomentField LaurentSeries

variable {u : Curve} (w : EndPlace u) {j : ℂ} {t : ℚ}

theorem shift_raise (hj : j^2 = -1) (ht : t < 0) (hq : -2*w.o u.k < t)
    (hx : OrdGe w.o (u.shift j) t) (ha : OrdGe w.o (u.cosMode 1 1) (3*t)) :
    Higher w.o (u.shift j) t ∧ Higher w.o (u.cosMode 1 1) (3*t) := by
  obtain ⟨hQ,hR⟩ := w.shift_bounds hj ht hq hx ha
  by_cases hs : Higher w.o (u.shift j) t
  · have hh := (hs.pow w.law (by decide : 0 < 3)).mul_ge w.law (OrdGe.of_eq w.ord_two)
    rw [Nat.cast_ofNat,add_zero,mul_comm _ (2:Ser)] at hh
    exact ⟨hs,by simpa only [sub_add_cancel] using hQ.add w.law hh⟩
  have hs₀ : u.shift j ≠ 0 := fun h => hs (Or.inl h)
  have he := le_antisymm (le_of_not_gt fun h => hs (Or.inr h)) (hx.resolve_left hs₀)
  have hp := pow_ne_zero 3 hs₀
  have h₁ := w.transfer hQ (mul_ne_zero two_ne hp) (by
    rw [w.law.mul _ _ two_ne hp,w.ord_two,zero_add,w.law.pow hs₀,he,Nat.cast_ofNat])
  have h₂ := w.tail_exact (j_nonzero hj) ht hs₀ he (w.reduced_tail hx hQ hR)
  exact (w.incompatible ht h₁.1 h₁.2 h₂.1 h₂.2).elim

private theorem weight (x : Ser) (r : ℚ) (hr : 0 < r) :
    ∃ a, OrdGe w.o x (r*a) ∧ ∀ b, b < 0 → Higher w.o x (r*b) → b < a := by
  by_cases hz : x = 0
  · exact ⟨0,Or.inl hz,fun _ h _ => h⟩
  refine ⟨w.o x/r,Or.inr (by rw [mul_div_cancel₀ _ hr.ne']),?_⟩
  intro b _ h
  rw [lt_div_iff₀ hr,mul_comm]
  exact h.resolve_left hz

theorem shift_reg (hk : 0 < w.o u.k) (hj : j^2 = -1)
    (hf : Higher w.o (u.shift j) (-2*w.o u.k))
    (hg : Higher w.o (u.cosMode 1 1) (-6*w.o u.k)) :
    u.shift j ∈ w.reg ∧ ¬u.present 1 1 := by
  obtain ⟨r,hr,hr'⟩ := w.weight (u.shift j) 1 (by decide)
  simp only [one_mul] at hr hr'
  obtain ⟨s,hs,hs'⟩ := w.weight (u.cosMode 1 1) 3 (by decide)
  have h₀ : -2*w.o u.k < 0 := by linarith
  have hq := lt_min (hr' _ h₀ hf) (hs' _ h₀ (by rw [show 3*(-2*w.o u.k) = -6*w.o u.k by ring]; exact hg))
  have hx := hr.mono (min_le_left r s)
  have ha := hs.mono (mul_le_mul_of_nonneg_left (min_le_right r s) (by decide))
  have ht : 0 ≤ min r s := by
    by_contra! ht
    obtain ⟨h₁,h₂⟩ := w.shift_raise hj ht hq hx ha
    exact lt_irrefl _ (lt_min (hr' _ ht h₁) (hs' _ ht h₂))
  have hc := ha.mono (mul_nonneg (by decide) ht)
  have hl : 1 ≤ 4 := by decide
  have hm : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  exact ⟨hx.mono ht,fun h => w.pole_mode hl hm h hc ((w.phase_bounds hl hm).mp hc)⟩


theorem unscale_strict {x : Ser} (m : ℕ) (h : w.small (u.k^m*x)) :
    Higher w.o x (-(m:ℚ)*w.o u.k) := by
  by_cases hz : x = 0
  · exact Or.inl hz
  have hh := h.resolve_left (mul_ne_zero (pow_ne_zero _ u.nk) hz)
  rw [w.law.mul _ _ (pow_ne_zero _ u.nk) hz, w.law.pow u.nk] at hh
  exact Or.inr (by linarith)

theorem choose_sign (hk : 0 < w.o u.k) :
    ∃ j : ℂ, j^2 = -1 ∧ u.shift j ∈ w.reg ∧ ¬u.present 1 1 := by
  obtain ⟨he,ha⟩ := w.large_limit hk
  have hx (j : ℂ) : u.K*u.shift j = u.K*u.x - c j*c u.n := by
    rw [shift,mul_sub,mul_div_cancel₀ _ u.nK,map_mul]
  have hi : c Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have h : w.small ((u.K*u.shift Complex.I)*(u.K*u.shift (-Complex.I))) := by
    rw [hx,hx,map_neg]
    convert he using 1
    linear_combination -(c u.n^2)*hi
  have hg := w.unscale_strict 6 ha
  rw [Nat.cast_ofNat] at hg
  have hs (j : ℂ) (hj : j^2 = -1) (hh : w.small (u.K*u.shift j)) :
      u.shift j ∈ w.reg ∧ ¬u.present 1 1 := by
    have hf := w.unscale_strict 2 hh
    rw [Nat.cast_ofNat] at hf
    exact w.shift_reg hk hj hf hg
  rcases Place.small.factor h with h | h
  · exact ⟨_,Complex.I_sq,hs _ Complex.I_sq h⟩
  have hn : (-Complex.I)^2 = -1 := by rw [neg_sq,Complex.I_sq]
  exact ⟨_,hn,hs _ hn h⟩

end QS.ClockCurve.Curve.EndPlace
