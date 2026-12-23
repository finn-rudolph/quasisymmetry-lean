module

public import QS.Lib.ClockEndBalanceCoupledNegative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Assemble the phase estimates with the two lower rows. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Coupled

open ActiveClock MomentField LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}

def final (r s t a b : ℂ) := value r s t a b + 256*b*t

structure Result (w : EndPlace u) (s : ℚ) (t a b l m : ℂ) : Prop where
  one : AtValue w (u.cosMode 3 1 / u.k^4) (Complex.I*(u.n^3*l))
  three : AtValue w (u.cosMode 3 3 / u.k^4) (Complex.I*(u.n^3*m))
  ml : l ≠ 0 → 4*w.index u.k = 1
  mm : m ≠ 0 → 4*w.index u.k = 3
  eq : final (w.index u.k) s t a b - 72*l + 216*m = 0

namespace Data

variable (h : Data w s t a b)
include h

theorem weak (h₀ : w.index u.k > 1 ∨ (¬u.present 1 1 ∧ ¬u.present 2 2))
    (j : ℕ) (hj : j ≤ 4) (hm : TransportPairs.slot j j) (hi : j = 1 ∨ j = 2) :
    w.small ((u.sinMode j j-u.x*u.cosMode j j/c u.n)/u.k^j) := by
  by_cases hp : u.present j j
  swap
  · obtain ⟨ha,hb⟩ := inactive_zero u.hr u.hs hj hm hp
    rw [cosMode,sinMode,ha,hb,mul_zero,zero_div,sub_zero,zero_div]
    exact Or.inl rfl
  have hr : w.index u.k > 1 := h₀.resolve_right (by
    intro he
    rcases hi with rfl|rfl
    · exact he.1 hp
    · exact he.2 hp)
  rw [EndPlace.index,gt_iff_lt,lt_div_iff_of_neg w.pole,one_mul] at hr
  have hc := OrdGe.of_eq (ord := w.o) (w.phase_exact hj hm hp).1.2
  have hs := (w.phase_bounds hj hm).mp hc
  have hf := w.law.ge_mul (w.mem.mp h.sign.hx.regular) hc
  rw [zero_add] at hf
  have hg := w.law.ge_div hf u.cn
  rw [w.ord_c u.cn,sub_zero] at hg
  apply Higher.of_ge (w.law.ge_div (w.law.ge_sub hs hg) (pow_ne_zero _ u.nk))
  rw [w.law.pow u.nk,sub_pos]
  exact mul_lt_mul_of_pos_left hr (by rcases hi with rfl|rfl <;> norm_num)

theorem quiet (h₀ : w.index u.k > 1 ∨ (¬u.present 1 1 ∧ ¬u.present 2 2)) : Waves w t b := by
  have hb : b = 0 := by
    by_contra he
    have hv := h.pair.mb he
    rcases h₀ with h₀|h₀
    · linarith
    have hz : u.cosMode 2 2 = 0 := (inactive_zero u.hr u.hs (by decide)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h₀.2).1
    have hd := h.pair.hb
    rw [hz,zero_div] at hd
    exact (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (pow_ne_zero 2 u.nn) he))
      (hd.unique (zero (Or.inl rfl)))
  have hf := h.weak h₀ 1 (by decide) (by unfold TransportPairs.slot; decide) (Or.inl rfl)
  rw [pow_one] at hf
  change w.small (first u) at hf
  have hs : AtValue w (second u) 0 :=
    zero (h.weak h₀ 2 (by decide) (by unfold TransportPairs.slot; decide) (Or.inr rfl))
  refine ⟨by rw [mul_comm]; exact hf.mul h.coeffM.regular,by rw [mul_comm]; exact hf.mul h.coeffN.regular,
    by simpa only [hb,mul_zero,zero_div] using hs,?_⟩
  simpa only [hb,mul_zero,zero_div] using h.other_val hs

theorem waves (he : s = -1 → t ≠ 0) (h₀ : w.index u.k*s = -1 →
    ¬(u.present 1 1 ∨ u.present 2 2)) : Waves w t b := by
  by_cases hr : 1 < w.index u.k
  · exact h.quiet (Or.inl hr)
  rcases h.sign.sign with hs|hs
  · exact h.positive_waves hs (by linarith)
  have ht := he hs
  subst s
  apply h.quiet
  right
  rcases lt_or_eq_of_le (le_of_not_gt hr) with h₁|h₁
  · exact h.negative_absent ht h₁
  exact not_or.mp (h₀ (by rw [h₁,one_mul]))

theorem leading (hc : test = true) (hw : Waves w t b) :
    AtValue w (j₃ u) (-(Complex.I*u.n^3*final (w.index u.k) s t a b)) := by
  let r := EndPlace.rate u (w.index u.k-s)
  have hp : AtValue w u.p r := h.sign.hp
  have hm := (AtValue.fixed w 24).mul (((AtValue.fixed w u.n).mul hw.snd).add (hp.mul hw.oth))
  rw [map_ofNat] at hm
  have hn := (AtValue.fixed w 96).mul
    (((((AtValue.fixed w u.n).pow 2).sub ((AtValue.fixed w 2).mul (hp.pow 2))).add
      (hp.D u.state.2.2.2.2.1)).mul hw.oth |>.sub
      ((((AtValue.fixed w 3).mul (AtValue.fixed w u.n)).mul hp).mul hw.snd))
  simp only [map_ofNat] at hn
  have ht := (h.remainderM.add (zero hw.fm)).add hm
  have hv := (h.remainderN hc |>.add (zero hw.fn)).add hn
  erw [show _ = (0:Ser) from exactM u] at ht
  have hh := ht.unique (zero (Or.inl rfl))
  erw [show _ = -j₃ u from eq_neg_of_add_eq_zero_left (exactN u)] at hv
  have hu := (zero (show w.small 0 from Or.inl rfl)).sub hv
  rw [zero_sub,neg_neg] at hu
  convert hu using 1
  have hq := h.combined hc
  dsimp only at hq
  rw [Coupled.final]
  suffices he : (96:ℂ)*((u.n^2-2*r^2+0)*(-3*Complex.I*u.n*t*b/2) -
      3*u.n*r*(-3*u.n*t*b/2)) -
      12*Complex.I*u.n*s*(24*(u.n*(-3*u.n*t*b/2)+r*(-3*Complex.I*u.n*t*b/2))) =
      Complex.I*u.n^3*(256*b*t) by
    linear_combination hq + 12*Complex.I*u.n*s*hh + he
  by_cases hb : b = 0
  · simp [hb]
  have hs := h.sign.sign.resolve_right (fun e => hb (h.neg e).2)
  have hr : w.index u.k = 2/3 := by linarith [h.pair.mb hb]
  simp only [r,EndPlace.rate,hs,hr]
  push_cast
  linear_combination -112*Complex.I*u.n^3*t*b*Complex.I_sq

end Data

end

end QS.ClockCurve.Curve.Rates.Coupled
