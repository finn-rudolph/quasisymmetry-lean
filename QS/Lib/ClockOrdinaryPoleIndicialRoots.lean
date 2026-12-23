module

public import QS.Lib.ClockOrdinaryPoleIndicial
public import QS.Lib.ClockOrdinaryPoleVariation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The indicial equations are nonsingular for every nonintegral
rational order below three. The linear branch needs only the signs of
the two quadratic factors on this interval. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Indicial

variable {u : Curve} {v : Place} {r a b y : ℂ}

theorem off (f : Gap u v) (i : ℕ) : (f.order:ℂ)-i ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast f.off i)

theorem fast (hr : r^2 = -1/4) (hc : tests false = true) :
    NoVariation u v 0 r 0 3 := by
  intro f _ a b y z hx hp hy hm
  have hh := (data f false z hx hp hy hm).input
  obtain ⟨hq,he⟩ := Bool.and_eq_true_iff.mp hc
  have eq := hh.checked (rules := []) (show 1 ≤ (Probe.gap f).depth by simp [Probe.depth]) (by simp) hq
    u.four_rows.1.q
  have ec := hh.checked (rules := []) (show 1 ≤ (Probe.gap f).depth by simp [Probe.depth]) (by simp) he
    u.four_rows.1.c
  change (qFast.val _) = 0 at eq
  change (cFast.val _) = 0 at ec
  have hn : r ≠ 0 := by intro h; norm_num [h] at hr
  have h₁ : (f.order:ℂ)-1 ≠ 0 := by simpa using off f 1
  have h₂ : (f.order:ℂ)-2 ≠ 0 := by simpa using off f 2
  have h₃ : (f.order:ℂ)-3 ≠ 0 := by simpa using off f 3
  have h₄ : (f.order:ℂ)-4 ≠ 0 := by simpa using off f 4
  have ha : a = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hn h₁)
    linear_combination -(f.ric hx hp hy)
  subst a
  refine ⟨rfl,?_,?_⟩
  · simp only [qFast,Form.sum,Form.prod,Form.sq,Form.cube,A,B',R,T,Form.val,env] at eq
    norm_num at eq
    rw [← mul_eq_zero] at eq
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn h₁) h₂)
    linear_combination -eq/2 +
      4*r*b*((f.order:ℂ)^2-4*(f.order:ℂ)+4)*hr
  · simp only [cFast,R4,Form.sum,Form.prod,Form.sq,Form.cube,R,T,Y,Form.val,env] at ec
    norm_num at ec
    rw [← mul_eq_zero] at ec
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h₁ h₃) h₄)
    ring_nf at ec
    rw [show r^4 = (r^2)^2 by ring,hr] at ec
    linear_combination 2*ec/3

theorem linear (hr : r^2 = 5/583) (hd : u.d₀ = 8+400/583) (hc : tests true = true) :
    NoVariation u v r r 0 3 := by
  intro f hf a b y z hx hp hy hm
  have hh := (data f true z hx hp hy hm).input
  obtain ⟨hq,he⟩ := Bool.and_eq_true_iff.mp hc
  have eq := hh.checked (rules := []) (show 1 ≤ (Probe.gap f).depth by simp [Probe.depth]) (by simp) hq
    u.four_rows.1.q
  have ec := hh.checked (rules := []) (show 1 ≤ (Probe.gap f).depth by simp [Probe.depth]) (by simp) he
    u.four_rows.1.c
  change (qLinear.val _) = 0 at eq
  change (cLinear.val _) = 0 at ec
  have hn : r ≠ 0 := by intro h; norm_num [h] at hr
  have hb : b = (1+(f.order:ℂ))*a := by
    apply mul_left_cancel₀ hn
    linear_combination f.ric hx hp hy
  subst b
  have hl : 0 < f.order := lt_of_le_of_lt (by positivity) f.bounds.1
  have hu : f.order < 3 := lt_of_lt_of_le f.bounds.2 (by
    exact_mod_cast (show f.m+1 ≤ 3 by omega))
  have ht : (f.order:ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : 0 < f.order+2).ne'
  have ht' : (f.order:ℂ) + 3 ≠ 0 := by exact_mod_cast (by positivity : 0 < f.order+3).ne'
  have hg : 40*(f.order:ℂ)^2-683*(f.order:ℂ)-200 ≠ 0 := by
    exact_mod_cast (show 40*f.order^2-683*f.order-200 < 0 by nlinarith).ne
  have hg' : 40*(f.order:ℂ)^2-1243*(f.order:ℂ)+5529 ≠ 0 := by
    exact_mod_cast (show 0 < 40*f.order^2-1243*f.order+5529 by nlinarith).ne'
  have ha : a = 0 := by
    simp only [qLinear,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,d_val,hd] at eq
    simp only [A,B',R,T,Form.val,env] at eq
    norm_num at eq
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn ht) hg)
    ring_nf at eq
    rw [show r^3 = r^2*r by ring,hr] at eq
    linear_combination 583*eq/2
  refine ⟨ha,by rw [ha,mul_zero],?_⟩
  simp only [cLinear,R4,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,d_val,hd] at ec
  simp only [R,T,Y,Form.val,env] at ec
  norm_num at ec
  rw [← mul_eq_zero] at ec
  apply mul_left_cancel₀ (mul_ne_zero ht' hg')
  ring_nf at ec
  rw [show r^4 = (r^2)^2 by ring,hr] at ec
  linear_combination 339889*ec/30

end Series.Indicial

end

end QS.ClockCurve.Curve.OrdinaryPole
