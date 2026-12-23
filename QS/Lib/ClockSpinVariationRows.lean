module

public import QS.Lib.ClockSpinDerivative
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Evaluate the indicial equations for a possible first
fraction below two on the slow branch. -/

public section

namespace QS.ClockCurve.Curve.SpinJet.Variation.Perturb

open ActiveClock TaylorField LaurentSeries Slice PressureRowModel

variable {u : Curve} {w : EndPlace u} {f : Fraction w} {t a b : ℂ} (h : Perturb t f a b)
include h

theorem input : Input f.window (params t a b f).env data (masked u.d u.s) := by
  let z := params t a b f
  refine ⟨h.hk,?_⟩
  intro i hi
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp SpinJet.valid i (List.mem_range.mpr hi))).1).1
  have hd := List.all_eq_true.mp Variation.valid i (List.mem_range.mpr hi)
  change f.Has _ (Packed.val z.env (Lift.packed (slot i).hi)) (Packed.val z.env (Lift.packed (entry i)))
  rw [Lift.packed_eval _ hh,Lift.packed_eval _ hd]
  have hm (hi : i < 19 ∨ 25 ≤ i) : masked u.d u.s i = jetVars u.d u.s i :=
    ite_eq_right (by omega)
  have h₀ (x : Ser) : scale u 0 x = x := by rw [scale,neg_zero,zpow_zero,mul_one]
  have h₁ (x : Ser) : scale u 1 x = x/u.k := by rw [scale,zpow_neg,zpow_one,div_eq_mul_inv]
  by_cases hl : i ≤ 4
  · rw [hm (by omega),show entry i = Form.num 0 by unfold entry; rw [ite_eq_left (by omega)],
      Form.val,Int.cast_zero]
    interval_cases i
    · rw [show jetVars u.d u.s 0 = u.k from rfl,show weight 0 = 1 from rfl,h₁,div_self u.nk]
      change f.Has 1 ((1:ℤ):ℂ) 0
      simpa only [map_one,Int.cast_one] using f.const 1
    · rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs,show weight 1 = -1 from rfl,
        scale,neg_neg,zpow_one,inv_mul_cancel₀ u.nk]
      change f.Has 1 ((1:ℤ):ℂ) 0
      simpa only [map_one,Int.cast_one] using f.const 1
    · rw [jet_n,show weight 2 = 0 from rfl,h₀]
      exact f.const u.n
    · have h₃ : jetVars u.d u.s 3 = c (u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [h₃,show weight 3 = 0 from rfl,h₀]
      exact f.const _
    · rw [show weight 4 = 0 from rfl,h₀]
      change f.Has u.x (((-1:ℤ):ℂ)*(Complex.I*u.n)) 0
      convert h.tilt₁ using 1
      push_cast
      ring
  by_cases hmid : i < 12
  · have ht : weight i = 0 := by unfold weight; split_ifs <;> omega
    have hp : slot i = pSlot (i-5) := by unfold slot; split_ifs <;> first | rfl | omega
    have he : entry i = .times (Lift.raised rate (i-5)) Variation.a := by
      unfold entry; split_ifs <;> first | rfl | omega
    have hjet := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at hjet
    rw [ht,h₀,hm (by omega),hp,he,hjet,← Tilt.taylor_iter,Form.val,raised_val]
    rw [show rate.val z.env = f.speed from rate_val _ _ _ _]
    exact h.p_slot _
  by_cases hu : i < 19
  · have ht : weight i = 1 := by unfold weight; split_ifs <;> omega
    have hy : slot i = ySlot (i-12) := by unfold slot; split_ifs <;> first | rfl | omega
    have he : entry i = y (i-12) := by unfold entry; split_ifs <;> first | rfl | omega
    have hjet := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at hjet
    rw [ht,h₁,hm (by omega),hy,he,hjet,← Tilt.taylor_iter]
    exact h.y_slot _
  have he : entry i = Form.num 0 := by unfold entry; split_ifs <;> rfl
  rw [he,Form.val,Int.cast_zero]
  by_cases hmode : i < 25
  · have hv : slot i = scalar (.num 0) := by unfold slot; split_ifs <;> first | rfl | omega
    rw [hv,modes h.hs.2.1 (by omega) hmode,scale,zero_mul]
    simp only [scalar,Form.val,Int.cast_zero]
    simpa only [map_zero] using f.const 0
  have ht : weight i = 0 := by unfold weight; split_ifs <;> omega
  have hv : slot i = scalar (.v i) := by unfold slot; split_ifs <;> first | rfl | omega
  have hj : jetVars u.d u.s i = c (z.env i) := by
    have : 25 ≤ i := by omega
    interval_cases i <;> exact taylor_const _ _
  rw [ht,h₀,hv,hm (by omega),hj]
  exact f.const _

theorem checked {k m : ℤ} {row : Cert.CPoly} {target : Form}
    (ht : Variation.test k row m target = true)
    (he : Cert.eval (masked u.d u.s) row = 0) : target.val (params t a b f).env = 0 := by
  have hb : (params t a b f).Assumptions := ⟨Complex.I_sq,h.hs.1.1,h.hs.1.2.1⟩
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp ht
  exact hb.result (h.input.both (d := k) hv he).2
    (Params.slow_rules h.hs rfl rfl h.spin) hc

theorem vanish : a = 0 ∧ b = 0 := by
  let Z := (params t a b f).env
  have hq := h.checked q (eqQ _)
  have hc := h.checked c₃ (eqC _)
  change qForm.val Z = 0 at hq
  change cForm.val Z = 0 at hc
  simp only [qForm,cForm,Form.prod,Form.sum,Form.val,Form.sq,show J.val Z = Complex.I from rfl,
    show SpinJet.t.val Z = t from rfl,show n.val Z = u.n from rfl,
    show Variation.a.val Z = a from rfl,show Variation.b.val Z = b from rfl,
    show S.val Z = (f.order:ℂ) from rfl] at hq hc
  push_cast at hq hc
  apply nonsingular u.nn h.spin (order_bound h.toBase f)
  · linear_combination hq
  · linear_combination hc

end QS.ClockCurve.Curve.SpinJet.Variation.Perturb
