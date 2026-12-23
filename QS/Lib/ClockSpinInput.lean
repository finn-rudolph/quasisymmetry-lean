module

public import QS.Lib.ClockSpinCode
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Match the arithmetic slots with the actual Taylor data. Q,C,M
use neither cubic slot. The other oscillators in these rows are
removed using their exact vanishing identities. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries Slice RowLift PressureRowModel

noncomputable section

variable {u : Curve} {w : EndPlace u}

theorem modes (h : u.NoEarly) {i : ℕ} (hl : 19 ≤ i) (hr : i < 25) :
    masked u.d u.s i = 0 := by
  obtain ⟨ha,hb⟩ := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.1
  obtain ⟨hc,hd⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h.2.1
  interval_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · rfl
  · rfl

theorem mask_row {r : Cert.CPoly} (h₁ : Cert.digit (Cert.orAll r) 23 = 0)
    (h₂ : Cert.digit (Cert.orAll r) 24 = 0)
    (hr : Cert.eval (jetVars u.d u.s) r = 0) :
    Cert.eval (masked u.d u.s) r = 0 := by
  refine (eval_match ?_).trans hr
  intro i hi
  unfold masked
  rw [ite_eq_right]
  rintro (rfl | rfl)
  · exact hi h₁
  · exact hi h₂

theorem eqQ (u : Curve) : Cert.eval (masked u.d u.s) jet_Q2_0 = 0 :=
  mask_row (by decide +kernel) (by decide +kernel) u.four_rows.1.q

theorem eqC (u : Curve) : Cert.eval (masked u.d u.s) jet_C_0 = 0 :=
  mask_row (by decide +kernel) (by decide +kernel) u.four_rows.1.c

theorem eqM (u : Curve) : Cert.eval (masked u.d u.s) jet_M_0 = 0 :=
  mask_row (by decide +kernel) (by decide +kernel) u.four_rows.1.m

structure Params (u : Curve) where
  j : ℂ
  t : ℂ
  R : ℂ
  X : ℂ
  V : ℂ
  U : ℂ
  l : ℂ
  T : ℂ
  M : ℂ

namespace Params

variable (z : Params u)

def env (i : ℕ) : ℂ :=
  if 25 ≤ i ∧ i < 39 then vars u.d i u.s
  else match i with
  | 2 => u.n
  | 3 => u.n⁻¹
  | 39 => z.j
  | 40 => z.t
  | 41 => z.R
  | 42 => z.R-1
  | 43 => z.X
  | 44 => z.V
  | 45 => z.U
  | 46 => z.l
  | 47 => z.T
  | 48 => z.M
  | 49 => u.d₀
  | 50 => u.g
  | _ => 0

def Has (rel : Ser → ℂ → ℂ → ℂ → Prop) (x : Ser) (s : Slot) :=
  rel x (s.hi.val z.env) (s.mid.val z.env) (s.lo.val z.env)

theorem slots (h : u.NoEarly)
    {rel : Ser → ℂ → ℂ → ℂ → Prop} (hc : ∀ a, rel (c a) a 0 0)
    (hx : z.Has rel u.x xSlot)
    (hp : ∀ i, z.Has rel ((derivative ℂ)^[i] u.p) (pSlot i))
    (hy : ∀ i, z.Has rel ((derivative ℂ)^[i] u.Y/u.k) (ySlot i)) :
    ∀ i < 39, z.Has rel (scale u (weight i) (masked u.d u.s i)) (slot i) := by
  have he (i : ℕ) (hi : i < 19 ∨ 25 ≤ i) : masked u.d u.s i = jetVars u.d u.s i :=
    ite_eq_right (by omega)
  have h₀ (x : Ser) : scale u 0 x = x := by rw [scale,neg_zero,zpow_zero,mul_one]
  have h₁ (x : Ser) : scale u 1 x = x/u.k := by rw [scale,zpow_neg,zpow_one,div_eq_mul_inv]
  have scalar_ok (f : Form) : z.Has rel (c (f.val z.env)) (scalar f) := by
    simp only [Has,scalar,Form.val,Int.cast_zero]
    exact hc _
  intro i hi
  by_cases hlow : i ≤ 4
  · rw [he i (by omega)]
    interval_cases i
    · rw [show jetVars u.d u.s 0 = u.k from rfl,show weight 0 = 1 from rfl,h₁,div_self u.nk]
      rw [show slot 0 = scalar (.num 1) from rfl]
      simpa only [Form.val,Int.cast_one,map_one] using scalar_ok (Form.num 1)
    · rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs,show weight 1 = -1 from rfl,scale,neg_neg,zpow_one,
        inv_mul_cancel₀ u.nk]
      rw [show slot 1 = scalar (.num 1) from rfl]
      simpa only [Form.val,Int.cast_one,map_one] using scalar_ok (Form.num 1)
    · rw [jet_n,show weight 2 = 0 from rfl,h₀]
      exact scalar_ok (Form.v 2)
    · have hh : jetVars u.d u.s 3 = c (u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [hh,show weight 3 = 0 from rfl,h₀]
      exact scalar_ok (Form.v 3)
    · rw [show weight 4 = 0 from rfl,h₀]
      exact hx
  by_cases hmid : i < 12
  · have ht : weight i = 0 := by unfold weight; split_ifs <;> omega
    have hh : slot i = pSlot (i-5) := by unfold slot; split_ifs <;> first | rfl | omega
    have hjet := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at hjet
    rw [ht,h₀,he i (by omega),hh,hjet,← Tilt.taylor_iter]
    exact hp _
  by_cases hu : i < 19
  · have ht : weight i = 1 := by unfold weight; split_ifs <;> omega
    have hh : slot i = ySlot (i-12) := by unfold slot; split_ifs <;> first | rfl | omega
    have hjet := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at hjet
    rw [ht,h₁,he i (by omega),hh,hjet,← Tilt.taylor_iter]
    exact hy _
  by_cases hm : i < 25
  · have hh : slot i = scalar (.num 0) := by unfold slot; split_ifs <;> first | rfl | omega
    rw [hh,modes h (by omega) hm,scale,zero_mul]
    simpa only [Form.val,Int.cast_zero,map_zero] using scalar_ok (.num 0)
  have ht : weight i = 0 := by unfold weight; split_ifs <;> omega
  have hh : slot i = scalar (.v i) := by unfold slot; split_ifs <;> first | rfl | omega
  have hj : jetVars u.d u.s i = c (z.env i) := by
    have : 25 ≤ i := by omega
    interval_cases i <;> exact taylor_const _ _
  rw [ht,h₀,hh,he i (by omega),hj]
  exact scalar_ok (.v i)

end Params

end

end QS.ClockCurve.Curve.SpinJet
