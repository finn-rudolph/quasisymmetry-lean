module

public import QS.Lib.ClockSpinHigh
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Leading derivatives of a normalized function at a logarithmic
pole, with a separate scale for the tilt. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock PressureRowModel IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u}

theorem AtValue.iter {x y : Ser} {a r : ℂ} (h : AtValue w (x/y) a)
    (hx : x ∈ u.E) (hy : y ∈ u.E) (hn : y ≠ 0)
    (hr : AtValue w (derivative ℂ y/y) r) (i : ℕ) :
    AtValue w ((derivative ℂ)^[i] x/y) (r^i*a) := by
  induction i with
  | zero => rw [pow_zero,one_mul]; exact h
  | succ j ih =>
    have hh := ih.D (div_mem (Expansion.mem_iter hx j) hy)
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    convert hh.add (hr.mul ih) using 1
    · simp only [div_eq_mul_inv,derivative_mul,derivative_inv hn]
      field_simp
      ring
    · rw [zero_add]

namespace Ridge

def vals (u : Curve) (ξ π r v : ℂ) (i : ℕ) : ℂ :=
  if i ≤ 1 then 1 else
  if i = 2 then u.n else
  if i = 3 then u.n⁻¹ else
  if i = 4 then ξ else
  if i < 12 then r^(i-5)*π else
  if i < 19 then v^(i-12)*1 else
  if i < 25 then 0 else vars u.d i u.s

theorem slots (ha : u.NoEarly) {s : Bool} {e : Ser} {ξ π r v q : ℂ}
    (hk : w.o u.k < 0) (ne : e ≠ 0) (ee : e ∈ u.E) (he : if s then w.small e⁻¹ else e = 1)
    (hr : AtValue w (derivative ℂ e/e) r) (hx : AtValue w (u.x/e) ξ)
    (hp : AtValue w (u.p/e) π) (hY : u.Y ≠ 0) (hv : AtValue w (derivative ℂ u.Y/u.Y) v)
    (hB : w.small (u.Y/(u.k*e^2))⁻¹) (hq : AtValue w (u.Y/(u.k*e^2)/u.k) q) :
    Input w s e (u.Y/(u.k*e^2)) q (vals u ξ π r v) := by
  have hn := u.nk
  refine ⟨w.small_inv hk,ne,he,div_ne_zero hY (mul_ne_zero hn (pow_ne_zero 2 ne)),hB,hq,?_⟩
  intro i hi
  have hm (hi : i < 19 ∨ 25 ≤ i) : masked u.d u.s i = jetVars u.d u.s i :=
    ite_eq_right (by omega)
  by_cases hl : i ≤ 4
  · rw [hm (by omega)]
    interval_cases i
    · change AtValue w (normalize u.k e _ u.k 1 0 0) 1
      rw [normalize,zpow_zero,zpow_zero,mul_one,mul_one,zpow_one,mul_inv_cancel₀ hn]
      exact AtValue.one _
    · rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs]
      change AtValue w (normalize u.k e _ u.k⁻¹ (-1) 0 0) 1
      rw [normalize,zpow_zero,zpow_zero,mul_one,mul_one,zpow_neg,zpow_one,inv_inv,inv_mul_cancel₀ hn]
      exact AtValue.one _
    · rw [jet_n]
      change AtValue w (normalize u.k e _ (c u.n) 0 0 0) u.n
      simp only [normalize,zpow_zero,mul_one]
      exact AtValue.fixed _ _
    · have h₃ : jetVars u.d u.s 3 = c (u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [h₃]
      change AtValue w (normalize u.k e _ (c (u.n⁻¹)) 0 0 0) (u.n⁻¹)
      simp only [normalize,zpow_zero,mul_one]
      exact AtValue.fixed _ _
    · change AtValue w (normalize u.k e _ u.x 0 1 0) ξ
      simpa only [normalize,zpow_zero,zpow_one,mul_one,div_eq_mul_inv] using hx
  by_cases h₁ : i < 12
  · have hj := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at hj
    rw [hm (by omega),hj,← Tilt.taylor_iter]
    have hℓ : 5 ≤ i := by omega
    have hg : kw i = 0 ∧ bw i = 1 ∧ yw i = 0 ∧ vals u ξ π r v i = r^(i-5)*π := by
      interval_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩
    rw [hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,normalize,zpow_zero,zpow_one,zpow_zero,
      mul_one,mul_one,← div_eq_mul_inv]
    exact hp.iter u.state.2.2.2.2.1 ee ne hr _
  by_cases h₂ : i < 19
  · have hj := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at hj
    rw [hm (by omega),hj,← Tilt.taylor_iter]
    have hℓ : 12 ≤ i := by omega
    have hg : kw i = 1 ∧ bw i = 2 ∧ yw i = 1 ∧ vals u ξ π r v i = v^(i-12)*1 := by
      interval_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩
    rw [hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,normalize,zpow_one,zpow_one,
      show (e⁻¹)^((2:ℤ)) = (e⁻¹)^2 by rfl]
    have hs : AtValue w (u.Y/u.Y) 1 := by rw [div_self hY]; exact AtValue.one _
    convert hs.iter u.state.2.2.2.2.2 u.state.2.2.2.2.2 hY hv (i-12) using 1
    field_simp
    rfl
  by_cases h₃ : i < 25
  · rw [SpinJet.modes ha (by omega) h₃,normalize,zero_mul,zero_mul,zero_mul,
      show vals u ξ π r v i = 0 by unfold vals; split_ifs <;> first | rfl | omega]
    exact AtValue.zero (Or.inl rfl)
  have hℓ : 25 ≤ i := by omega
  have hg : kw i = 0 ∧ bw i = 0 ∧ yw i = 0 ∧ vals u ξ π r v i = vars u.d i u.s := by
    unfold kw bw yw vals
    split_ifs <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | omega
  have ht : jetVars u.d u.s i = c (vars u.d i u.s) := by
    interval_cases i <;> exact taylor_const _ _
  rw [hm (by omega),ht,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2]
  simp only [normalize,zpow_zero,mul_one]
  exact AtValue.fixed _ _

end Ridge

end

end QS.ClockCurve.Curve
