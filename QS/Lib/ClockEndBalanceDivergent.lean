module

public import QS.Lib.ClockEndBalanceMatchedPrecision
public import QS.Lib.ClockEndBalanceIntegerInput
public import QS.Lib.ClockEndBalanceInner
public import QS.Lib.ClockEndBalanceOpposite
public import QS.Lib.ClockEndBalanceMiddleRows
public import QS.Lib.ClockEndBalanceSlowLast
import QS.Lib.ClockDivergentApply
import QS.Lib.ClockDivergentCheck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Select the pole with nonzero limiting spin ratio. In the three positive exceptional integer
expansions, the obstructions come from the order-three coefficients in H=1/k. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock LaurentSeries IntermediateField Rates

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}

namespace Rates.Fast

variable (h : Fast w s t a b)
include h

/-- Coefficient of H³ in H⁶ C₄₂ at the third match. -/
theorem third_raw (hs : s = 1) (hr : w.index u.k = 3/4) (ht : t^2 = -11/8)
    (J : IntegerJet w 1 3) (hjet : J.Ready (u.Y/u.k)) (hm : ¬u.present 1 1 ∧ ¬u.present 2 2) :
    93*t*u.n^2/320 = 0 :=
  Divergent.third_of_test Divergent.tests.1 h hs hr ht hjet hm

/-- Coefficient of H³ in H⁶ C₄₂ at the second match. -/
theorem second_integer (hs : s = 1) (hr : w.index u.k = 2/3) (ht : t^2 = -1/6)
    (hb : b ≠ 0) (he : 3*b = t*(t^2+1))
    (J : IntegerJet w 1 3) (hjet : J.Ready (u.Y/u.k)) (hm : ¬u.present 1 1)
    (h₂ : J.Good (u.cosMode 2 2/(u.K*u.k))) :
    31*t*u.n^2/162 = 0 :=
  Divergent.second_of_test Divergent.tests.2.1 h hs hr ht he hjet hm h₂

/-- Coefficient of H³ in H⁶ C₄₂ at the exceptional unmatched rate. -/
theorem seven_raw (hs : s = 1) (hr : w.index u.k = 7/16) (ht : t^2 = 1/32)
    (J : IntegerJet w 1 3) (hjet : J.Ready (u.Y/u.k)) (hm : ¬u.present 1 1 ∧ ¬u.present 2 2) :
    10395*t*u.n^2/16384 = 0 :=
  Divergent.seven_of_test Divergent.tests.2.2 h hs hr ht hjet hm

theorem exclude {l d : ℂ} (hl : l ≠ 0) (hd : d ≠ 0) : l*t*u.n^2/d ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero hl h.nt) (pow_ne_zero 2 u.nn)) hd

theorem classify (hc : Coupled.test = true) : u.Slow ∨ (w.index u.k = 1 ∧ s = 1) := by
  obtain ⟨J⟩ := IntegerJet.exists_of h.sign.hk (by decide : 0 < 1) (by decide : 2 ≤ 3 ∧ 3 ≤ 3)
  by_cases hb : b = 0
  swap
  · obtain ⟨hs,hr,ht⟩ := h.matched_second hc hb
    obtain rfl := h.no_first hc
    subst s
    have he := (h.eqs.fast_matched hb rfl rfl).2.2
    have hh : b = 5*t/18 := by rw [ht] at he; linear_combination he/3
    subst b
    have hv : Indicial.Matched w t := ⟨h,hr,ht⟩
    exact absurd (h.second_integer rfl hr ht hb he J (hv.precision.ready J) hv.absent (hv.second.good J))
      (h.exclude (by norm_num) (by norm_num))
  by_cases hr : w.index u.k*s = 1
  · have hs := h.orientation (by linarith)
    exact Or.inr ⟨by simpa [hs] using hr,hs⟩
  obtain rfl := h.no_first hc
  subst b
  rcases h.table hc rfl hr with ⟨he,ht,_⟩ | ⟨he,ht⟩ | ⟨he,ht⟩ | ⟨he,ht⟩
  · have hs : s = -1 := h.sign.sign.resolve_left (by intro hz; rw [hz] at he; linarith [h.pos])
    subst s
    exact absurd (h.coupled.opposite hc (by linarith) ht)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 u.nn))
  · have hs := h.orientation (by linarith)
    subst s
    rw [mul_one] at he
    have hh : Indicial.Branch w 1 t := ⟨h,Or.inr (Or.inr ⟨he,rfl,ht⟩)⟩
    exact absurd (h.third_raw rfl he ht J (hh.precision.ready J) hh.absent) (h.exclude (by norm_num) (by norm_num))
  · have hs := h.orientation (by linarith)
    exact Or.inl ((h.slow hs (by simpa [hs] using he) ht).finish hc)
  have hs := h.orientation (by linarith)
  subst s
  rw [mul_one] at he
  have hh : Indicial.Branch w 1 t := ⟨h,Or.inr (Or.inl ⟨he,rfl,ht⟩)⟩
  exact absurd (h.seven_raw rfl he ht J (hh.precision.ready J) hh.absent) (h.exclude (by norm_num) (by norm_num))

end Rates.Fast

namespace EndPlace

variable (v : EndPlace u)

theorem Y_pole (hk : v.o u.k < 0) (ht : u.T ∉ v.reg) : u.Y ≠ 0 ∧ v.o u.Y < 0 := by
  have he : u.Y ∉ v.reg := by
    intro h
    rw [u.Yn,div_eq_mul_inv] at h
    apply ht
    simpa only [add_sub_cancel_right] using v.reg.sub_mem h
      (v.reg.mul_mem (v.const u.n) (v.inv_K hk).regular)
  exact ⟨fun e => he (Or.inl e),lt_of_not_ge fun h => he (Or.inr h)⟩

theorem divergent_table (hc : Coupled.test = true) (hb : Band.testN = true)
    (hk : v.o u.k < 0) (ht : u.T ∉ v.reg) :
    u.Slow ∨ (v.o u.k = v.o u.z ∧ v.small (u.x-c (-Complex.I*u.n)) ∧
      ∃ t : ℂ, t ≠ 0 ∧ v.small (u.Y/u.k-c t)) := by
  obtain ⟨s,h⟩ := v.sign_exists hk
  obtain ⟨hn,hl⟩ := v.Y_pole hk ht
  have hn' := div_ne_zero hn u.nk
  have ho := (v.mem.mp (v.Y_over_k hk)).resolve_left hn'
  rw [v.law.div hn u.nk] at ho
  have he := (sub_nonneg.mp ho).eq_or_lt.resolve_right (no_inner hc hb h hn hl)
  obtain ⟨t,nt,hy⟩ := v.nonzero_value (div_mem u.state.2.2.2.2.2 u.state.1) hn'
    (by rw [v.law.div hn u.nk,he,sub_self])
  obtain ⟨a,b,f,hf⟩ := fast_data h hy nt
  have hs : Fast v s t a b := ⟨h,hy,nt,f,hf⟩
  rcases hs.classify hc with hs|⟨hr,rfl⟩
  · exact Or.inl hs
  rw [index,div_eq_iff v.pole.ne,one_mul] at hr
  exact Or.inr ⟨hr,h.growing,t,nt,hy⟩

end EndPlace

end QS.ClockCurve.Curve
