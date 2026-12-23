module

public import QS.Lib.ClockLeadingMatchRead
import QS.Lib.ClockEndBalanceReverse
import QS.Lib.ClockEndBalanceStationaryLarge
import QS.Lib.ClockEndBalanceReverseLarge
import QS.Lib.ClockEndBalanceStationaryTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The two uses of the leading comparison. At bounded spin, zero
first residue suffices, even at signed speed −3/4. The stronger
absence hypothesis is used only when Y grows like k. -/

public section

namespace QS.ClockCurve.Curve.LeadingMatch

open ActiveClock Rates

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b l m : ℂ}

private theorem lower (h : Signed w s) (ha : AtValue w (u.cosMode 1 1/u.K) 0)
    (hb : ¬u.present 2 2) (y : Ser) : Pair w y 0 0 := by
  have hh : AtValue w (u.cosMode 1 1/u.k^2) (Complex.I*(u.n^1*0)) := by
    rw [mul_zero,mul_zero]
    exact ha
  have hg := sine h.hk (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide :
    TransportPairs.slot 1 1) hh
  rw [pow_one] at hh hg
  refine ⟨hh,hg,?_,?_,fun h => False.elim (h rfl),fun h => False.elim (h rfl),fun _ _ => hb⟩
  all_goals
    have hz := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hb
    simp only [cosMode,sinMode,hz.1,hz.2,zero_div,mul_zero,AtValue,map_zero,sub_zero]
    exact Or.inl rfl

theorem third (htest : test false = true ∧ test true = true) (h : Signed w s)
    (hr : 4*w.index u.k = 1 ∨ (4*w.index u.k = 3 ∧ s = -1))
    (hy : u.Y ∈ w.reg ∨ (¬u.present 1 1 ∧ ∃ t, t ≠ 0 ∧ AtValue w (u.Y/u.k) t))
    (ha : AtValue w (u.cosMode 1 1/u.K) 0) (hb : ¬u.present 2 2)
    (hl : AtValue w (u.cosMode 3 1/u.k^4) (Complex.I*(u.n^3*l)))
    (hm : AtValue w (u.cosMode 3 3/u.k^4) (Complex.I*(u.n^3*m))) :
    (1-3*(s:ℂ))*l + 9*(s-1)*m = 0 := by
  rcases hy with hy|⟨hp,t,hn,ht⟩
  · obtain ⟨t,ht⟩ := w.regular_value u.state.2.2.2.2.2 hy
    have h₀ := lower h ha hb 1
    have hfit : (Rates.finite w s t 0 0 l m).Fits w := by
      refine ⟨h,rfl,?_,h₀.ha,h₀.ha',h₀.hb,h₀.hb',?_,?_⟩
      · intro j
        change AtValue w (_/1) ((Chart.bounded.spin j).val _)
        rw [div_one,Chart.spin]
        have hj := ht.constant_iter j u.state.2.2.2.2.2
        split
        · next e => rw [ite_eq_left e] at hj; exact hj
        · next e =>
          rw [ite_eq_right e] at hj
          simp only [Cap.Boundary.nilSlot,Form.val,Int.cast_neg,Int.cast_one,add_neg_cancel]
          exact hj
      · change AtValue w (u.cosMode 3 1/(u.k^4*1)) _
        rwa [mul_one]
      · change AtValue w (u.cosMode 3 3/(u.k^4*1)) _
        rwa [mul_one]
    have f : Data w false s t 0 l m :=
      ⟨hfit,hb,by simp,hl,hm,fun h => False.elim (h rfl),by simp⟩
    simpa only [mul_zero,sub_zero] using f.read htest.1
  have h₀ := lower h ha hb u.k
  have hf := fast_point h ht h₀
  have he := Point.fast_balance hf rfl hn h₀.ma h₀.mb
  have hr' : w.index u.k*s ≠ 1 := by
    rcases hr with hr|⟨hr,rfl⟩
    · rcases h.sign with rfl|rfl <;> linarith
    linarith
  have f : Data w true s t 0 l m := ⟨hf,hb,fun _ => ⟨hp,rfl⟩,hl,hm,
    fun h => False.elim (h rfl),fun _ => (he.fast_unmatched rfl rfl rfl).resolve_left hr'⟩
  simpa only [mul_zero,sub_zero] using f.read htest.2

/-- Add back the N comparison at negative half speed. Its 444a term
and the projected −360a give 84a in 120 C₄₂. -/
theorem half (htest : test false = true) (f : Stationary w s t a b l m)
    (hs : s = -1) (hr : w.index u.k = 1/2) (hb : ¬u.present 2 2) : 7*a-36 = 0 := by
  have hb' : b = 0 := by
    by_contra hn
    have ht := f.pair.mb hn
    rw [show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div]] at ht
    linarith
  have hl : l = 0 := by by_contra hn; linarith [f.ml hn]
  have hm : m = 0 := by by_contra hn; linarith [f.mm hn]
  subst b l m
  have h₁ : AtValue w (u.cosMode 3 1/(u.k^4*1)) (Complex.I*(u.n^3*0)) := f.fit.hl
  have h₂ : AtValue w (u.cosMode 3 3/(u.k^4*1)) (Complex.I*(u.n^3*0)) := f.fit.hm
  rw [mul_one] at h₁ h₂
  have g : Data w false s t a 0 0 := ⟨f.fit,hb,by simp,h₁,h₂,fun h => ⟨hs,f.pair.ma h⟩,by simp⟩
  have hp := g.read htest
  have hn := f.reverse_eq hs Stationary.pilot_leading Stationary.third_leading
    Stationary.Reverse.verified
  rw [hr] at hn
  push_cast at hn
  linear_combination 2*hp+hn/12

end QS.ClockCurve.Curve.LeadingMatch
