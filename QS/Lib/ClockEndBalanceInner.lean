module

public import QS.Lib.ClockEndBalanceInnerThird

/-! Eliminate strictly intermediate divergent spin. -/

public section

namespace QS.ClockCurve.Curve.Rates

variable {u : Curve} {w : EndPlace u} {s : ℚ} {a b : ℂ}

theorem Inner.impossible (h : Inner w a b) (hc : Coupled.test = true) (hn : Band.testN = true) :
    False := by
  obtain ⟨rfl,hr,hy,rfl,hv⟩ := h.rates hc
  obtain ⟨f,A,x,j,ht⟩ := (show Band.Fixed w from ⟨h,hr,hy,hv⟩).select
  exact ht.impossible hc hn

theorem no_inner (hc : Coupled.test = true) (hb : Band.testN = true) (h : Signed w s) (hn : u.Y ≠ 0) (hl : w.o u.Y < 0)
    (hi : w.o u.k < w.o u.Y) : False := by
  obtain ⟨a,b,f,hf⟩ := inner_data h hn hl hi
  obtain rfl := hf.inner_sign rfl
  exact Inner.impossible (show Inner w a b from ⟨h,hn,hl,hi,f,hf⟩) hc hb

end QS.ClockCurve.Curve.Rates
