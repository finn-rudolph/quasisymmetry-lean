module

public import QS.Lib.ClockOrdinaryPoleDivergentProfile
public import QS.Lib.ClockOrdinaryPoleDivergentSound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Application of the divergent comparison. Only the leading profile at infinity is used. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

open Pressure Eliminate

variable {u : Curve} {v : Place} {h : OrdinaryPole u v} {r s t L : ℂ}

theorem inputs (w : Approx h r r s 6) (hr : r^2 = -3711/57904) (hs : s^2 = 119795/57904)
    (hd : u.d₀ = 177/4) (hp : piProfile u = 0) (hf : u.Coeff t L) (hg : guards = true) :
    Inputs (coordinates w) := by
  simp only [guards,Bool.and_eq_true_iff] at hg
  obtain ⟨⟨⟨hq,hc⟩,hm⟩,hn⟩ := hg
  obtain ⟨ha,hb⟩ := oscillator_D u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  obtain ⟨ha',hb'⟩ := oscillator_D u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  refine ⟨reality w hr hs,base_ok w hr hs,initial_ok w hd hp hf,final_ok w,
    ric_root w,row_root w hq u.four_rows.1.q,row_root w hc u.four_rows.1.c,
    row_root w hm (Code.low_eq u hp),fun j hj => row_root w hn u.four_rows.2 j (by omega),
    osc_root w 19 20 1 (by decide) (by decide) (by decide) (by decide) ?_,
    osc_root w 20 19 (-1) (by decide) (by decide) (by decide) (by decide) ?_,
    osc_root w 21 22 2 (by decide) (by decide) (by decide) (by decide) ?_,
    osc_root w 22 21 (-2) (by decide) (by decide) (by decide) (by decide) ?_⟩
  · rw [Int.cast_one]
    rw [Nat.cast_one] at ha
    exact ha
  · rw [Int.cast_neg,Int.cast_one,neg_mul,map_neg,neg_neg]
    rw [Nat.cast_one] at hb
    exact hb
  · norm_num only [Int.cast_ofNat,Nat.cast_ofNat] at ha' ⊢
    exact ha'
  · rw [Int.cast_neg,neg_mul,map_neg,neg_neg]
    norm_num only [Int.cast_ofNat,Nat.cast_ofNat] at hb' ⊢
    exact hb'

theorem exclude (g : OrdinaryPole u v)
    (hx : Near v (u.x/u.k) r) (hv : Near v (u.P/u.k) r) (hy : Near v (u.Y/u.k) s)
    (hr : r^2 = -3711/57904) (hs : s^2 = 119795/57904)
    (hd : u.d₀ = 177/4) (hp : piProfile u = 0) (hf : u.Coeff t L)
    (hfrac : fracTests = true) (hc : checkAll = true) : False := by
  have hn : r ≠ 0 := by intro hz; norm_num [hz] at hr
  obtain ⟨w⟩ := approximate g hx hv hy hn (no_variation hr hs hd hfrac)
  obtain ⟨hg,he⟩ := Bool.and_eq_true_iff.mp hc
  exact incompatible (inputs w hr hs hd hp hf hg) he

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
