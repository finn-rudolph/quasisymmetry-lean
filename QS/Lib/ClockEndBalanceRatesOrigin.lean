module

public import QS.Lib.ClockEndBalanceRatesRead
public import QS.Lib.ClockEndBalanceRatesBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Construct the points used in the leading equations directly from
the given end place. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates

open ActiveClock Envelope LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}

structure Pair (w : EndPlace u) (y : Ser) (a b : ℂ) : Prop where
  ha : AtValue w (u.cosMode 1 1/u.K) (Complex.I*(u.n*a))
  ha' : AtValue w (u.sinMode 1 1/u.K) (u.n*a)
  hb : AtValue w (u.cosMode 2 2/(u.K*y)) (Complex.I*(u.n^2*b))
  hb' : AtValue w (u.sinMode 2 2/(u.K*y)) (u.n^2*b)
  ma : a ≠ 0 → 2*w.index u.k = 1
  mb : b ≠ 0 → 2*w.index u.k+w.index y = 2
  absent : b = 0 → 2*w.index u.k+w.index y = 2 → ¬u.present 2 2

def rapid (w : EndPlace u) (s : ℚ) (t a b : ℂ) : Point :=
  ⟨u,.fast,w.index u.k,s,w.index u.k,t,a,b,0,0⟩

def interior (w : EndPlace u) (s : ℚ) (a b : ℂ) : Point :=
  ⟨u,.inner,w.index u.k,s,w.index u.Y,1,a,b,0,0⟩

def finite (w : EndPlace u) (s : ℚ) (t a b l m : ℂ) : Point :=
  ⟨u,.bounded,w.index u.k,s,0,t,a,b,l,m⟩

structure Stationary (w : EndPlace u) (s : ℚ) (t a b l m : ℂ) : Prop where
  pair : Pair w 1 a b
  fit : (finite w s t a b l m).Fits w
  ml : l ≠ 0 → 4*w.index u.k = 1
  mm : m ≠ 0 → 4*w.index u.k = 3

variable (h : Signed w s)
include h

theorem pairs {y : Ser} (he : y ∈ u.E) (hn : y ≠ 0) (hl : w.o y ≤ 0) (hi : w.o u.k ≤ w.o y)
    (hy : u.Y/y ∈ w.reg) : ∃ a b, Pair w y a b := by
  obtain ⟨hf,hg⟩ := h.lower hy hn hi hl
  obtain ⟨a,h₁,h₂,h₃⟩ := w.normalized_mode h.hk (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) (d := 2) hf 1
  obtain ⟨b,h₄,h₅,h₆,h₇⟩ := w.second_value he hn hl h.hk hg
  rw [pow_one] at h₁ h₂
  exact ⟨a,b,h₁,h₂,h₄,h₅,by simpa only [Nat.cast_ofNat,Nat.cast_one] using h₃,h₆,h₇⟩

theorem fast_point (ht : AtValue w (u.Y/u.k) t) (f : Pair w u.k a b) :
    (rapid w s t a b).Fits w := by
  refine ⟨h,rfl,?_,f.ha,f.ha',f.hb,f.hb',?_,?_⟩
  · intro j
    have he : AtValue w (u.Y/u.k^1) t := by rwa [pow_one]
    have hh := he.scaled_iter 1 j u.state.2.2.2.2.2
    rw [Nat.cast_one,one_mul,pow_one] at hh
    change AtValue w _ ((Chart.fast.spin j).val _)
    rw [Chart.spin,Form.val,Cap.raised_val]
    exact hh
  · change AtValue w (0/(u.k^4*u.k)) (Complex.I*(u.n^3*0))
    simp only [zero_div,mul_zero,AtValue,map_zero,sub_zero]
    exact Or.inl rfl
  · change AtValue w (0/(u.k^4*u.k)) (Complex.I*(u.n^3*0))
    simp only [zero_div,mul_zero,AtValue,map_zero,sub_zero]
    exact Or.inl rfl

theorem fast_data (ht : AtValue w (u.Y/u.k) t) (hn : t ≠ 0) :
    ∃ a b, Pair w u.k a b ∧ Balance (w.index u.k) s (w.index u.k) t (t^2) a b := by
  obtain ⟨a,b,f⟩ := pairs h u.state.1 u.nk h.hk.le le_rfl ht.regular
  exact ⟨a,b,f,Point.fast_balance (fast_point h ht f) rfl hn f.ma f.mb⟩

theorem inner_point (hn : u.Y ≠ 0) (f : Pair w u.Y a b) :
    (interior w s a b).Fits w := by
  refine ⟨h,rfl,?_,f.ha,f.ha',f.hb,f.hb',?_,?_⟩
  · intro j
    have he : AtValue w (u.Y/u.Y) 1 := by
      rw [div_self hn]
      simpa only [map_one] using AtValue.fixed w 1
    have hh := he.ratio_iter u.state.2.2.2.2.2 u.state.2.2.2.2.2 hn j
    rw [mul_one] at hh
    change AtValue w _ ((Chart.inner.spin j).val _)
    rw [Chart.spin,Cap.raised_val]
    exact hh
  · change AtValue w (0/(u.k^4*u.Y)) (Complex.I*(u.n^3*0))
    simp only [zero_div,mul_zero,AtValue,map_zero,sub_zero]
    exact Or.inl rfl
  · change AtValue w (0/(u.k^4*u.Y)) (Complex.I*(u.n^3*0))
    simp only [zero_div,mul_zero,AtValue,map_zero,sub_zero]
    exact Or.inl rfl

theorem inner_data (hn : u.Y ≠ 0) (hl : w.o u.Y < 0) (hi : w.o u.k < w.o u.Y) :
    ∃ a b, Pair w u.Y a b ∧ Balance (w.index u.k) s (w.index u.Y) 1 0 a b := by
  obtain ⟨a,b,f⟩ := pairs h u.state.2.2.2.2.2 hn hl.le hi.le
    (by rw [div_self hn]; exact w.reg.one_mem)
  have hr : w.index u.Y < w.index u.k := (div_lt_div_right_of_neg w.pole).mpr hi
  exact ⟨a,b,f,Point.inner_balance (inner_point h hn f) ⟨rfl,hn,hl,hi⟩
    (w.positive hl) hr f.ma f.mb⟩

theorem stationary (hy : u.Y ∈ w.reg) (hd : stable 23 Level.d tailD = true) :
    ∃ t a b l m, Stationary w s t a b l m := by
  obtain ⟨t,ht⟩ := w.regular_value u.state.2.2.2.2.2 hy
  obtain ⟨a,b,f⟩ := pairs h (one_mem u.E) one_ne_zero w.law.one.le
    (by rw [w.law.one]; exact h.hk.le) (by rwa [div_one])
  obtain ⟨_,_,hl,hm⟩ := h.bounded_modes hy hd
  obtain ⟨l,hₗ,_,mₗ⟩ := w.normalized_mode h.hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1) hl 3
  obtain ⟨m,hₘ,_,mₘ⟩ := w.normalized_mode h.hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3) hm 3
  refine ⟨t,a,b,l,m,f,?_,by simpa only [Nat.cast_ofNat,Nat.cast_one] using mₗ,
    by simpa only [Nat.cast_ofNat] using mₘ⟩
  refine ⟨h,rfl,?_,f.ha,f.ha',f.hb,f.hb',?_,?_⟩
  · intro j
    change AtValue w (_/1) ((Chart.bounded.spin j).val _)
    rw [div_one,Chart.spin]
    have hh := ht.constant_iter j u.state.2.2.2.2.2
    split
    · rename_i he
      rw [ite_eq_left he] at hh
      exact hh
    · rename_i he
      rw [ite_eq_right he] at hh
      simp only [Cap.Boundary.nilSlot,ActiveClock.Form.val,Int.cast_neg,Int.cast_one,add_neg_cancel]
      exact hh
  · change AtValue w (u.cosMode 3 1/(u.k^4*1)) _
    rw [mul_one]
    exact hₗ
  · change AtValue w (u.cosMode 3 3/(u.k^4*1)) _
    rw [mul_one]
    exact hₘ

end

end QS.ClockCurve.Curve.Rates
