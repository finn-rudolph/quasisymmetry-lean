module

public import QS.Lib.IndependentClockSupportGround
public import QS.Lib.IndependentClockExclusionSquareZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Hypotheses for the doubled-degree comparison. At full speed use the spin jet operator ∂ℓ−1.
For the last two equations apply the first variations in the independent quadratic variables. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry entry_add)
open Site Site.Fibre Site.Fibre.Watch PressurePlace PressurePlace.Face

noncomputable section

def line {M : Type} [Field M] (x : World M) (d k : ℕ) := entry x d 0 k

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a}
  {d j : ℕ} {x : World M}

structure Still (c : Chart a) (ep : u.EndPoint) : Prop extends Given c ep where
  full : ep.speed = 1
  zero : ep.spin = 0

theorem Still.shift_eq (g : Still c ep) : shift a = -1/2 := by
  have he := g.chi
  rw [g.full,g.zero,map_zero,map_one] at he
  linear_combination he/2

theorem Still.rows (g : Still c ep) : Rows c (ground a.bp) :=
  g.regular.rows g.tilt

theorem Still.deriv (g : Still c ep) (h : Fits (fromZ d) x) (k : ℕ) :
    entry (c.D x) d 0 k = entry x d 0 (k+1) := by
  rw [g.read h]
  simp [freq,g.full]

theorem Still.speed (g : Still c ep) (h : Fits (fromZ d) (c.y 5)) (hd : 0 < d) (k : ℕ) :
    Var (atZ hd) k (c.y 6) 0 (entry (c.y 5) d 0 (k+1)) := by
  rw [show c.y 6 = c.D (c.y 5) from (c.equations.speed 0 (by decide)).symm]
  exact ⟨Near.zero.mpr (g.act h),g.deriv h k⟩

theorem Still.next (g : Still c ep) (h : Fits (fromZ d) x) :
    let y := c.D x + (c.y 5-c.y 4)*x
    Fits (fromZ d) y ∧ line y d = Square.jet true (line x d) := by
  have he := g.err.neg
  rw [g.full,map_one,map_one] at he
  have hh := he.zmul h
  dsimp only
  rw [show (c.y 5-c.y 4)*x = -(c.y 4-c.y 5-1)*x - x by ring]
  refine ⟨(g.act h).add ((hh.zmono (by omega)).sub h),?_⟩
  funext k
  rw [line,entry_add,read_sub,g.deriv h,hh.early (by omega : d < 1+d) k]
  simp [Square.jet,line,sub_eq_add_neg]

theorem Still.jets (g : Still c ep) (h : Fits (fromZ d) (c.y 12)) :
    Fits (fromZ d) (c.y 13) ∧ Fits (fromZ d) (c.y 14) ∧
    line (c.y 13) d = Square.jet true (line (c.y 12) d) ∧
    line (c.y 14) d = Square.jet true (Square.jet true (line (c.y 12) d)) := by
  have h₁ := g.next h
  dsimp only at h₁
  rw [← show c.y 13 = c.D (c.y 12)+(c.y 5-c.y 4)*c.y 12 from
    c.equations.spin 0 (by decide)] at h₁
  have h₂ := g.next h₁.1
  dsimp only at h₂
  rw [← show c.y 14 = c.D (c.y 13)+(c.y 5-c.y 4)*c.y 13 from
    c.equations.spin 1 (by decide),h₁.2] at h₂
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

omit [CharZero M] in
theorem Fits.early_var (h : Fits (fromZ d) x) (hj : 0 < j) (hl : j < d) (k : ℕ) :
    Var (atZ hj) k x 0 0 := ⟨Near.zero.mpr (h.zmono hl.le),h.early hl k⟩

theorem Still.lower (g : Still c ep) (ht : Fits (fromZ d) (c.y 12))
    (hu : Fits (fromZ j) (c.y 5)) (hj : 0 < j) (hl : j < 2*d) (k : ℕ) :
    2*entry (c.y 5) j 0 (k+1)-6*entry (c.y 5) j 0 k = 0 := by
  rw [two_mul] at hl
  obtain ⟨hv,ha,_⟩ := g.jets ht
  have hq := Fits.out g.rows.q (show ¬(ground a.bp).J j 0 by change ¬(1:ℤ) ≤ 0;decide) k
  have hg := (ht.zmul ht).early_var hj hl k
  have hi := (hv.zmul hv).early_var hj hl k
  rw [← sq] at hg hi
  rw [Core.read_q (hu.var hj k) (g.speed hu hj k) hg ((ht.zmul hv).early_var hj hl k)
    ((ht.zmul ha).early_var hj hl k) hi] at hq
  simpa [Core.dq] using hq

theorem Still.curl (g : Still c ep) (ht : Fits (fromZ d) (c.y 12))
    (hu : Fits (fromZ (2*d)) (c.y 5)) (hd : 0 < d) (k : ℕ) :
    -6*(line (c.y 13) d k + line (c.y 14) d k) = 0 := by
  obtain ⟨hv,ha,_⟩ := g.jets ht
  have hc := Fits.out g.rows.curl (show ¬(ground a.bp).J d 0 by change ¬(1:ℤ) ≤ 0;decide) k
  rw [Core.read_c (hu.early_var hd (by omega) k) (g.speed (hu.zmono (by omega)) hd k)
    (ht.var hd k) (hv.var hd k) (ha.var hd k),g.shift_eq] at hc
  unfold Core.dc at hc
  unfold line
  linear_combination hc

theorem Still.twice (g : Still c ep) (ht : Fits (fromZ d) (c.y 12))
    (hu : Fits (fromZ (2*d)) (c.y 5)) (hd : 0 < d)
    (hh : Square.above 0 (line (c.y 12) d)) (k : ℕ) :
    let u := line (c.y 5) (2*d) k
    let du := line (c.y 5) (2*d) (k+1)
    let v := if k = 0 then (line (c.y 12) d 0)^2 else 0
    2*du-6*u+18*v = 0 ∧ (12-18*pressure a)*u+(54*pressure a-132)*v = 0 := by
  obtain ⟨hv,ha,hv',ha'⟩ := g.jets ht
  let V := line (c.y 12) d 0
  have et (l : ℕ) : entry (c.y 12) d 0 l = if l = 0 then V else 0 := by
    cases l with
    | zero => rfl
    | succ l => exact hh _ (by omega)
  have ev (l : ℕ) : entry (c.y 13) d 0 l = if l = 0 then -V else 0 := by
    change line (c.y 13) d l = _
    rw [hv']
    by_cases h : l = 0 <;> simp [Square.jet,line,et,h]
  have ea (l : ℕ) : entry (c.y 14) d 0 l = if l = 0 then V else 0 := by
    change line (c.y 14) d l = _
    rw [ha']
    simp [Square.jet,line,et]
  have hg := ht.zpair ht et et hd k
  have hp := ht.zpair hv et ev hd k
  have hw := ht.zpair ha et ea hd k
  have hi := hv.zpair hv ev ev hd k
  rw [← sq] at hg hi
  have hm : ¬(ground a.bp).J (2*d) 0 := by change ¬(1:ℤ) ≤ 0;decide
  have hq := Fits.out g.rows.q hm k
  have hm' := Fits.out g.rows.m hm k
  rw [Core.read_q (hu.var (by omega) k) (g.speed hu (by omega) k) hg hp hw hi] at hq
  rw [Core.read_m (hu.var (by omega) k) (g.speed hu (by omega) k) hg hp hw hi,g.shift_eq] at hm'
  unfold Core.dq at hq
  unfold Core.dm at hm'
  dsimp only [V,line] at *
  split_ifs at * <;> exact ⟨by linear_combination hq,by linear_combination hm'⟩

def flatProfile (a : p.Pair M) (i : ℕ) := if i = 4 then pressure a else 0

omit [CharZero M] in
theorem finite_line (x : World M) (d : ℕ) : ∃ k, Square.above k (line x d) := by
  obtain ⟨_,k,h⟩ := Expansion.support x d
  exact ⟨k,fun i hi => h 0 i (.inr hi.le)⟩

theorem Still.flat (g : Still c ep) :
    Square.Flat (flatProfile a) (line (c.y 12)) (line (c.y 5)) := by
  have hb (d : ℕ) (h : ∀ l < d, line (c.y 12) l = 0) : Fits (fromZ d) (c.y 12) :=
    Good.fromZ a.bp g.regular.spin (fun l hl i => congrFun (h l hl) i)
  have hv (d : ℕ) (h : ∀ l < d, line (c.y 5) l = 0) : Fits (fromZ d) (c.y 5) :=
    Good.fromZ a.bp g.regular.v (fun l hl i => congrFun (h l hl) i)
  refine ⟨?_,fun d => ⟨finite_line _ _,finite_line _ _⟩,?_,?_,?_⟩
  · have hs := g.starts.2
    rw [g.full,g.zero,map_zero,map_one,sub_self,map_zero,sub_zero,sub_zero] at hs
    exact ⟨funext (hs.2.early (by decide)),funext (hs.1.early (by decide))⟩
  · intro d ht j hj hl hu k
    rw [Square.stress_read]
    simpa [line] using g.lower (hb d ht) (hv j hu) hj hl k
  · intro d hd ht hu k
    have hh := g.curl (hb d ht) (hv _ hu) hd k
    obtain ⟨_,_,h₁,h₂⟩ := g.jets (hb d ht)
    rw [h₁,h₂] at hh
    rw [Square.curl_read]
    exact hh
  intro d hd ht hu hh
  have hh' := g.twice (hb d ht) (hv _ hu) hd hh
  constructor
  · intro k hk
    have hq := (hh' k).1
    rw [Square.stress_read]
    simpa only [ite_eq_right hk.ne',zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using hq
  intro hu'
  have hq := (hh' 0).1
  have hm := (hh' 0).2
  rw [hu' 1 (by decide),ite_eq_left rfl] at hq
  rw [ite_eq_left rfl] at hm
  dsimp only
  rw [Square.read Square.q_check (by rfl),Square.read Square.m_check (by rfl)]
  simp only [Square.qForm,Square.mForm,Square.flatArgs,Edge.prod,Edge.sum,Formula.val,val_power,
    Square.p,Square.u,Square.w,Square.t,Square.a,Square.b,Square.r,Square.e,Square.values,
    flatProfile,Bool.false_eq_true,↓reduceIte]
  push_cast
  exact ⟨by linear_combination hq,by linear_combination hm⟩

theorem Given.zero (g : Given c ep) (i : ℕ) (hi : 0 < i) : Quiet c i 0 := by
  by_cases hs : ep.speed = 1 → ep.spin ≠ 0
  · exact g.constant hs i hi
  push Not at hs
  have hh : Still c ep := ⟨g,hs.1,hs.2⟩
  obtain ⟨ht,hu⟩ := hh.flat.vanish
  refine ⟨fun k => ?_,fun k => congrFun (congrFun hu i) k,fun k => congrFun (congrFun ht i) k⟩
  have hx := Fits.out g.tilt (show ¬(ground a.bp).J i 0 by change ¬(1:ℤ) ≤ 0;decide) k
  rw [read_sub,← map_one scalar,read_scalar,ite_eq_right (by simp [hi.ne']),sub_zero] at hx
  exact hx

end
end QS.ClockExclusion.Support
