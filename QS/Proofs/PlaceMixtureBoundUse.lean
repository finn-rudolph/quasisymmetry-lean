module

public import QS.Proofs.PlaceMixtureP
public import QS.Proofs.PlaceMixtureBoundSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scalar input to the bounded half-speed test. The trace here includes all of Q,C,M
and Riccati through h⁵ in z = 1/k, where h = z². The unknown t at
the bounded pole remains free. -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries

open LiftJet Line Taylor Taylor.Bounded Face Rows
open scoped LaurentSeries WithZero

noncomputable section

structure Jet (p : PressureProfiles) (e : ℕ → ℂ) (j t : ℂ) (s : Series) : Prop where
  inv : e 2*e 3 = 1
  slot : e 34 = e 32*(e 3)^2
  hj : j^2 = -1
  hb : e 26 = 0
  gap : e 27 = e 25
  c03 : e 31 = e 29
  c30 : e 28-e 30 = 1/12
  n : e 2 = p.n
  d : 2-4*e 25+2*e 27-e 37 = dCoef p
  H : e 32/e 2 = Hcoef p
  W : e 2*e 35 = Wcoef p
  C : 3*e 25+4*e 30 = starCoef p
  B : e 25 = p.b 2 0
  F : e 2*e 36 = iFour p
  head : s 0 = init e j t
  rows : Solves e s 10

theorem Input.jet {d : PressureData} {S : Set ℝ} {s : ℝ} {a : Orbit d S s}
    {v : Valuation (d.germField s) ℤᵐ⁰} {j : ℂ} (l : Input a v j) :
    ∃ t u, Jet d.profiles (constants d s) j t u := by
  let e := constants d s
  obtain ⟨t,ht⟩ := a.curve.residue l.place l.bounded
  have i := inputs a l.place l.pole
  have hb : e 26 = 0 := by
    change (d.profiles.b 1 1 : ℂ) = 0
    rw [l.b11,Complex.ofReal_zero]
  have he := l.half.1
  have hg : e 27 = e 25 := by
    unfold delta at he
    rw [Complex.ofReal_sub] at he
    exact sub_eq_zero.mp he
  have hc : e 28-e 30 = 1/12 := l.half.2
  have hL := l.speed.add l.tilt
  rw [sub_add_cancel] at hL
  have hp : HasLimit v (d.coord s 2) (j*d.profiles.n*(1/2)) := by
    convert hL using 1; ring
  have hS := (a.shifts_aux l.place l.pole (l.speed.reg l.place) l.bounded
    l.b11 l.hj l.tilt hp (by rw [he]; ring)).1
  change e 28-e 30+j*(e 29-e 31) = _ at hS
  have hj : j ≠ 0 := by intro hh; have := l.hj; rw [hh] at this; norm_num at this
  have h₃ : e 31 = e 29 := by
    apply mul_left_cancel₀ hj
    linear_combination hc-hS
  have src : Source a.curve v (d.germX s) (d.coord s 2) (d.coord s 3) e j t :=
    ⟨l.place,l.pole,i.motion,i.inv,i.slot,l.hj,hb,hg,l.tilt,l.speed,ht,i.q,i.C,i.m⟩
  obtain ⟨u,h₀,hr⟩ := src.series 10
  exact ⟨t,u,i.inv,i.slot,l.hj,hb,hg,h₃,hc,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h₀,hr⟩

end
end QS.PressurePlace.Pole.HalfSeries
