module

public import QS.Lib.ClockOrdinaryPoleLinear
public import QS.Lib.ClockCurveExclusionProfiles
public import QS.Lib.ClockCurveExclusionReal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three possible shifts at linear tilt. In either bounded
spin case the first oscillator has zero multiplier. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Linear

open Pressure
open scoped ComplexConjugate

variable {u : Curve} {v : Place} {r y a : ℂ}

theorem negative (hb : u.B = 0) (hr : r^2 = -1/9) (he : profile u 1 r 0 a = 0) :
    u.C₀ = (324*u.Δ^2 + 234*u.Δ + 79)/162 := by
  rw [profile,hb,show r^4 = (r^2)^2 by ring,hr] at he
  linear_combination -he/6

theorem positive (hb : u.B = 0) (hr : r^2 = 5/583) (he : profile u 1 r 0 a = 0)
    (hd : u.d₀ = 8+20*(0:ℂ)^2+80*r^2) : u.linear := by
  rw [profile,hb,show r^4 = (r^2)^2 by ring,hr] at he
  constructor
  · rw [hd,hr]
    norm_num
  linear_combination -he/6

theorem divergent (hb : u.B = 0) (hr : r^2 = -3711/57904) (hy : y^2 = 29/16 - 4*r^2)
    (he : profile u 1 r y 0 = 0) :
    u.C₀ = (173712*u.Δ^2 - 1834833*u.Δ + 10436082)/86856 := by
  rw [profile,hb,show r^4 = (r^2)^2 by ring,show y^4 = (y^2)^2 by ring,hy,hr] at he
  linear_combination -he/6

theorem table (h : LinearTilt u v r y) (hc : checks = true) (ha : ¬u.present 1 1)
    (hb : u.B = 0) (hp : u.C₂₁ = 0) : u.OrdinaryTable := by
  obtain ⟨_,ho,hd,a,hn,he⟩ := obtain_rows h hc
  refine ⟨hb,hp,Or.inr ?_⟩
  rcases ho with ⟨hr,rfl⟩|⟨hr,rfl⟩|⟨hr,hy⟩
  · exact Or.inl ⟨by rw [hd,hr]; norm_num,negative hb hr he⟩
  · exact Or.inr (Or.inl (positive hb hr he hd))
  have hz : u.cosMode 1 1 = 0 :=
    (inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) ha).1
  rw [hz] at hn
  have ha₀ : a = 0 := hn.eq (Near.zero.mpr (Or.inl rfl))
  subst a
  exact Or.inr (Or.inr ⟨by rw [hd,hy]; ring,divergent hb hr hy he⟩)

/-- The negative root cannot occur under the logarithmic comparison.
The real part gives a positive quadratic even before proving B = 0. -/
theorem negative_false {t L : ℂ} (ht : u.Coeff t L)
    (hr : r^2 = -1/9) (he : profile u 1 r 0 a = 0) : False := by
  have hc : u.C₀ = (324*u.Δ^2 + 234*u.Δ + 79)/162 - u.B^2 := by
    rw [profile,show r^4 = (r^2)^2 by ring,hr] at he
    linear_combination -he/6
  have hf := ht.profile
  rw [hc,g] at hf
  have hs := congrArg (starRingEnd ℂ) hf
  have hb : conj u.B = u.B := Complex.conj_ofReal _
  have hx : conj u.Δ = u.Δ := by rw [Curve.Δ,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]
  have hl : conj u.C₂₁ = u.C₂₁ := Complex.conj_ofReal _
  simp only [map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,map_div₀,map_neg,
    Complex.conj_I,hb,hx,hl] at hs
  have hh : 50*(-(u.Δ+1/2)/3)^2 + 2*(-(u.Δ+1/2)/3) + 16/27 + 4/9*u.B^2 = 0 := by
    linear_combination (hf+hs)/2 + 58/9*u.B^2*Complex.I_sq
  let z : ℝ := -((u.d.profiles.b 0 2-u.d.profiles.b 2 0)+1/2)/3
  have hq : 50*z^2+2*z+16/27+4/9*(u.d.profiles.b 1 1)^2 = 0 := by
    apply Complex.ofReal_injective
    unfold z
    push_cast
    exact hh
  nlinarith [sq_nonneg (50*z+1),sq_nonneg (u.d.profiles.b 1 1)]

end Linear

end

end QS.ClockCurve.Curve.OrdinaryPole
