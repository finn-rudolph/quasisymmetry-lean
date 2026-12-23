module

public import QS.Proofs.PlaceMixtureLineChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the two K charts on an actual linear pole.
Only the values of the shared profiles are used from the fast pole. -/

public section

namespace QS.PressurePlace.LiftJet.Line.Mix

open Cert Formula Face Rows Pole Slope
open scoped LaurentSeries WithZero

variable {d : PressureData} {S : Set ℝ} {s : ℝ} {a : Orbit d S s}
    {v : Valuation (d.germField s) ℤᵐ⁰} {A t : ℂ} {u : Triple ℂ}

theorem select (l : Data a.curve v (d.germX s) (d.coord s 2) (d.coord s 3)
      (Lift.coefficients d s) A t u)
    (hf : FastProfile (delta d.profiles) (dCoef d.profiles) (Hcoef d.profiles) (Ccoef d.profiles))
    (h : K.Selected d.profiles (A^2) (d.profiles.n*t)) :
    ∃ b w, Slope.Given b (Lift.coefficients d s) A w := by
  let e := Lift.coefficients d s
  have B := l.chart.src
  have he : e 31 = e 29 := by
    have hc := B.chief
    norm_num [chiefParam,val,l.hb] at hc
    unfold e
    linear_combination hc/4
  have hE : e 27-e 25 = (delta d.profiles:ℂ) := by
    rw [delta,Complex.ofReal_sub]; rfl
  have hD : 2-4*e 25+2*e 27-e 37 = dCoef d.profiles := rfl
  have hH : e 32/e 2 = Hcoef d.profiles := rfl
  have hC : 3*e 25+4*e 30 = starCoef d.profiles := rfl
  have hT : e 28-e 30 = Ccoef d.profiles := rfl
  have hW : e 2*e 35 = Wcoef d.profiles := rfl
  have hn : e 2 = d.profiles.n := rfl
  obtain ⟨w,hw,hs⟩ := lift B l.hy 8
  have ht := hf.2
  change ∃ b w, Slope.Given b e A w
  rcases h with ⟨hy,h⟩ | ⟨hy,h⟩
  · have hN := h.size
    rw [h.height,h.dval] at ht
    refine ⟨.left,w,B.inv,B.na,?_,B.slot,l.hb,he,?_,?_,?_,?_,?_,?_,hw,hs⟩
    · norm_num [bot,Slope.top]; linear_combination 9*hy
    · rw [hE,h.delta]; norm_num [Slope.E,frac,val_sc,val,env,den]
    · rw [hD,h.dval]; norm_num [Slope.d,frac,val_sc,val,env,den]
    · rw [hH,h.height]; norm_num [H,frac,val_sc,val,env,den]
    · rw [hC,h.star]
      norm_num [C,frac,val_sc,val_subF,val,env,den,hW]; ring
    · rw [hT,ht]; norm_num [gap,frac,val_sc,val,env,den]
    norm_num [size,val_sc,val,env,hW]; rw [hn]; linear_combination hN
  have hN := h.size
  rw [h.height,h.dval] at ht
  refine ⟨.right,w,B.inv,B.na,?_,B.slot,l.hb,he,?_,?_,?_,?_,?_,?_,hw,hs⟩
  · norm_num [bot,Slope.top]; linear_combination 583*hy
  · rw [hE,h.delta]; norm_num [Slope.E,frac,val_sc,val,env,den]
  · rw [hD,h.dval]; norm_num [Slope.d,frac,val_sc,val,env,den]
  · rw [hH,h.height]; norm_num [H,frac,val_sc,val,env,den]
  · rw [hC,h.star]
    norm_num [C,frac,val_sc,val_subF,val,env,den,hW]; ring
  · rw [hT,ht]; norm_num [gap,frac,val_sc,val,env,den]
  norm_num [size,Slope.guard,val_sc,val,env,hW]; rw [hn]; linear_combination hN

end QS.PressurePlace.LiftJet.Line.Mix
