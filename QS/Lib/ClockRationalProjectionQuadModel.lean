module

public import QS.Lib.ClockRationalProjectionQuad
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The orbit profile in the seven scalar variables. Only g and m
occur in denominators. In particular no pivot involving v and m
together is assumed nonzero. -/

public section

namespace QS.ClockCurve.Rational.Projection.Quad

open ActiveClock Packed

noncomputable section

theorem profile (g D L V J O : ℂ) (hg : g ≠ 0) (hL : V = 1-L/2)
    (hp : 6*(2*g-1)*(g+1)*L + (45*g+9)*D + 106*g^2 - 34*g + 4 -
      36*(g+1)*J + 18*O = 0) :
    -24*(2-g⁻¹)*(1+g⁻¹)*(1-V) + (-45 + -9*g⁻¹)*(g⁻¹ + -(g⁻¹*(1-2*D))) +
      -212 + 68*g⁻¹ + -8*(g⁻¹*g⁻¹) + 72*(1+g⁻¹)*(g⁻¹*J) = 36*(g⁻¹)^2*O := by
  rw [hL]
  field_simp
  linear_combination -4*hp

theorem chart_model (e : End) (D V m w u : ℂ)
    (ht : e.t = e.g) (hs : e.S = e.g*(1-2*V)) (hh : e.H = 4*m+1) (hd : e.D = D+3*e.g)
    (hu : u*e.g = 1)
    (hw : 4*m*w + -4*V + -8*V*m = u*(e.P.n*e.P.I₂))
    (hp : -24*(2-u)*(1+u)*(1-V) + (-45 + -9*u)*(u + -(u*(1-2*D))) +
      -212 + 68*u + -8*(u*u) + 72*(1+u)*(u*(e.P.n*e.P.I₂)) = 36*u^2*e.P.pp) :
    chart.Models (atScalars V m w u (u*(1-2*D)) (e.P.c12*u^2) (e.P.n*e.P.I₄*u^3))
      (base e.vars) (36*u^3) := by
  let x := atScalars V m w u (u*(1-2*D)) (e.P.c12*u^2) (e.P.n*e.P.I₄*u^3)
  have hW : val x W = u*(e.P.n*e.P.I₂) := by
    simp (disch := decide +kernel) only [W,prod,sm,val_times,val_collect,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fun k => var x k rfl,
      fun k => num x k rfl]
    norm_num [x,atScalars]
    linear_combination hw
  have hpp : val x pp = 36*u^2*e.P.pp := by
    simp (disch := decide +kernel) only [pp,prod,sm,Packed.sq,minus,val_neg,val_plus,
      val_times,hW,val_collect,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      fun k => var x k rfl,fun k => num x k rfl]
    norm_num [x,atScalars]
    linear_combination hp
  change chart.Models x _ _
  refine ⟨?_,?_⟩
  · simpa only [chart,Int.cast_ofNat,sm,x,atScalars] using (num x 36).mul (Change.raises (var x 3) 3)
  intro k hk
  simp only [chart,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    intro _
    simp (disch := decide +kernel) only [chart,prod,sm,unitH,minus,Packed.sq,raised,
      val_plus,val_neg,val_times,hW,hpp,fun k => var x k rfl,fun k => num x k rfl]
    norm_num [x,atScalars,base,End.vars,ht,hs,hh,hd]
    first | ring1 | linear_combination -36*u^2*hu |
      linear_combination -36*u^2*(1-2*V)*hu | linear_combination -108*u^2*hu

end
end QS.ClockCurve.Rational.Projection.Quad
