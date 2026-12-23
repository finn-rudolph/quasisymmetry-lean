module

public import QS.Proofs.MixedArcGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Leading rotation when the angular variables exceed their ordinary weights. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Orbit

variable {s : Scale K} {c : Profile} {w iw m f x y T J : K} (p : Orbit s c w iw m f x y T J)

include p

variable (hp : 0 < s.δ)
include hp

theorem j_growth : s.Growth 3 0 J := by
  have h4 := s.real (4:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h4
  rw [p.flow.J_def,div_eq_mul_inv]
  exact ((((s.real _).mul p.W).mul p.M).neg.mul h4)

theorem dx : s.Lead 2 1 (s.v.D x) (-(T*y)) := by
  have h4 := s.real (4:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h4
  refine ⟨(p.H.mul p.Y).neg, ?_⟩
  rw [p.flow.dx,div_eq_mul_inv,div_eq_mul_inv,show
    (2*y-T)*y-w*4⁻¹+J*x*(x^2+y^2)⁻¹ - -(T*y) =
      2*y*y-w*4⁻¹+J*x*(x^2+y^2)⁻¹ by ring]
  exact (((((s.num 2).mul p.Y).mul p.Y).sub (p.W.mul h4)).add
    (((p.j_growth hp).mul p.X).mul p.R)).drop hp 2 1 (by decide) (by decide) (by decide)

theorem dy : s.Lead 2 1 (s.v.D y) (T*x) := by
  refine ⟨p.H.mul p.X, ?_⟩
  rw [p.flow.dy,div_eq_mul_inv,show
    (T-2*y)*x+J*y*(x^2+y^2)⁻¹ - T*x = J*y*(x^2+y^2)⁻¹-2*y*x by ring]
  exact ((((p.j_growth hp).mul p.Y).mul p.R).sub (((s.num 2).mul p.Y).mul p.X)).drop hp
    2 1 (by decide) (by decide) (by decide)

theorem dg : s.Thin 3 1 (s.v.D (x^2+y^2)) := by
  have hi2 := s.real (2:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at hi2
  rw [p.flow.dG,div_eq_mul_inv]
  exact (((s.num 2).mul (p.j_growth hp)).sub ((p.W.mul p.X).mul hi2)).drop hp
    3 1 (by decide) (by decide) (by decide)

theorem dt_top : s.Lead 2 2 (s.v.D T) (fa s.v.D c w m x y * (x^2+y^2)⁻¹) := by
  have hi2 := s.real (2:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at hi2
  have hL := ((p.W.mul p.M).mul p.Y).sub (p.X.mono 4 0 (by decide) (by decide))
  have hN := ((s.real (3*c.e/2)).mul hL).mono 4 1 (by decide) (by decide)
  have hK := (((p.W.mul p.Y).mul p.R).mul hi2).mono 1 1 (by decide) (by decide)
  have hF := (p.j_growth hp).mul (((s.num 2).mul p.H).add hK)
  have hr := (hN.add hF).drop hp 4 2 (by decide) (by decide) (by decide)
  rw [p.dt, div_eq_mul_inv (w*y*(x^2+y^2)⁻¹),sub_sub]
  exact (((p.A.lead.sub hr.lead).mul p.R.lead).congr (by ring))

theorem da_small : s.Thin 5 3 (s.v.D (fa s.v.D c w m x y)) := by
  have hr := (s.real (c.higher 2 2/2)).mono 2 0 (by decide) (by decide)
  have hm := (((s.real (3*c.higher 1 3)).mul p.M).mul
    (s.real (2:ℝ)⁻¹)).mono 2 0 (by decide) (by decide)
  have hm' := (s.real (3*c.higher 0 4)).mul (p.M.pow 2)
  have hw := (p.W.mul (s.real (2*c.I+c.P/2-1/2))).mono 3 0 (by decide) (by decide)
  have hu := (s.real (c.I^2)).mono 3 0 (by decide) (by decide)
  have he := (((((s.num 2).mul p.W).mul p.Y).add hw).sub hu).add
    (((p.X.pow 2).add (p.Y.pow 2)).mono 3 0 (by decide) (by decide))
  have hterm := ((s.real c.e).mul he).mul (s.real (4:ℝ)⁻¹)
  rw [p.h.da]
  exact (((p.W.mul ((hr.add hm).add hm')).add
    (((s.real (3*c.higher 0 4)).mul p.V).mono 4 0 (by decide) (by decide))).add
    (hterm.mono 4 0 (by decide) (by decide))).drop hp 5 3 (by decide) (by decide) (by decide)

theorem dx₂ : s.Lead 3 2 (s.v.D (s.v.D x))
    (-(fa s.v.D c w m x y * (x^2+y^2)⁻¹*y+T*(T*x))) := by
  apply (p.dx hp).deriv.trans
  rw [s.v.hd.neg,s.v.hd.mul]
  exact (((p.dt_top hp).mul p.Y.lead).add (p.H.lead.mul (p.dy hp))).neg

theorem dy₂ : s.Lead 3 2 (s.v.D (s.v.D y))
    (fa s.v.D c w m x y * (x^2+y^2)⁻¹*x+T*(-(T*y))) := by
  apply (p.dy hp).deriv.trans
  rw [s.v.hd.mul]
  exact ((p.dt_top hp).mul p.X.lead).add (p.H.lead.mul (p.dx hp))

theorem kinetic : s.Lead 5 3
    (s.v.D x*s.v.D (s.v.D x)+s.v.D y*s.v.D (s.v.D y)) (T*fa s.v.D c w m x y) := by
  apply (((p.dx hp).mul (p.dx₂ hp)).add ((p.dy hp).mul (p.dy₂ hp))).congr
  have hg := p.hg.ne
  field_simp
  ring

end Orbit

end
end QS.RankMixed.MixedArc
