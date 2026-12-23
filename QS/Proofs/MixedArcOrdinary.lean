module

public import QS.Proofs.MixedArcGrowth
public import QS.Data.MixedArcWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The exceptional term in the ordinary simultaneous pole. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Orbit

variable {s : Scale K} {c : Profile} {w iw m f x y T J : K} (p : Orbit s c w iw m f x y T J)

include p

theorem f_exact (he : c.e ≠ 0) (hv : 0 < c.higher 0 4) (hm : s.v.Exact m (-1))
    (hδ : s.δ = 0) : s.v.Exact f (-3) := by
  have hc := ((s.v.num 4).mul (s.v.real_ne hv.ne')).mul (hm.pow 3)
  have hl := ((s.v.num 3).bound.mul (s.v.real (c.higher 1 3))).mul (hm.bound.pow 2)
  have hf := (p.B.bound.mono (q := -2) (by norm_num [Scale.wt,hδ])).add
    (hl.mono (by norm_num))
  unfold drift at hf
  rw [sub_add_cancel] at hf
  have hr := hc.of_diff (hf.small (by norm_num [Scale.wt,hδ]))
  convert hr.of_mul (s.v.real_ne he) using 1
  norm_num

theorem simultaneous_false (he : c.e ≠ 0) (hv : 0 < c.higher 0 4) (hm : s.v.Exact m (-1))
    (hδ : s.δ = 0) : False := by
  have bound := (p.inputs.r42_part c (p.F he)).growth
  rw [p.h.r42] at bound
  have h1 := (((s.num 21).mul p.W).mul
    (p.Y.deriv.add ((((s.num 2).mul p.X).mul p.Y).mono 2 1 (by decide) (by decide)))).mul p.B
  have h2 := ((((s.num 24).mul (s.real c.I)).mul p.W).mul p.X).mul
    ((p.B.mono 2 3 (by decide) (by decide)).add
      ((((s.num 3).mul (s.real (c.higher 1 3))).mul (p.M.pow 2)).mono 2 3 (by decide) (by decide)))
  have h := bound.add ((h1.mono 5 5 (by decide) (by decide)).add
    (h2.mono 5 5 (by decide) (by decide)))
  simp only [Function.iterate_zero_apply, Function.iterate_one] at h
  rw [show ∀ a b : K, 0-(a-b)+a = b by intros; ring] at h
  have ex := ((((s.v.num 72).mul (s.v.real_ne hv.ne')).mul p.hw).mul hm).mul
    (p.f_exact he hv hm hδ)
  have := ex.le h.bound
  norm_num [Scale.wt,hδ] at this

end Orbit

end
end QS.RankMixed.MixedArc
