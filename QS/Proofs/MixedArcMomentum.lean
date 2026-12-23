module

public import QS.Proofs.MixedArcRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Solving the leading kinetic part of row 31. Its first derivative forces the shifted angular momentum to lose its leading weight. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Orbit

variable {s : Scale K} {c : Profile} {w iw m f x y T J : K} (p : Orbit s c w iw m f x y T J)

include p

theorem norm_d :
    s.v.D (x^2+y^2) = -(w*(x+algebraMap ℝ K c.e*m))/2 := by
  rw [p.flow.dG, p.flow.J_def]
  ring

theorem p31_eq :
    p31 (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y) =
      16*(s.v.D x*s.v.D (s.v.D x) + s.v.D y*s.v.D (s.v.D y)) +
        (8/3)*s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m))) := by
  have h := congrArg s.v.D (congrArg s.v.D p.norm_d)
  simp only [s.v.hd.div_ofNat,s.v.hd.neg] at h
  rw [show (8/3)*s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m))) =
    -(16/3)*s.v.D (s.v.D (s.v.D (x^2+y^2))) by linear_combination (16/3)*h]
  simp only [p31,Function.iterate_succ_apply',Function.iterate_zero_apply,
    s.v.hd.add,s.v.hd.sq,s.v.hd.mul,s.v.hd.ofNat,s.v.hd.zero]
  ring

theorem p43_eq :
    p43 (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y) =
      (20/3)*s.v.D (s.v.D (s.v.D x*s.v.D (s.v.D x) + s.v.D y*s.v.D (s.v.D y))) +
        (5/9)*s.v.D (s.v.D (s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m))))) := by
  have h := congrArg s.v.D (congrArg s.v.D (congrArg s.v.D (congrArg s.v.D p.norm_d)))
  simp only [s.v.hd.div_ofNat,s.v.hd.neg] at h
  rw [show (5/9)*s.v.D (s.v.D (s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m))))) =
    -(10/9)*s.v.D (s.v.D (s.v.D (s.v.D (s.v.D (x^2+y^2))))) by linear_combination (10/9)*h]
  simp only [p43,Function.iterate_succ_apply',Function.iterate_zero_apply,
    s.v.hd.add,s.v.hd.sq,s.v.hd.mul,s.v.hd.ofNat,s.v.hd.zero,
    zero_mul,mul_zero,zero_add,add_zero]
  ring

variable (hp : 0 < s.δ)
include hp

theorem balance :
    s.Thin 5 2 (16*(s.v.D x*s.v.D (s.v.D x) + s.v.D y*s.v.D (s.v.D y)) - 6*w^2*drift c m f +
      ((8/3)*s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m))) +
        w*h31 iw (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y))) := by
  have h := ((p.inputs.r31_part c (f := f)).thin rfl hp).neg.mul p.W
  rw [p.h.r31,p.p31_eq] at h
  convert h using 1 <;> try rfl
  linear_combination -(16*(s.v.D x*s.v.D (s.v.D x) + s.v.D y*s.v.D (s.v.D y)) +
    (8/3)*s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m)))) * p.h.inv

theorem first_balance :
    s.Thin 5 3 (16*(T*fa s.v.D c w m x y)-6*w^2*drift c m f) := by
  have hr := (p.balance hp).growth
  have h3 := s.real (3:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h3
  have hq := (p.W.mul (p.X.add ((s.real c.e).mul p.M))).deriv.deriv
  have hl := (((s.num 8).mul h3).mul hq).add (p.W.mul p.hh)
  rw [← div_eq_mul_inv] at hl
  have h := (hr.sub hl).drop hp 5 3 (by decide) (by decide) (by decide)
  rw [add_sub_cancel_right] at h
  have e := (p.kinetic hp).err.mul (s.num 16)
  convert h.sub e using 1
  ring

theorem dBwin :
    s.Thin 6 4 (s.v.D (6*w^2*drift c m f)) := by
  rw [s.v.hd.mul, s.v.hd.mul, s.v.hd.ofNat, zero_mul, zero_add, s.v.hd.sq]
  have h1 := ((s.num 6).mul (((s.num 2).mul p.W).mul p.dW)).mul p.B
  have h2 := ((s.num 6).mul (p.W.pow 2)).mul p.dB
  exact (h1.add (h2.mono 6 3 (by decide) (by decide))).drop hp 6 4
    (by decide) (by decide) (by decide)

theorem a_small : s.Thin 4 2 (fa s.v.D c w m x y) := by
  have e := (p.first_balance hp).deriv
  rw [s.v.hd.sub, s.v.hd.mul, s.v.hd.ofNat, zero_mul,zero_add,s.v.hd.mul] at e
  have r := (p.dt_top hp).err.mul p.A
  have t := ((p.da_small hp).mul p.H).add r
  have eq := (e.add (p.dBwin hp)).sub (t.mul (s.num 16))
  have h : s.Thin 6 4 (16*(x^2+y^2)⁻¹*fa s.v.D c w m x y^2) := by
    convert eq using 1 <;> try rfl
    ring
  apply Scale.thin_of _ (p.da_small hp)
  rcases p.ha.cases with ha|ha
  · exact ha
  have ht := ((s.v.num 16).mul p.hg.inv).mul (ha.pow 2)
  exact (ht.absurd (h.small.mono (by norm_num [Scale.wt]; linarith))).elim

theorem t_flat : s.Thin 2 2 (s.v.D T) := by
  have h := (p.dt_top hp).err.add ((p.a_small hp).mul p.R)
  rwa [sub_add_cancel] at h

theorem b_small : s.Thin 1 3 (drift c m f) := by
  have h := (((p.a_small hp).mul p.H).mul (s.num 16)).sub (p.first_balance hp)
  have he : s.Thin 5 3 (6*w^2*drift c m f) := by convert h using 1 <;> ring
  apply Scale.thin_of _ (p.dB.drop hp 2 4 (by decide) (by decide) (by decide))
  exact (he.small.cancel ((s.v.num 6).mul (p.hw.pow 2))).mono (by norm_num [Scale.wt]; linarith)

end Orbit

end
end QS.RankMixed.MixedArc
