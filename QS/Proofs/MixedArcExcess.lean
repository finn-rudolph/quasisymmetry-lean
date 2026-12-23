module

public import QS.Proofs.MixedArcPure
public import QS.Data.MixedArcWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Cancel the fifth derivatives in row 43 with the kinetic equation. The remaining coefficient after the differentiated balance is −16xGT⁴/3. -/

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

theorem dBwin' :
    s.Thin 6 3 (s.v.D (6*w^2*drift c m f)) := by
  rw [s.v.hd.mul, s.v.hd.mul, s.v.hd.ofNat, zero_mul, zero_add, s.v.hd.sq]
  have h1 := (p.b_small hp).mul ((s.num 6).mul (((s.num 2).mul p.W).mul p.dW))
  have h2 := ((s.num 6).mul (p.W.pow 2)).mul p.dB
  rw [mul_comm (drift c m f)] at h1
  exact h1.add (h2.drop hp 6 3 (by decide) (by decide) (by decide))

theorem correction :
    s.Lead 5 2 ((8/3)*s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m))) +
        w*h31 iw (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y))
      (16*(x^2+y^2)*T^2*x) := by
  apply ((((s.ratio 8 3).lead.mul (p.norm₂ hp))).add (p.W.lead.mul (p.h31_top hp))).congr
  linear_combination 16*(x^2+y^2)*T^2*x * p.h.inv

theorem correction₂ :
    s.Lead 7 4 (s.v.D (s.v.D ((8/3)*s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m))) +
        w*h31 iw (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y))))
      (-(16*(x^2+y^2)*T^4*x)) := by
  have hg := (p.X.pow 2).add (p.Y.pow 2)
  have hu := ((s.num 16).mul hg).mul (p.H.pow 2)
  have h0 : s.Thin 5 3 (s.v.D (16*(x^2+y^2)*T^2)) := by
    rw [s.v.hd.mul,s.v.hd.mul,s.v.hd.ofNat,zero_mul,zero_add]
    have h₁ := ((p.dg hp).mul (s.num 16)).mul (p.H.pow 2)
    have h₂ := (p.flat₂ hp).mul ((s.num 16).mul hg)
    convert h₁.add h₂ using 1 <;> ring
  apply (p.correction hp).deriv.deriv.trans
  apply (hu.freeze₂ h0 p.X).trans
  exact (hu.lead.mul (p.rotX₂ hp)).congr (by ring)

theorem kinetic₂ :
    s.Lead 7 4 (s.v.D (s.v.D (s.v.D x*s.v.D (s.v.D x) + s.v.D y*s.v.D (s.v.D y))))
      ((x^2+y^2)*T^4*x) := by
  have e := (p.balance hp).deriv.deriv
  rw [s.v.hd.add,s.v.hd.add,s.v.hd.sub,s.v.hd.sub,s.v.hd.mul 16,
    s.v.hd.ofNat,zero_mul,zero_add,s.v.hd.mul 16,s.v.hd.ofNat,zero_mul,zero_add] at e
  have h16 := s.real (16:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h16
  have h := (((e.add (p.dBwin' hp).deriv).sub (p.correction₂ hp).err).mul h16)
  refine ⟨(((p.X.pow 2).add (p.Y.pow 2)).mul (p.H.pow 4)).mul p.X,?_⟩
  convert h using 1 <;> ring

theorem h43_top :
    s.Lead 7 4 (h43 (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y))
      (-12*(x^2+y^2)*T^4*x) := by
  have h1 := (((s.ratio 52 3).neg.lead.mul (p.rotX₄ hp)).mul (p.Y.pow 2).lead)
  have h2 := ((((s.num 76).lead.mul (p.rotX₃ hp)).mul p.Y.lead).mul (p.dy hp))
  have h3 := (((s.num 36).lead.mul (p.rotX₂ hp)).mul ((p.dy hp).pow 2))
  have h4 := ((((s.num 32).lead.mul (p.rotX₂ hp)).mul p.Y.lead).mul (p.rotY₂ hp))
  have h5 := ((((s.num 84).lead.mul (p.dx hp)).mul (p.dy hp)).mul (p.rotY₂ hp))
  have h6 := ((((s.ratio 112 3).lead.mul (p.dx hp)).mul p.Y.lead).mul (p.rotY₃ hp))
  have h7 := (((s.num 48).lead.mul ((p.dx hp).pow 2)).mul (p.rotX₂ hp))
  have h8 := (((s.ratio 184 3).mul p.X).lead.mul ((p.rotY₂ hp).pow 2))
  have h9 := ((((s.ratio 260 3).mul p.X).lead.mul (p.dy hp)).mul (p.rotY₃ hp))
  have h10 := ((((s.ratio 80 3).mul p.X).mul p.Y).lead.mul (p.rotY₄ hp))
  have h11 := (((s.ratio 88 3).mul p.X).lead.mul ((p.rotX₂ hp).pow 2))
  have h12 := ((((s.num 48).mul p.X).lead.mul (p.dx hp)).mul (p.rotX₃ hp))
  have h13 := (((s.ratio 28 3).mul (p.X.pow 2)).lead.mul (p.rotX₄ hp))
  have h := (((((h1.sub h2).sub h3).sub h4).add h5).add h6).add h7
  exact ((((((h.add h8).add h9).add h10).add h11).add h12).add h13).congr (by ring)

theorem excess (he : c.e ≠ 0) (hx : s.v.Exact x (-1)) : s.v.Small T (s.wt 1 1) := by
  have e := (p.inputs.r43_part c (p.F he)).thin rfl hp
  rw [p.h.r43,p.p43_eq] at e
  have h1 := ((s.ratio 20 3).lead.mul (p.kinetic₂ hp)).add
    ((s.ratio 5 9).lead.mul (p.norm₄ hp))
  have h2 := ((s.ratio 5 9).mul p.W).lead.mul (p.rotX₄ hp)
  have h3 := (p.b_small hp).mul (p.W.pow 2)
  rw [mul_comm (drift c m f)] at h3
  have h4 := p.X.deriv.add (((s.num 2).mul (p.X.pow 2)).mono 2 1 (by decide) (by decide))
  have h5 := ((h1.add (p.h43_top hp)).sub h2).sub (h3.mul h4).lead
  have h : s.Thin 7 4 ((-(16/3))*(x^2+y^2)*T^4*x) := by
    have hm := h5.congr (c := (-(16/3))*(x^2+y^2)*T^4*x) (by ring)
    have hf := e.neg
    rw [zero_sub,neg_neg] at hf
    have hg := hm.err
    have hf' : s.Thin 7 4 _ := hf
    have kill {a b : K} (ha : s.Thin 7 4 a) (hb : s.Thin 7 4 (a-b)) : s.Thin 7 4 b := by
      simpa only [sub_sub_cancel] using ha.sub hb
    exact kill hf' hg
  rcases p.ht.cases with hT | hT
  · exact hT
  have hh := ((((s.v.num 16).div (s.v.num 3)).neg.mul p.hg).mul (hT.pow 4)).mul hx
  exact (hh.absurd (h.small.mono (by norm_num [Scale.wt]; linarith))).elim

end Orbit

end
end QS.RankMixed.MixedArc
