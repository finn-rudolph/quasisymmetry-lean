module

public import QS.Proofs.MixedArcLastScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Combine the retained terms of R42 with four y times the derivative of R31, then remove the remaining f term. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

namespace Large

variable (z : Large v I c w iw m f x y F 1)
include z


theorem d31 :
    v.Small (v.D (32*algebraMap ℝ K c.e*m*y^2+160*iw*y^3*v.D y-
      32*iw*x*y^4-6*algebraMap ℝ K c.e*w*f)) (-2) := by
  have h := z.inputs.r31_sum c
  rw [z.s.sys.arc.r31,zero_sub] at h
  have h0 := z.s.field
  have me := F.algebraMap_mem c.e
  have mi := z.s.miw
  have my := h0.my
  apply z.slow
  · exact sub_mem (sub_mem (add_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 32) me)
      h0.mm) (pow_mem my 2)) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 160) mi)
      (pow_mem my 3)) (h0.deriv _ my))) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 32)
      mi) h0.mx) (pow_mem my 4))) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 6) me) h0.mw) h0.mf)
  · simpa using h.neg

-- This is an identity in jets up to order two, prior to any cancellation
-- with the prescribed derivative row.
set_option maxHeartbeats 1100000 in
theorem combined :
    v.Small (-(544/3)*algebraMap ℝ K c.e*y^3-(758/3)*algebraMap ℝ K c.e*iw*y^4-
      (1120/3)*iw*y^4*v.D (v.D y) -24*algebraMap ℝ K c.e*w*y*v.D f+
        128*algebraMap ℝ K c.e*y^3*v.D m) (-3) := by
  have hr := z.inputs.r42_sum c
  have hf := z.inputs.r31_sum c
  rw [z.s.sys.arc.r42,zero_sub] at hr
  rw [z.s.sys.arc.r31,zero_sub] at hf
  have h0 := (hr.neg.add ((((v.num 4).bound.mul z.hy.bound).mulS z.d31).mono
    (by norm_num))).add (((z.bounded.mul z.hy.bound).mulS hf).mono (by norm_num))
  have h1 := ((((((v.num 256).bound.mul (v.real c.e)).mul z.s.hm.bound).mul
    (z.hy.bound.pow 2)).mul z.dy0).small (q := -3) (by norm_num))
  have h2 := (((((v.num 1920).bound.mul z.s.hiw.bound).mul (z.hy.bound.pow 3)).mul
    (z.dy0.pow 2)).small (q := -3) (by norm_num))
  have h3 := ((((((v.num 1952).bound.mul z.s.hiw.bound).mulS z.vanish).mul
    (z.hy.bound.pow 4)).mul z.dy0).mono (q := -3) (by norm_num))
  have h4 := ((((((v.num 32).bound.mul (v.real c.e)).mul z.s.hm.bound).mulS z.vanish).mul
    (z.hy.bound.pow 3)).mono (q := -3) (by norm_num))
  convert (((h0.sub h1).sub h2).add h3).add h4 using 1
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,v.hd.add,v.hd.sub,
    v.hd.mul,v.hd.pow,v.hd.ofNat,v.hd.const,z.di,z.s.sys.arc.dw]
  push_cast
  ring

end Large

end
end QS.RankMixed.MixedArc
