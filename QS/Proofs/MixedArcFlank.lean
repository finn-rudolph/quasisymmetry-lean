module

public import QS.Proofs.MixedArcLineCoeff
public import QS.Proofs.MixedArcWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! When the coefficient B has a pole, the y contribution in row 31 controls D x. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux


structure Flank (s : Rise K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (B R : K) (b d : ℚ) : Prop where
  z : LineAt s.v I c w iw m f x y F B R (x/w^2)
  ey : s.v.Exact y (-b)
  rn : 0 ≤ s.r
  rb : s.r < b
  half : 1/2 < b
  hw : s.O 1 w
  hi : s.O (-1) iw
  hm : s.O (max 0 (b-1)) m
  hx : s.O s.r x
  hy : s.O b y
  dl : 1+s.r-2*b ≤ d
  dr : 3*s.r-2*b ≤ d
  dx : s.r-b ≤ d
  dh : d < s.r
  qd : 1+max 0 (b-1) ≤ 2*b+d
  q3 : 1+3*max 0 (b-1) ≤ 4*b-1+d
  q2 : 2*max 0 (b-1) ≤ 4*b-2+d

namespace Flank

variable {s : Rise K} {b : ℚ} (p : Flank s I c w iw m f x y F B R b d)
include p

theorem solved : s.v.D y = -(x*s.v.D x+w*(x+algebraMap ℝ K c.e*m)/4)*y⁻¹ := by
  have hn := norm_deriv s.v.hd p.z.s.sys.arc
  rw [s.v.hd.add,s.v.hd.sq,s.v.hd.sq] at hn
  have := p.ey.ne
  field_simp
  linear_combination 2*hn

theorem di : s.v.D iw = -2*x*iw := by
  rw [eq_inv_of_mul_eq_one_right p.z.s.sys.arc.inv,s.v.hd.inv p.z.s.sys.hw,p.z.s.sys.arc.dw]
  have := p.z.s.sys.hw
  field_simp

theorem dy : s.O (b+d) (s.v.D y) := by
  rw [p.solved,div_eq_mul_inv,mul_add]
  have h1 := ((p.hw.mul p.hx).up (p := 2*b+d) (by linarith [p.dl])).add
    ((p.hw.mul ((s.real c.e).mul p.hm)).up (by linarith [p.qd]))
  exact ((((p.hx.mul p.hx.next).up (p := 2*b+d) (by linarith [p.dr])).add
    ((h1.mul (fourthRate s)).up (by linarith))).neg.mul
    (p.hy.inv p.ey)).up (by linarith)

theorem inputs : RiseInputs s b d (max 0 (b-1)) w iw m
    (fun n => s.v.D^[n] x) (fun n => s.v.D^[n] y) := by
  refine ⟨p.rn,p.rb,p.half,p.dl,p.dr,p.dx,p.dh,le_max_left _ _,
    max_le (by linarith [p.half]) (by linarith),p.qd,p.q3,p.q2,p.hw,p.hi,p.hm,
    ?_,p.hy,?_⟩
  · intro n
    induction n with
    | zero => simpa using p.hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.next.up (by push_cast;linarith)
  · intro n
    induction n with
    | zero => simpa using p.dy
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.next.up (by push_cast;linarith)

theorem df : s.O (4*b-2+d+s.r) (s.v.D f) := by
  rw [p.z.s.sys.arc.df]
  exact p.inputs.rate c

theorem rem : s.O (4*b-1+d)
    (32*iw*x*y^4 + 6*algebraMap ℝ K c.e*w*f) := by
  have h := p.inputs.spin (f := f) c
  rw [p.z.s.sys.arc.r31,zero_add] at h
  exact h

theorem dx4 : s.O (d+s.r) (s.v.D x-4*x^2) := by
  have h1 := (p.rem.next.up (p := 4*b-1+d+s.r) (by linarith)).sub
    ((((s.num 2).mul p.hx).mul p.rem).up (by linarith))
  have h2 := h1.sub ((((((s.num 128).mul p.hi).mul p.hx).mul (p.hy.pow 3)).mul p.dy).up
    (by push_cast;linarith))
  have h3 := h2.sub (((((s.num 6).mul (s.real c.e)).mul p.hw).mul p.df).up (by linarith))
  have hb : s.O (4*b-1+d+s.r) (32*iw*y^4*(s.v.D x-4*x^2)) := by
    convert h3 using 1
    simp only [s.v.hd.add,s.v.hd.mul,s.v.hd.pow,s.v.hd.const,s.v.hd.ofNat,
      p.di,p.z.s.sys.arc.dw]
    push_cast
    ring
  have hg : s.O 0 (32:K)⁻¹ := by simpa only [map_inv₀,map_ofNat] using s.real (32:ℝ)⁻¹
  convert (((hb.mul hg).mul p.hw).mul ((p.hy.inv p.ey).pow 4)).up
    (p := d+s.r) (by push_cast;linarith) using 1
  have := p.ey.ne
  have hn := p.z.s.sys.hw
  rw [eq_inv_of_mul_eq_one_right p.z.s.sys.arc.inv]
  field_simp

end Flank

end
end QS.RankMixed.MixedArc
