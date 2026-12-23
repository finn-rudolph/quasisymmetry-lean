module

public import QS.Proofs.MixedArcWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Differentiating the solved R31 gives Dx ≈ 4x², with bounds on all derivatives of the error. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}

namespace Window

variable (p : Window s I c w iw m f x y F b d)
include p


theorem dx4 : s.O (d+s.r) (s.v.D x-4*x^2) := by
  have h1 := (p.rem.next.up (p := 4*b-1+d+s.r) (by linarith)).sub
    ((((s.num 2).mul p.hx).mul p.rem).up (by linarith))
  have h2 := h1.sub ((((((s.num 128).mul p.hi).mul p.hx).mul (p.hy.pow 3)).mul p.dy).up
    (by push_cast;linarith))
  have h3 := h2.sub (((((s.num 6).mul (s.real c.e)).mul p.hw).mul p.df).up (by linarith))
  have hb : s.O (4*b-1+d+s.r) (32*iw*y^4*(s.v.D x-4*x^2)) := by
    convert h3 using 1
    simp only [s.v.hd.add,s.v.hd.mul,s.v.hd.pow,s.v.hd.const,s.v.hd.ofNat,
      p.z.di,p.z.s.sys.arc.dw]
    push_cast
    ring
  have hg : s.O 0 (32:K)⁻¹ := by simpa only [map_inv₀,map_ofNat] using s.real (32:ℝ)⁻¹
  convert (((hb.mul hg).mul p.hw).mul ((p.hy.inv p.z.hy).pow 4)).up
    (p := d+s.r) (by push_cast;linarith) using 1
  have := p.z.hy.ne
  have hn := p.z.s.sys.hw
  rw [eq_inv_of_mul_eq_one_right p.z.s.sys.arc.inv]
  field_simp

theorem dx32 : s.O (d+2*s.r) (s.v.D (s.v.D x)-32*x^3) := by
  have h := (p.dx4.next.up (p := d+2*s.r) (by linarith)).add
    ((((s.num 8).mul p.hx).mul p.dx4).up (by linarith))
  convert h using 1
  rw [s.v.hd.sub,s.v.hd.mul,s.v.hd.ofNat,s.v.hd.sq]
  ring

theorem angular (j : ℚ) (hj : 1 ≤ j) (hr : 2*s.r ≤ j) :
    s.O (b+d+j) (fa s.v.D c w m x y+y*(40*x^3+w*x)) := by
  have h1 := ((p.hx.mul p.dy.next).up (p := b+d+j) (by linarith)).sub
    ((p.hy.mul p.dx32).up (by linarith))
  have h2 := (h1.sub (((((s.num 2).mul p.hx).mul p.hy).mul p.dx4).up (by linarith))).add
    ((((s.num 2).mul (p.hx.pow 2)).mul p.dy).up (by push_cast;linarith))
  have h3 := (h2.add (((p.hw.mul p.dy).mul (fourthRate s)).up (by linarith))).sub
    (((((s.num 3).mul (s.real c.e)).mul p.hx).mul (halfRate s)).up (by linarith [p.dx]))
  convert h3 using 1
  rw [p.z.shear]
  ring

theorem da (j : ℚ) (hj : 1 ≤ j) (hr : 2*s.r ≤ j) :
    s.O (b+d+j+s.r) (fφ c w iw m x y+y*(480*x^4+6*w*x^2)) := by
  have h1 := (p.angular j hj hr).next
  have h2 := h1.sub ((p.dy.mul ((((s.num 40).mul (p.hx.pow 3)).up
    (p := s.r+j) (by push_cast;linarith)).add ((p.hw.mul p.hx).up (by linarith)))).up
    (by linarith))
  have h3 := h2.sub (((p.hy.mul ((((s.num 120).mul (p.hx.pow 2)).up
    (p := j) (by push_cast;linarith)).add (p.hw.up hj))).mul p.dx4).up (by linarith))
  convert h3 using 1
  simp only [s.v.hd.add,s.v.hd.mul,s.v.hd.pow,s.v.hd.ofNat,p.z.s.sys.arc.dw,p.z.s.sys.arc.da]
  push_cast
  ring

end Window

end
end QS.RankMixed.MixedArc
