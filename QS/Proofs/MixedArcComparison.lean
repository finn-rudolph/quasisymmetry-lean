module

public import QS.Proofs.MixedArcWindowRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Leading shear, and its first two differentiated consequences at large y. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}


structure Comparison (s : Rise K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (b d j g : ℚ) : Prop extends Window s I c w iw m f x y F b d where
  j1 : 1 ≤ j
  j2 : 2*s.r ≤ j
  gy : b+d ≤ g+s.r
  ga : d+j+s.r ≤ g
  gm : 1+2*max 0 (b-1)-b ≤ g
  gx : 2*s.r-b ≤ g

variable {j g : ℚ}

namespace Comparison

variable (p : Comparison s I c w iw m f x y F b d j g)
include p


theorem phi : s.O (b+g) (fφ c w iw m x y -
    y*(algebraMap ℝ K c.e*y/4+algebraMap ℝ K c.e*w/2)) := by
  have hm := p.gm
  have hn := le_max_left (0:ℚ) (b-1)
  have h := (((s.real (c.higher 2 2/2)).up (p := b+g-1) (by linarith)).add
    ((((s.real (3*c.higher 1 3)).mul p.hm).mul (s.real (2:ℝ)⁻¹)).up (by linarith))).add
    (((s.real (3*c.higher 0 4)).mul (p.hm.pow 2)).up (by push_cast;linarith))
  have h1 := ((p.hw.mul h).up (p := b+g) (by linarith)).add
    (((s.real (3*c.higher 0 4)).mul p.hi).up (by linarith))
  have h2 := (((p.hw.mul (s.real (2*c.I+c.P/2-1/2))).up (p := b+g) (by linarith)).sub
    ((s.real (c.I^2)).up (by linarith))).add ((p.hx.pow 2).up (by push_cast;linarith [p.gx]))
  convert h1.add ((((s.real c.e).mul h2).mul (s.real (4:ℝ)⁻¹)).up (by linarith)) using 1
  simp only [fφ,fG,map_inv₀,map_ofNat]
  ring

theorem first : s.O g (480*x^4+6*w*x^2+algebraMap ℝ K c.e*y/4+algebraMap ℝ K c.e*w/2) := by
  have h := ((p.da j p.j1 p.j2).up (p := b+g) (by linarith [p.ga])).sub p.phi
  convert (h.mul (p.hy.inv p.z.hy)).up (p := g) (by linarith) using 1
  have := p.z.hy.ne
  field_simp
  ring

theorem next :
    s.O (g+s.r) (7680*x^5+60*w*x^3+algebraMap ℝ K c.e*w*x) := by
  have h1 := p.first.next.sub ((((s.real c.e).mul p.dy).mul (fourthRate s)).up
    (by linarith [p.gy]))
  have h2 := (((s.num 1920).mul (p.hx.pow 3)).up (p := j+s.r) (by push_cast;linarith [p.j2])).add
    ((((s.num 12).mul p.hw).mul p.hx).up (by linarith [p.j1]))
  convert h1.sub ((h2.mul p.dx4).up (by linarith [p.ga])) using 1
  simp only [s.v.hd.add,s.v.hd.mul,s.v.hd.div_ofNat,s.v.hd.pow,s.v.hd.const,
    s.v.hd.ofNat,p.z.s.sys.arc.dw]
  push_cast
  ring

theorem last :
    s.O (g+s.r+s.r) (153600*x^6+840*w*x^4+6*algebraMap ℝ K c.e*w*x^2) := by
  have h1 := ((((s.num 38400).mul (p.hx.pow 4)).up
    (p := j+2*s.r) (by push_cast;linarith [p.j2])).add
    ((((s.num 180).mul p.hw).mul (p.hx.pow 2)).up (by push_cast;linarith [p.j1]))).add
    (((s.real c.e).mul p.hw).up (by linarith [p.j1,p.rn]))
  convert p.next.next.sub ((h1.mul p.dx4).up (by linarith [p.ga])) using 1
  simp only [s.v.hd.add,s.v.hd.mul,s.v.hd.pow,s.v.hd.const,s.v.hd.ofNat,p.z.s.sys.arc.dw]
  push_cast
  ring

end Comparison

end
end QS.RankMixed.MixedArc
