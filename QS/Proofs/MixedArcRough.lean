module

public import QS.Proofs.MixedArcSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A finite list of bounds implying all derivative estimates. The x acceleration is solved with G as denominator. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}


structure Rough (s : Rise K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (b : ℚ) : Prop where
  z : Large s.v I c w iw m f x y F b
  hb : 1 ≤ b
  hr : 1/2 ≤ s.r
  rb : s.r < b
  br : b ≤ 4*s.r
  hx : s.v.Bound x (-s.r)
  hu : s.v.Bound (s.v.D x) (-(2*s.r))
  ha : s.v.Bound (fa s.v.D c w m x y) (-(b+3*s.r))

structure RoughDepth (s : Rise K) (c : Profile) (w iw m x y : K) (b : ℚ) (n : ℕ) : Prop where
  W : s.Seq n 1 w
  V : s.Seq n (-1) iw
  M : s.Seq n (b-1) m
  X : s.Seq n s.r x
  Y : s.Seq n b y
  B : s.Seq n (2*s.r) (s.v.D x)
  A : s.Seq n (b+3*s.r) (fa s.v.D c w m x y)

namespace Rough

variable (p : Rough s I c w iw m f x y F b) {n : ℕ}
include p


theorem dy (a : RoughDepth s c w iw m x y b n) : s.Seq n (b+s.r) (s.v.D y) := by
  have hb := p.hb
  have hr := p.hr
  have rb := p.rb
  rw [p.z.dy,div_eq_mul_inv]
  have hm := ((a.X.up (p := b) rb.le).add
    (((s.real c.e n).mul a.M).up (by linarith)))
  have h := ((a.W.mul hm).mul (fourthRate s n)).up (p := 2*b+s.r) (by linarith)
  exact ((((a.X.mul a.B).up (by linarith)).add h).neg.mul
    (a.Y.inv p.z.hy)).up (by linarith)

theorem norm (a : RoughDepth s c w iw m x y b n) : s.Seq n (2*b) (x^2+y^2) := by
  exact ((a.X.pow 2 (by decide)).up (by push_cast;linarith [p.rb])).add
    ((a.Y.pow 2 (by decide)).up (by push_cast;linarith))

theorem dt (a : RoughDepth s c w iw m x y b n) : s.Seq n (2*s.r+s.r) (s.v.D (s.v.D x)) := by
  have hb := p.hb
  have hr := p.hr
  have rb := p.rb
  have h2 := s.num 2 n
  have h4 := fourthRate s n
  have hhalf := halfRate s n
  have he := s.real c.e n
  have hy := p.dy a
  have hm := (a.X.up (p := b) rb.le).add ((he.mul a.M).up (by linarith))
  have h1 := (((((a.B.pow 2 (by decide)).neg.up (p := 2*b+2*s.r) (by push_cast;linarith)).sub
    ((hy.pow 2 (by decide)).up (by push_cast;linarith))).sub
    ((((a.W.mul a.X).mul hm).mul hhalf).up (by linarith))).sub
    (((a.W.mul a.B).mul h4).up (by linarith))).sub
    (((he.mul ((a.W.up hb).add ((h2.mul a.Y).up (by linarith)))).mul h4).up (by linarith))
  have h3 := ((((a.A.add ((((h2.mul a.X).mul a.B).mul a.Y).up (by linarith))).sub
    (((h2.mul (a.X.pow 2 (by decide))).mul hy).up (by push_cast;linarith))).add
    (((a.W.mul a.X).mul a.Y).up (by linarith))).sub
    (((a.W.mul hy).mul h4).up (by linarith))).add
    (((((s.num 3 n).mul he).mul a.X).mul hhalf).up (by linarith))
  rw [p.z.d3]
  simp only [div_eq_mul_inv]
  exact ((((a.X.mul h1).up (p := 2*b+3*s.r) (by linarith)).sub
    ((a.Y.mul h3).up (by linarith))).mul ((p.norm a).inv p.z.hg)).up (by linarith)

theorem da (a : RoughDepth s c w iw m x y b n) :
    s.Seq n (b+3*s.r+s.r) (s.v.D (fa s.v.D c w m x y)) := by
  have hb := p.hb
  have hr := p.hr
  have br := p.br
  have h1 := (((s.real (c.higher 2 2/2) n).up (p := 2*b-2) (by linarith)).add
    ((((s.real (3*c.higher 1 3) n).mul a.M).mul (s.real (2:ℝ)⁻¹ n)).up (by linarith))).add
    (((s.real (3*c.higher 0 4) n).mul (a.M.pow 2 (by decide))).up (by push_cast;linarith))
  have h2 := (((((s.num 2 n).mul a.W).mul a.Y).up (p := 2*b) (by linarith)).add
    ((a.W.mul (s.real (2*c.I+c.P/2-1/2) n)).up (by linarith))).sub
    ((s.real (c.I^2) n).up (by linarith))
  rw [p.z.s.sys.arc.da]
  exact (((a.W.mul h1).up (by linarith)).add
    (((s.real (3*c.higher 0 4) n).mul a.V).up (by linarith))).add
      ((((s.real c.e n).mul (h2.add (p.norm a))).mul (s.real (4:ℝ)⁻¹ n)).up (by linarith))

end Rough

end
end QS.RankMixed.MixedArc
