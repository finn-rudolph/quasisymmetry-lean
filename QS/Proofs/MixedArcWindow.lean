module

public import QS.Proofs.MixedArcSweep
public import QS.Data.MixedArcOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The degree margin d bounds the logarithmic derivative of y. It also controls the error after solving row 31. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}


structure Window (s : Rise K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (b d : ℚ) : Prop extends Sweep s I c w iw m f x y F b where
  dl : 1+s.r-2*b ≤ d
  dr : 3*s.r-2*b ≤ d
  dx : s.r-b ≤ d
  dh : d < s.r

namespace Window

variable (p : Window s I c w iw m f x y F b d)
include p

theorem qm : 1+max 0 (b-1) ≤ 2*b+d ∧ 1+3*max 0 (b-1) ≤ 4*b-1+d ∧
    2*max 0 (b-1) ≤ 4*b-2+d := by
  have hb := p.z.half
  have hr := p.rn
  have hl := p.dl
  have hx := p.dx
  rcases max_choice (0:ℚ) (b-1) with h|h <;> rw [h] <;> constructor
  all_goals first | linarith | constructor <;> linarith

theorem dy : s.O (b+d) (s.v.D y) := by
  rw [p.z.dy,div_eq_mul_inv,mul_add]
  have h1 := ((p.hw.mul p.hx).up (p := 2*b+d) (by linarith [p.dl])).add
    ((p.hw.mul ((s.real c.e).mul p.hm)).up (by linarith [p.qm.1]))
  exact ((((p.hx.mul p.hx.next).up (p := 2*b+d) (by linarith [p.dr])).add
    ((h1.mul (fourthRate s)).up (by linarith))).neg.mul
    (p.hy.inv p.z.hy)).up (by linarith)

theorem inputs : RiseInputs s b d (max 0 (b-1)) w iw m
    (fun n => s.v.D^[n] x) (fun n => s.v.D^[n] y) := by
  refine ⟨p.rn,p.rb,p.z.half,p.dl,p.dr,p.dx,p.dh,le_max_left _ _,
    max_le (by linarith [p.z.half]) (by linarith),p.qm.1,p.qm.2.1,p.qm.2.2,p.hw,p.hi,p.hm,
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

end Window

end
end QS.RankMixed.MixedArc
