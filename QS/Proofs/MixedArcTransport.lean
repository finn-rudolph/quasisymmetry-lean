module

public import QS.Lib.MixedArcTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Subtract derivatives of the approximate solutions before projecting the first nonzero order. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]

variable {p : Germ K} {θ r : ℚ} {t M V x z : K}
  {A B C W X Y Z U S T R I J L N P Q H F G : K}

/-- The derivative of a coefficient is affine in t and the mass rate M. -/
structure Drift (p : Germ K) (t M x A B C : K) : Prop where
  main : p.Reg A
  slope : p.Reg B
  mass : p.Reg C
  rate : p.D x = A+B*t+C*M

private theorem Drift.expand (h : Drift p t M x A B C)
    (hm : p.Taylor t θ r M W X Y 0 0) :
    p.Taylor t θ r (p.D x) (A+C*W) (B+C*X) (C*Y) 0 0 := by
  rw [h.rate]
  apply (((hm.scale.const h.main).add (hm.scale.arg.smul h.slope)).add (hm.smul h.mass)).congr
  all_goals ring

variable {d u v a b c f g k y j : K}

-- Normalize the derivative of the quadratic correction and its Taylor coefficients through degree three.
set_option maxHeartbeats 600000 in
theorem transport [CharZero K] (hx : p.Taylor t θ r (p.D x) A B C H z)
    (hm : p.Taylor t θ r M W X Y 0 0)
    (hv : p.Taylor t θ r V S T R U j) (ht : p.D t = t*V)
    (h0 : Drift p t M d L N 0) (h1 : Drift p t M u a b c) (h2 : Drift p t M v f g k)
    (hu : p.Reg u) (hw : p.Reg v) (hy : y = x-(d+u*t+v*t^2)) :
    p.Taylor t θ r (p.D y) (A-L) (B-(N+a+c*W+u*S))
      (C-(b+c*X+u*T+f+k*W+2*v*S)) (H-(c*Y+u*R+g+k*X+2*v*T)) z := by
  have hz0 := h0.expand hm
  have hz1 := ((h1.expand hm).add (hv.smul hu)).shift
  have hz2 := ((h2.expand hm).add (hv.smul ((p.num 2).prod hw))).shift₂
  have hz := hx.add (((hz0.add hz1).add hz2).neg)
  refine (hz.congr ?_ ?_ ?_ ?_ ?_).out ?_
  all_goals try ring1
  rw [hy,p.hd.sub,p.hd.add,p.hd.add,p.hd.mul,p.hd.mul,p.hd.sq,ht]
  ring

theorem degree₁ (hx : p.Taylor t θ r x A B C H z)
    (hr : r ≤ (↑(1:ℕ):ℚ)*θ) (h0 : A = 0) (h1 : p.Van (B-R)) :
    p.Err r (x-(z+R*t^1)) := by
  have h2 := hx.scale.cut (n := 2) (by push_cast at *; linarith [hx.scale.th]) hx.c2
  have h3 := hx.scale.cut (n := 3) (by push_cast at *; linarith [hx.scale.th]) hx.c3
  convert ((hx.err.add (hx.scale.top hr h1)).add h2).add h3 using 1
  rw [Germ.approx,h0]
  ring

theorem degree₂ (hx : p.Taylor t θ r x A B C H z)
    (hr : r ≤ (↑(2:ℕ):ℚ)*θ) (h0 : A = 0) (h1 : B = 0) (h2 : p.Van (C-R)) :
    p.Err r (x-(z+R*t^2)) := by
  have h3 := hx.scale.cut (n := 3) (by push_cast at *; linarith [hx.scale.th]) hx.c3
  convert (hx.err.add (hx.scale.top hr h2)).add h3 using 1
  rw [Germ.approx,h0,h1]
  ring

theorem degree₃ (hx : p.Taylor t θ r x A B C H z)
    (hr : r ≤ (↑(3:ℕ):ℚ)*θ) (h0 : A = 0) (h1 : B = 0) (h2 : C = 0) (h3 : p.Van (H-R)) :
    p.Err r (x-(z+R*t^3)) := by
  convert hx.err.add (hx.scale.top hr h3) using 1
  rw [Germ.approx,h0,h1,h2]
  ring

end
end QS.RankMixed.MixedArc
