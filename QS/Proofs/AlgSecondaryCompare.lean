module

public import QS.Proofs.AlgSecondaryTransport
public import QS.Proofs.AlgSecondaryExtra
public import QS.Proofs.TransverseCenterRightCompare
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Read the six-slot comparison of `TransverseKernelRigidity` without setting any N
coefficient to zero. The differentiated equation supplies two
relations among three of its outputs. The extra pressure test
applies precisely when the angular slot is nonzero. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

open QS.Cert QS.PressurePlace QS.PressurePlace.SeriesJet
open QS.ParticularAlg.Fast.Branch.Signed.StarSeries PowerSeries

noncomputable section

variable {K : Type} [Field K] [CharZero K] {i : Input K}

/-- A polynomial of the trial with the change of parameter removed. -/
def Reads (i : Input K) (n : ℕ) (u : Value) (x : K) :=
  u.ok = true → u.eval (params i) = (γ:K)^n*x

namespace Reads

variable {a b : Value} {n m : ℕ} {x y : K}

theorem eq (u : Reads i n a x) (v : Reads i n b y) (e : a.equal b = true) : x = y := by
  obtain ⟨l,r,h⟩ := Value.equal_spec (params i) e
  rw [u l,v r] at h
  exact mul_left_cancel₀ (pow_ne_zero _ gamma_ne) h

section
omit [CharZero K]
theorem add (u : Reads i n a x) (v : Reads i n b y) : Reads i n (a.add b) (x+y) := by
  intro h
  rw [Value.add_eval,u (add_ok h).1,v (add_ok h).2,mul_add]

theorem neg (u : Reads i n a x) : Reads i n a.neg (-x) := by
  intro h
  rw [Value.neg_eval,u h,mul_neg]

theorem mul (u : Reads i n a x) (v : Reads i m b y) : Reads i (n+m) (a.mul b) (x*y) := by
  intro h
  rw [Value.mul_eval _ _ _ h,u (mul_ok h).1,v (mul_ok h).2,pow_add,mul_mul_mul_comm]

theorem weight (u : Reads i n a x) (k : ℤ) : Reads i n (weighted k a) (k*x) := by
  intro h
  rw [weighted_eval _ _ _ h,u (weighted_ok h),mul_left_comm]

theorem target (i : Input K) (a : Formula) (n : ℕ) (hn : n ≤ 12) (hs : a.safe = true) :
    Reads i n (test a n) (coeff 2 i.x^(n/2)*a.val (params i)) := by
  intro h
  rw [test,Value.mul_eval _ _ _ h,factor_eval _ _ hn,Value.raw_eval,Formula.eval_poly _ hs,
    mul_assoc]
  rfl

end

variable (q : check = true) (t : Transport i) (hx : coeff 2 i.x ≠ 0)

include q t hx in
theorem formula (a : Formula) (n : ℕ) (hn : n ≤ 12) :
    Reads i n (SeriesJet.subst state a n) (coeff n (a.val i.state)) := by
  intro e
  rw [models _ _ _ e,(candidate q hx).equal t.model a n hn]

include q hx in
theorem tilt : Reads i 2 (state 0 2) (coeff 2 i.x) := by
  intro _
  rw [interpreted,(candidate q hx).tangent.1]

include q t hx in
theorem finalN : Reads i 12 last (coeff 12 i.residual) := by
  have n := formula q t hx nForm 12 (by decide)
  have m := formula q t hx rForm 12 (by decide)
  have r := formula q t hx mRate 2 (by decide)
  have b := formula q t hx rForm 10 (by decide)
  have e := n.add ((m.weight (-8)).add ((r.mul b).weight 4))
  change Reads i 12 last (coeff 12 i.residual+
    ((-8:ℤ)*coeff 12 i.M+(4:ℤ)*(coeff 2 (mRate.val i.state)*coeff 10 i.M))) at e
  push_cast at e
  rw [← t.next] at e
  ring_nf at e
  exact e

include q t hx in
theorem pressure : Reads i 12 extraPressure (coeff 2 i.x*coeff 10 i.M) := by
  have m := formula q t hx rForm 12 (by decide)
  have r := formula q t hx mRate 2 (by decide)
  have b := formula q t hx rForm 10 (by decide)
  have e := (m.weight 2).add (((tilt q hx).add r.neg).mul b)
  change Reads i 12 extraPressure ((2:ℤ)*coeff 12 i.M+
    (coeff 2 i.x + -coeff 2 (mRate.val i.state))*coeff 10 i.M) at e
  push_cast at e
  rw [t.next,add_mul,neg_mul,add_comm (coeff 2 i.x * _),← add_assoc,add_neg_cancel,zero_add] at e
  exact e

end Reads

/-- Two transported equations, the original cubic, and a pole alternative.
Here speed2 and speed4 include factors 2 and 24, respectively. -/
structure Relations (u : ℕ → K) : Prop where
  cubic : right3.val u = 0
  five : right5.val u-2*speed2.val u*right4.val u = 0
  six : right6.val u-60*speed2.val u*right5.val u-40*speed4.val u*right4.val u = 0
  pole : u 2 = 0 ∨ extraForm.val u = 0

theorem relations (q : check = true) (z : extra = true)
    (t : Transport i) (hx : coeff 2 i.x ≠ 0) : Relations (params i) := by
  have r : outputs = true := by
    rw [check,Bool.and_eq_true] at q
    exact q.2
  simp only [outputs,extra,Bool.and_eq_true] at r z
  obtain ⟨⟨⟨m,n⟩,p⟩,s⟩ := r
  obtain ⟨⟨e,b⟩,c⟩ := z
  have H := Reads.formula q t hx
  have T := Reads.target i
  have h3 := (H rForm 6 (by decide)).eq ((T right3 6 (by decide) (by decide +kernel)).weight 4) m
  have h4 := ((H nForm 8 (by decide)).weight 3).eq
    ((T right4 8 (by decide) (by decide +kernel)).weight 32) n
  have h5 := ((H nForm 10 (by decide)).weight 3).eq
    ((T right5 10 (by decide) (by decide +kernel)).weight 4) p
  have h6 := ((Reads.finalN q t hx).weight 360).eq (T right6 12 (by decide) (by decide +kernel)) s
  have a2 := ((H nRate 2 (by decide)).weight 2).eq (T speed2 2 (by decide) (by decide +kernel)) b
  have a4 := ((H nRate 4 (by decide)).weight 24).eq (T speed4 4 (by decide) (by decide +kernel)) c
  have f := ((Reads.pressure q t hx).weight 7200).eq (T extraForm 12 (by decide) (by decide +kernel)) e
  change coeff 6 i.M = _ at h3
  change (3:ℤ)*coeff 8 i.residual = _ at h4
  change (3:ℤ)*coeff 10 i.residual = _ at h5
  push_cast at h3 h4 h5 h6 a2 a4 f
  norm_num only [Nat.reduceDiv,pow_one] at h3 h4 h5 h6 a2 a4 f
  constructor
  · rw [t.m] at h3
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h3.symm).resolve_left (by norm_num))).resolve_left
      (pow_ne_zero _ hx)
  · apply (mul_eq_zero.mp (show coeff 2 i.x^5 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hx)
    linear_combination 3*t.five/8-h5/4+3*coeff 8 i.residual*a2/16+
      coeff 2 i.x*speed2.val (params i)*h4/16
  · apply (mul_eq_zero.mp (show coeff 2 i.x^6 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hx)
    linear_combination 90*t.six-h6+45*coeff 10 i.residual*a2+15*coeff 8 i.residual*a4/4+
      15*coeff 2 i.x*speed2.val (params i)*h5+5*coeff 2 i.x^2*speed4.val (params i)*h4/4
  by_cases hv : coeff 6 i.t = 0
  · left
    change V i = 0
    rw [V,hv,zero_div]
  right
  rw [t.pole hx hv,map_zero,mul_zero,mul_zero] at f
  exact (mul_eq_zero.mp f.symm).resolve_left (pow_ne_zero _ hx)

end
end QS.RankTransverse.V.Fast.Angle.Right.Compute
