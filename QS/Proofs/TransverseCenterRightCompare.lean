module

public import QS.Proofs.TransverseCenterRightInput
public import QS.Proofs.TransverseCenterRightModel
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Compare the trial series with the actual series, before using
the four residuals. The comparison only cancels powers of the
nonzero first tilt and of the integer scale. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

open QS.Cert QS.PressurePlace QS.PressurePlace.SeriesJet
open QS.ParticularAlg.Fast.Branch.Signed.StarSeries PowerSeries

noncomputable section

variable {K : Type} [Field K] [CharZero K]

def params (i : Input K) : ℕ → K := args (coeff 2 i.x) (Y i) (V i) i.d i.h 0 0 0

variable {i : Input K} (q : check = true) (t : Tests i) (hx : coeff 2 i.x ≠ 0)

include q hx in
theorem candidate :
    Model i.d i.h (coeff 2 i.x) (coeff 2 i.y) (coeff 6 i.t) (trial (params i)) := by
  obtain ⟨⟨field,anc⟩,_⟩ := (show (all fields 13 = true ∧ anchors = true) ∧ outputs = true by
    simpa only [check,Bool.and_eq_true] using q)
  simp only [anchors,Bool.and_eq_true] at anc
  obtain ⟨⟨⟨x,y⟩,v⟩,m⟩ := anc
  refine ⟨center _,?_,⟨?_,?_,?_⟩,?_,velocity_ok _ field⟩
  · intro j hj n hn _
    rw [coeff_trial,state,empty _ _ _ hj hn,Value.raw_eval,eval_nil,zero_div]
  · have e := (Value.equal_spec (params i) x).2.2
    rw [interpreted,factor_eval _ _ (by decide)] at e
    apply mul_left_cancel₀ (pow_ne_zero 2 (gamma_ne (K := K)))
    rw [e]
    simp [params,args]
  · obtain ⟨_,r,e⟩ := Value.equal_spec (params i) y
    rw [interpreted,coord_eval _ _ _ (by decide) r] at e
    apply mul_left_cancel₀ (pow_ne_zero 2 (gamma_ne (K := K)))
    rw [e,mul_assoc]
    simp [params,args,Y,mul_div_cancel₀ _ hx]
  · obtain ⟨_,r,e⟩ := Value.equal_spec (params i) v
    rw [interpreted,coord_eval _ _ _ (by decide) r] at e
    apply mul_left_cancel₀ (pow_ne_zero 6 (gamma_ne (K := K)))
    rw [e,mul_assoc]
    simp [params,args,V,mul_div_cancel₀ _ (pow_ne_zero 3 hx)]
  obtain ⟨l,_,e⟩ := Value.equal_spec (params i) m
  rw [modelM,models _ _ _ l,Value.const_eval,Int.cast_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 gamma_ne)

include q t hx in
theorem compare (a : Formula) (n : ℕ) (hn : n ≤ 12)
    (e : (SeriesJet.subst state a n).ok = true) :
    (SeriesJet.subst state a n).eval (params i) = (γ:K)^n * coeff n (a.val i.state) := by
  rw [models _ _ _ e,(candidate q hx).equal t.model a n hn]

theorem weighted_ok {k : ℤ} {a : Value} (h : (weighted k a).ok = true) : a.ok = true :=
  (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).2

theorem mul_ok {a b : Value} (h : (a.mul b).ok = true) : a.ok = true ∧ b.ok = true :=
  Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1

theorem add_ok {a b : Value} (h : (a.add b).ok = true) : a.ok = true ∧ b.ok = true :=
  Bool.and_eq_true _ _ |>.mp h

include q t hx in
theorem last_zero (e : last.ok = true) : last.eval (params i) = 0 := by
  unfold last at e
  have eq := add_ok e
  have j := add_ok eq.2
  obtain ⟨r,m⟩ := mul_ok (weighted_ok j.2)
  rw [last,Value.add_eval,Value.add_eval,weighted_eval _ _ _ j.1,weighted_eval _ _ _ j.2,
    Value.mul_eval _ _ _ (weighted_ok j.2)]
  rw [modelN,modelM,rate,compare q t hx _ 12 (by decide) eq.1,
    compare q t hx _ 12 (by decide) (weighted_ok j.1),compare q t hx _ 2 (by decide) r,
    compare q t hx _ 10 (by decide) m]
  change (γ:K)^12*coeff 12 i.residual + ((-8:ℤ)*((γ:K)^12*coeff 12 i.M)+
    (4:ℤ)*((γ:K)^2*coeff 2 (mRate.val i.state)*((γ:K)^10*coeff 10 i.M))) = 0
  push_cast
  linear_combination (γ:K)^12*t.n.2.2-4*(γ:K)^12*t.next

include hx in
theorem test_zero {a : Formula} {n : ℕ} (hn : n ≤ 12) (hs : a.safe = true)
    (ok : (test a n).ok = true) (e : (test a n).eval (params i) = 0) :
    a.val (params i) = 0 := by
  rw [test,Value.mul_eval _ _ _ ok,factor_eval _ _ hn,Value.raw_eval,Formula.eval_poly _ hs] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ gamma_ne) (pow_ne_zero _ hx))

end
end QS.RankTransverse.V.Fast.Angle.Right.Compute
