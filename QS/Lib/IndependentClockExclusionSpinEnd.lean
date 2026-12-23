module

public import QS.Lib.IndependentClockExclusionSpinSpecial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Differentiating a polynomial over the integers forces the tilt
to be stationary. The remaining stationary equations then contradict
the four high-spin balances. -/

public section

namespace QS.ClockExclusion.Spin

open Polynomial

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K} {x v h z : K}

theorem root_constant {r : ℤ[X]} (hr : r ≠ 0) (he : aeval x r = 0) (d : Derivation ℤ K K) :
    d x = 0 := by
  by_contra hn
  suffices hz : ∀ n : ℕ, ∀ g : ℤ[X], g.natDegree ≤ n → aeval x g = 0 → g = 0 from
    hr (hz _ _ le_rfl he)
  have base {g : ℤ[X]} (h : g.natDegree = 0) (he : aeval x g = 0) : g = 0 := by
    rw [eq_C_of_natDegree_eq_zero h,aeval_C] at he
    have ht : g.coeff 0 = 0 := by
      change (g.coeff 0:K) = 0 at he
      exact_mod_cast he
    rw [eq_C_of_natDegree_eq_zero h,ht,map_zero]
  intro n
  induction n with
  | zero => exact fun _ h e => base (Nat.eq_zero_of_le_zero h) e
  | succ n ih =>
    intro g hg he
    by_cases h : g.natDegree = 0
    · exact base h he
    have hh := congrArg d he
    rw [Derivation.map_aeval,map_zero,smul_eq_mul] at hh
    have hd := ih (derivative g) (Nat.le_of_lt_succ ((natDegree_derivative_lt h).trans_le hg))
      ((mul_eq_zero.mp hh).resolve_right hn)
    have hc := eq_C_of_derivative_eq_zero hd
    exact base (by rw [hc]; simp) he

namespace Flow

variable (f : Flow D x v h z)
include f

theorem root : aeval x ob = 0 := by
  let w := (aeval x : ℤ[X] →ₐ[ℤ] K).toRingHom
  have hx : w X = x := aeval_X _
  have hp : (P.map w).natDegree ≤ 5 := by rw [mapP]; unfold p; compute_degree!
  have hq : (Q.map w).natDegree ≤ 7 := by rw [mapQ]; unfold q; compute_degree!
  obtain ⟨r,s,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant _ _ hp hq (by decide)
  rw [resultant_map_map,mapP,mapQ,hx] at he
  have ht := congrArg (eval h) he
  simp only [p,q,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_X,eval_pow,eval_ofNat] at ht
  have hp' := f.first
  have hq' := f.second
  unfold p at hp'
  unfold q at hq'
  rw [hp',hq',zero_mul,zero_mul,zero_add] at ht
  exact ht.symm

theorem impossible : False := by
  have dx := root_constant ob_ne f.root D
  have ht := f.tilt.symm.trans dx
  have dz : D z = 0 := by
    have hh := congrArg D ht
    simp only [map_add,map_sub,map_zero,Derivation.map_one_eq_zero,Derivation.leibniz_pow,
      Derivation.leibniz,smul_eq_mul,dx,mul_zero,smul_zero,numeral] at hh
    linear_combination hh/2
  have hs := f.spin.symm.trans dz
  have hx : 13*x*h+4 = 0 := by linear_combination f.curl-5*ht
  have hn : x ≠ 0 := by intro hh; rw [hh] at hx; norm_num at hx
  have dh : D h = 0 := by
    have hh := congrArg D hx
    simp only [map_add,map_zero,Derivation.leibniz,numeral,smul_eq_mul,dx,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hn)
  have hr := f.rate.symm.trans dh
  have dv : D v = 0 := by
    by_cases hz : z = 0
    · have hc : x+4*h ≠ 0 := by
        intro he
        apply (show (3:K) ≠ 0 by norm_num)
        linear_combination -13*x*he+13*ht+4*hx-26*hz
      have hm : 2*(x+4*h)*v+2*x*h-8*h^2+6*z+1 = 0 := by linear_combination 4*hr
      have hh := congrArg D hm
      simp only [map_add,map_sub,map_zero,Derivation.leibniz,numeral,Derivation.map_one_eq_zero,
        Derivation.leibniz_pow,smul_eq_mul,dh,dz,dx,mul_zero,add_zero,sub_zero,
        smul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hc)
    have hh := congrArg D ((mul_eq_zero.mp hs).resolve_right hz)
    simp only [map_add,map_sub,map_zero,Derivation.leibniz,numeral,smul_eq_mul,dx,dh] at hh
    linear_combination -hh/2
  exact (SpinPoint.mk ht hs hr (f.momentum.symm.trans dv) f.curl).impossible

end Flow
end QS.ClockExclusion.Spin
