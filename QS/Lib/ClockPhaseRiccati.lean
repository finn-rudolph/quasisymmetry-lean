module

public import QS.Lib.ClockPhaseLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At a simple zero of T put f = (J-j)/K where J is the corrected
numerator. Use the regular identity
T (Df - n f²) + n (s + 2 h f) = 2 j T (p-jY)/K
in place of an expansion in the half-angle. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem residual (u : Curve) (ht : T u a ≠ 0) (hj : j^2 = -1)
    (hf : canceled u (T u a) j = c u.n * f) :
    T u a * (derivative ℂ f - c u.n*f^2) + c u.n * (c (s a)+2*slope u a*f) =
      2*c j*T u a*(q u j/u.K) := by
  have he : u.shift j = c u.n*f - c u.n*slope u a/T u a := by
    rw [canceled,DT] at hf
    exact eq_sub_of_add_eq hf
  have hd := congrArg (derivative ℂ) he
  rw [map_sub,derivative_mul,derivative_C,div_eq_mul_inv,derivative_mul,
    derivative_mul,derivative_C,Dslope,derivative_inv ht,DT,u.shifted_rate hj,he] at hd
  unfold q
  apply mul_left_cancel₀ u.cn
  linear_combination (norm := (field_simp; ring1)) -T u a * hd

theorem residual_value (ha : At u v a)
    (hs : Signed u v j) (hf : f ∈ rational u) (hb : Near v f b)
    (he : T u a * (derivative ℂ f - c u.n*f^2) + c u.n * (c (s a)+2*slope u a*f) =
      2*c j*T u a*(q u j/u.K)) :
    s a + 2*height a*b = 0 := by
  have hn := v.reg.sub_mem (ha.Dreg hf hb.reg)
    (v.reg.mul_mem (v.const u.n) (v.reg.pow_mem hb.reg 2))
  have hl := (Near.zero.mpr (ha.T_small.mul hn)).add
    ((Near.const v u.n).mul ((Near.const v (s a)).add (((near_two v).mul ha.height).mul hb)))
  have hh : v.small (2*c j*T u a*(q u j/u.K)) := by
    rw [mul_comm (2*c j)]
    exact (ha.T_small.mul (v.reg.mul_mem (ofNat_mem _ 2) (v.const _))).mul hs.bound
  rw [he,zero_add] at hl
  exact (mul_eq_zero.mp (hl.eq (Near.zero.mpr hh))).resolve_left u.nn

theorem residual_rate (h : Frame u r L) (ha : At u v a)
    (hs : v.small (q u j/u.K)) (hf : f ∈ rational u) (hb : Near v f b)
    (he : T u a * (derivative ℂ f - c u.n*f^2) + c u.n * (c (s a)+2*slope u a*f) =
      2*c j*T u a*(q u j/u.K))
    (h₀ : s a + 2*height a*b = 0) (hn : height a ≠ 0) :
    Near v (derivative ℂ f) (-(u.n*b^2)) := by
  have hm := v.reg.sub_mem (ha.Dreg hf hb.reg)
    (v.reg.mul_mem (v.const u.n) (v.reg.pow_mem hb.reg 2))
  have hd := ha.Dreg (sub_mem (rational_D hf) (mul_mem (C_mem _ u.n) (pow_mem hf 2))) hm
  have hq := ha.Dreg (div_mem (sub_mem h.p (mul_mem (C_mem _ j) h.Y)) h.K) hs.regular
  have hl := congrArg (derivative ℂ) he
  rw [map_add,derivative_mul,derivative_mul (c u.n),derivative_C,map_add,derivative_C,
    derivative_mul (2*slope u a),derivative_mul 2,derivative_mul (_ * T u a),
    derivative_mul (2*c j),DT,Dslope] at hl
  have hd₂ : derivative ℂ (2:Ser) = 0 := by rw [← map_ofNat c 2,derivative_C]
  rw [hd₂,derivative_mul 2 (c j),hd₂,derivative_C] at hl
  have hh : v.small (c u.n*slope u a*(derivative ℂ f - c u.n*f^2) +
      c u.n*(2*(-c u.n*(T u a+c (s a)))*f+2*slope u a*derivative ℂ f)) := by
    have hr := ((hs.mul (v.reg.mul_mem (v.reg.mul_mem (ofNat_mem _ 2) (v.const j))
        (v.reg.mul_mem (v.const u.n) ha.height.reg))).add
      ((ha.T_small.mul (v.reg.mul_mem (ofNat_mem _ 2) (v.const j))).mul hq)).sub
        (ha.T_small.mul hd)
    convert hr using 1
    unfold q at *
    linear_combination hl
  obtain ⟨d,hf'⟩ := ha.residue (rational_D hf) (ha.Dreg hf hb.reg)
  have hc := Near.const v u.n
  have ht : Near v (T u a + c (s a)) (s a) := by rw [T,sub_add_cancel]; exact ha.line_near
  have ht' := ((hc.mul ha.height).mul (hf'.sub (hc.mul hb.sq))).add
    (hc.mul ((((near_two v).mul ((Near.const v (-u.n)).mul ht)).mul hb).add
      (((near_two v).mul ha.height).mul hf')))
  rw [map_neg] at ht'
  have eq := ht'.eq (Near.zero.mpr hh)
  have hd' : d = -(u.n*b^2) := by
    apply mul_left_cancel₀ (mul_ne_zero u.nn hn)
    linear_combination (eq+2*u.n^2*b*h₀)/3
  rwa [← hd']

end
end QS.ClockCurve.Curve.PhaseTest
