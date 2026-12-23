module

public import QS.Lib.ClockPhaseRiccati
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! One pair. J² + 1 = eK makes the regular part f of the shift
equal to e/(J+j). Its value and derivative at T = 0 determine J.
The resulting shift solves the homogeneous Riccati equation exactly,
forcing a signed component of the real norm G to vanish identically. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem vanish (hs : Signed u v j)
    (ht : T u a ≠ 0) {e : ℂ} (he : e ≠ 0)
    (hJ : g = -c (e/s a)*slope u a) (hj : j = -(e/s a)*height a)
    (hf : (g+c j)*f = c e)
    (hr : T u a * (derivative ℂ f - c u.n*f^2) + c u.n * (c (s a)+2*slope u a*f) =
      2*c j*T u a*(q u j/u.K)) : False := by
  have hn := s_ne a
  have hs' : c (e/s a)*c (s a) = c e := by rw [← map_mul,div_mul_cancel₀ _ hn]
  have hg : g+c j ≠ 0 := left_ne_zero_of_mul (show (g+c j)*f ≠ 0 by rw [hf]; exact (map_ne_zero c).mpr he)
  have hd := congrArg (derivative ℂ) hf
  have hg' : derivative ℂ g = c (e/s a)*c u.n*(T u a+c (s a)) := by
    rw [hJ,derivative_mul,map_neg,derivative_C,Dslope]
    ring
  rw [derivative_mul,map_add,derivative_C,derivative_C,hg'] at hd
  have hh : slope u a^2 - c (height a)^2 = -T u a*(T u a+2*c (s a)) := by
    have hc : c (height a)^2+c (s a)^2 = c (4*a*conj a) := by
      rw [← map_pow,← map_pow,← map_add]
      apply congrArg c
      rw [height,s,mul_pow,Complex.I_sq]
      ring
    linear_combination circle u a - hc
  have hz : (g+c j)^2*(T u a * (derivative ℂ f - c u.n*f^2) +
      c u.n * (c (s a)+2*slope u a*f)) = 0 := by
    rw [← hs'] at hf
    rw [hJ,hj,map_mul c _ (height a),map_neg] at hf ⊢
    rw [hJ,hj,map_mul c _ (height a),map_neg] at hd
    linear_combination
      T u a * (-c (e/s a)*slope u a + -c (e/s a)*c (height a))*hd +
      (-(T u a)*c (e/s a)*c u.n*(T u a + c (s a)) -
        c u.n*T u a*((-c (e/s a)*slope u a + -c (e/s a)*c (height a))*f +
          c (e/s a)*c (s a)) +
        2*c u.n*slope u a*(-c (e/s a)*slope u a + -c (e/s a)*c (height a)))*hf -
      c u.n*c (e/s a)^2*c (s a)*hh
  have hjn : j ≠ 0 := by intro e; have hh := hs.sq; simp [e] at hh
  rw [hr] at hz
  have hq := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hg))).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne ((map_ne_zero c).mpr hjn)) ht)
  have heq : q u j = 0 := (div_eq_zero_iff.mp hq).resolve_right u.nK
  exact hs.pole (Or.inl (u.zero_G (by rw [norm_id _ hs.sq,heq,zero_mul])))

theorem one_pair (h : Frame u r L) (p : Pair u a) (ha : At u v a)
    (hs : Signed u v j) (ht : (v.small (derivative ℂ u.K) ∧ v.small u.K) ∨ v.small (q u j/u.K))
    (hg : ∀ w, w.o u.z = 0 → Good u (T u a) w) : False := by
  let J := lift u (T u a)
  let f := canceled u (T u a) j / c u.n
  have hp := p.bad v ha
  have hj := lift_rat h (T_rat u a)
  have hc := lift_star u (T_star u a)
  have ho : Ordinary u.z J := fun w hw => (hg w hw).1
  obtain ⟨e,he,hr,hn⟩ := p.ratio h hg
  have hfm : f ∈ rational u := div_mem (add_mem (h.shift j)
    (div_mem (rational_D (T_rat u a)) (T_rat u a))) (C_mem _ _)
  have hfr : f ∈ v.reg := v.div_const (remove h hp hs (T_rat u a) (p.simple_at ha)) _
  obtain ⟨b,hb⟩ := ha.residue hfm hfr
  have H := residual u p.nzT hs.sq (f := f) (mul_div_cancel₀ _ u.cn).symm
  have h₀ := residual_value ha hs hfm hb H
  have hx : J = c j + u.K*f := lifted u (T u a) j
  have h₁ : (J+c j)*f = c e := by
    apply mul_right_cancel₀ u.nK
    rw [mul_assoc,mul_comm f,eq_sub_of_add_eq' hx.symm,← sq_sub_sq,← map_pow,hs.sq,
      map_neg,map_one,sub_neg_eq_add]
    exact he
  rcases ht with ⟨ht,hm⟩|ht
  · have hh : Near v J j := by rw [Near,hx,add_sub_cancel_left]; exact hm.mul hfr
    have hd : v.small (derivative ℂ J) := by
      rw [hx,map_add,derivative_C,zero_add,derivative_mul]
      exact (ht.mul hfr).add (hm.mul (ha.Dreg hfm hfr))
    have hz := p.rigid ha hj hc ho (fun _ hw => p.linear h hw) hd hh (sign_conj hs.sq)
    change J = 0 at hz
    rw [hz] at hh
    have hh' := hs.sq
    rw [hh.eq (near_zero v)] at hh'
    norm_num at hh'
  obtain ⟨x,hx'⟩ := ha.residue hj (ho v ha.ord)
  have hb' : (x+j)*b = e := by
    have hh := (hx'.add (Near.const v j)).mul hb
    rw [h₁] at hh
    exact hh.eq (Near.const v e)
  have hbn := right_ne_zero_of_mul (show (x+j)*b ≠ 0 by rwa [hb'])
  have hx₀ : x+j = -(2*e/s a)*height a := by
    field_simp [s_ne a]
    apply mul_right_cancel₀ hbn
    linear_combination s a*hb' + e*h₀
  have hxi : conj x = -x := by
    have hh := congrArg (starRingEnd ℂ) hx₀
    rw [map_add,sign_conj hs.sq,map_mul,map_neg,map_div₀,map_mul,map_ofNat,hr,s_real,
      height_conj] at hh
    linear_combination hh + hx₀
  have hdf := residual_rate h ha ht hfm hb H h₀ p.finite
  obtain ⟨y,hy⟩ := ha.residue (rational_D hj) (ha.Dreg hj hx'.reg)
  have hd := congrArg (derivative ℂ) h₁
  rw [derivative_mul,map_add,derivative_C,derivative_C,add_zero] at hd
  have hh := (hy.mul hb).add ((hx'.add (Near.const v j)).mul hdf)
  rw [hd] at hh
  have hy' : y = u.n*e := by
    apply mul_right_cancel₀ hbn
    linear_combination hh.eq (near_zero v) + u.n*b*hb'
  rw [hy'] at hy
  have hj' := p.prescribed ha hj hc ho (fun _ hw => p.linear h hw) hy hr hx' hxi
  have hx₂ : x = -(e/s a)*height a := by
    rw [hj'] at hx'
    have hh := (Near.const v (-(e/s a))).mul ha.height
    rw [map_neg] at hh
    exact hx'.eq hh
  have hs' : j = -(e/s a)*height a := by linear_combination hx₀ - hx₂
  exact vanish hs p.nzT hn hj' hs' h₁ H

end
end QS.ClockCurve.Curve.PhaseTest
