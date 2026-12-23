module

public import QS.Lib.ClockZeroPlaceHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Signed leading data at speeds above 1/K

For t/K small the two possible residues of tx are 0 and 1. In either
case the Q row alone excludes all intermediate spin powers and forces
the signed cancellation at the common bound.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

noncomputable section

variable {u : Curve} {v : Place} {x p j y : ℂ} {s r : Ser}

theorem Local.dt_eq (w : Local u v) (hs : s ≠ 0) (hr : r ≠ 0) :
    (w.scales hs hr).atW dt = s := by simp [dt,scales,Scales.atW]

theorem Local.rt_eq (w : Local u v) (hs : s ≠ 0) (hr : r ≠ 0) :
    (w.scales hs hr).atW rt = r := by simp [rt,scales,Scales.atW]

theorem Local.kt_eq (w : Local u v) (hs : s ≠ 0) (hr : r ≠ 0) :
    (w.scales hs hr).atW kt = u.K := by simp [kt,scales,Scales.atW,K]

theorem Local.lt_half (w : Local u v) (ho : v.o u.K < w.θ) : w.m < 1/2 := by
  rw [ord_K] at ho
  exact (div_lt_iff₀ w.pos).mpr (by linarith)

theorem Local.dt_at (w : Local u v) (hr : r ≠ 0) :
    At v ((w.scales w.nt hr).atW dt/w.t) 1 := by rw [w.dt_eq]; exact w.tt

theorem Local.rt_rate (w : Local u v) (hr : r ≠ 0) {b : ℚ} (hb : b*w.θ = v.o r) :
    Rate w.toChart (w.scales w.nt hr) rt 1 b := by
  rw [Rate,← Scales.ord,w.rt_eq,mul_one,← hb,Rat.cast_mul]

theorem Local.p_at (w : Local u v) (hx : At v (u.x*w.t) x) :
    At v (u.p*w.t) (x-w.m) := by
  rw [u.pn,add_mul,sub_eq_neg_add]
  exact w.tP.add hx

private theorem intermediate (ch : Initial) (w : Local u v)
    (hx : At v (u.x*w.t) x) (hx' : x = 0 ∨ x = 1)
    (hy : v.small (u.Y * (w.t^2/u.K))) : u.Y*w.t ∈ v.reg := by
  by_contra h
  obtain ⟨hn,hp⟩ := pole h
  obtain ⟨hY,_⟩ := mul_ne_zero_iff.mp hn
  rw [v.law.mul _ _ hY w.nt,w.ot] at hp
  have he := hy.resolve_left (mul_ne_zero hY (div_ne_zero (pow_ne_zero 2 w.nt) u.nK))
  rw [v.law.mul _ _ hY (div_ne_zero (pow_ne_zero 2 w.nt) u.nK),
    v.law.div (pow_ne_zero 2 w.nt) u.nK,v.law.pow w.nt,w.ot] at he
  norm_num at he
  have hl : w.θ < v.o u.Y⁻¹ := by rw [v.law.inv hY]; linarith
  have hh : v.o u.Y⁻¹ < 2*w.θ-v.o u.K := by rw [v.law.inv hY]; linarith
  let d := v.o u.Y⁻¹ / w.θ
  have hd : 1 < d := (one_lt_div w.pos).mpr hl
  have hr := inv_ne_zero hY
  obtain ⟨z,f,h2,h3⟩ := raw_frame w.toChart
  have H : Slots (w.scales w.nt hr) v middle (jetVars u.d u.s)
      (vals z x (x-w.m) 1 1 1 d) :=
    f.slots w.toChart rfl (w.dt_at hr) (w.base_rate (w.dt_at hr))
      (w.rt_rate hr (b := d) (div_mul_cancel₀ _ w.pos.ne')) (X := dt)
      (by rw [w.dt_eq]; exact hx) (by rw [w.dt_eq]; exact w.p_at hx)
      (by rw [w.rt_eq]; exact at_self _ hY)
  have eq := direct_ok ch.midQ u.four_rows.1.q (w.between_cone hr hl hh) H
    (by rw [h2,h3,mul_inv_cancel₀ u.nn])
  norm_num [spinQ,prod,sum,List.foldr,Code.sq,Face.power,num,Code.μ,Code.X,Code.P,Q,
    Code.B,Formula.val,Face.zeroF,params] at eq
  have he : -2*(d:ℂ)+(x-w.m)*x+4*(x-w.m)*d+x*d-4*d^2 = (0:ℂ) := by
    linear_combination eq
  have hm := w.mpos
  rcases hx' with rfl|rfl
  · have hh : -2*d+(0-w.m)*0+4*(0-w.m)*d+0*d-4*d^2 = (0:ℚ) := by exact_mod_cast he
    nlinarith
  have hh : -2*d+(1-w.m)*1+4*(1-w.m)*d+1*d-4*d^2 = (0:ℚ) := by exact_mod_cast he
  nlinarith

structure Steep (w : Local u v) (j x : ℂ) : Prop where
  sign : j^2 = -1
  fast : v.o u.K < w.θ
  tilt : At v (u.x*w.t) x
  small : v.small (PhaseTest.q u j*w.t)

theorem Local.steep_signed (w : Local u v) (ch : Initial) (ho : v.o u.K < w.θ) :
    ∃ j, Steep w j 0 ∨ Steep w j 1 := by
  have ho' : v.o u.K < v.o w.t := ho.trans_eq w.ot.symm
  obtain ⟨x,hx⟩ := w.residue (mul_mem (mem_x u) w.tE) (w.grow ch w.nt w.ot.ge ho'.le)
  have hx' := w.high_limit ch w.nt w.tt ho' hx
  have hY := scaled_Y w w.nt w.tt hx (At.zero.mpr (div_small u.nK ho'))
  have h0 : v.small (u.Y*(w.t^2/u.K)) := by
    rcases hx' with rfl|rfl <;> simpa only [zero_mul,one_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),
      one_pow,sub_self,add_zero,zero_div,At.zero] using hY
  obtain ⟨y,hy⟩ := w.residue (mul_mem (mem_Y u) w.tE) (intermediate ch w hx hx' h0)
  obtain ⟨z,f,h2,h3⟩ := raw_frame w.toChart
  have H : Slots (w.scales w.nt w.nt) v tied (jetVars u.d u.s)
      (vals z x (x-w.m) y 1 1 1) :=
    f.slots w.toChart rfl (w.dt_at w.nt) (w.base_rate (w.dt_at w.nt)) (w.base_rate (w.dt_at w.nt))
      (X := dt) (by rw [w.dt_eq]; exact hx) (by rw [w.dt_eq]; exact w.p_at hx)
      (by rw [w.dt_eq]; exact hy)
  have eq := direct_ok ch.tiedQ u.four_rows.1.q (w.steep_cone w.nt ho') H
    (by rw [h2,h3,mul_inv_cancel₀ u.nn])
  have hg : ((x-w.m)^2+y^2)*(-6+4*(x-w.m)+x+(x-w.m)*x) = 0 := by
    norm_num only [normQ,Code.neg,Code.A,Code.B,prod,sum,List.foldr,Code.sq,Face.power,num,Code.μ,Code.X,Code.P,Q,
      Code.B,Formula.val,Face.zeroF,params] at eq
    linear_combination -eq/4
  have hm := w.mpos
  have hh := w.lt_half ho
  have hc : -6+4*(x-w.m)+x+(x-w.m)*x ≠ 0 := by
    rcases hx' with rfl|rfl
    · exact_mod_cast (show -6+4*(0-w.m)+0+(0-w.m)*0 ≠ 0 by linarith)
    exact_mod_cast (show -6+4*(1-w.m)+1+(1-w.m)*1 ≠ 0 by linarith)
  have h := (mul_eq_zero.mp hg).resolve_right hc
  have hn : x-w.m ≠ 0 := by
    rcases hx' with rfl|rfl
    · exact_mod_cast (show 0-w.m ≠ 0 by linarith)
    exact_mod_cast (show 1-w.m ≠ 0 by linarith)
  have hy' : y ≠ 0 := by
    rintro rfl
    simp [hn] at h
  let j := (x-w.m)/y
  have hj : j^2 = -1 := by
    rw [div_pow,eq_neg_of_add_eq_zero_left h,neg_div,div_self (pow_ne_zero 2 hy')]
  have hq : v.small (PhaseTest.q u j*w.t) := by
    have hu := (w.p_at hx).sub ((At.fixed v j).mul hy)
    rw [← mul_assoc,← sub_mul,show j*y=x-w.m from div_mul_cancel₀ _ hy',sub_self] at hu
    exact At.zero.mp hu
  refine ⟨j,?_⟩
  rcases hx' with rfl|rfl
  · exact Or.inl ⟨hj,ho,hx,hq⟩
  exact Or.inr ⟨hj,ho,hx,hq⟩

end

end QS.ClockCurve.Curve.ZeroPlace
