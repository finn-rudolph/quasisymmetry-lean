module

public import QS.Lib.ClockZeroPlaceRoots
public import QS.Lib.ClockCurveExclusionOrdinary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Nonzero leading logarithmic speed

When the speed has order exactly -ord K, differentiation costs ord K.
In the notation of the signed equations the scaled speed tends to
e m j n and the derivative step is -2 e m j n.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code

noncomputable section

variable {u : Curve} {v : Place} {j x b m : ℂ} {e : ℤ}

theorem mem_shift (u : Curve) (j : ℂ) : u.shift j ∈ u.E :=
  sub_mem (mem_x u) (_root_.div_mem (memC u _) (mem_K u))

theorem sign_ne (hj : j^2 = -1) : j ≠ 0 := by
  rintro rfl
  norm_num at hj

theorem shift_small (h : At v (u.x*u.K) (j*u.n)) : v.small (u.shift j*u.K) := by
  rw [shift,sub_mul,div_mul_cancel₀ _ u.nK]
  exact h

theorem Local.shift_reg (w : Local u v) (hj : j^2 = -1)
    (hs : v.small (u.shift j*w.t)) (hq : w.t*(PhaseTest.q u j/u.K) ∈ v.reg) :
    u.shift j ∈ v.reg := by
  by_contra hp
  obtain ⟨hn,ho⟩ := pole hp
  have hh := w.log (mem_shift u j) hn
  have ha := w.st.mul (v.reg.pow_mem (v.const u.n) 2)
  have hc := v.reg.mul_mem (v.reg.mul_mem (ofNat_mem v.reg 2) (v.const j)) (v.const u.n)
  have hb := (v.small_inv ho).mul (v.reg.add_mem ha.regular (v.reg.mul_mem hc hq))
  have hz : v.small (w.t * derivative ℂ (u.shift j) / u.shift j) := by
    rw [u.shifted_rate hj]
    convert hs.add hb using 1
    unfold PhaseTest.q
    field_simp
    ring
  have h0 := hh.eq (At.zero.mpr hz)
  have hw : w.wt (u.shift j) ≠ 0 := neg_ne_zero.mpr (div_ne_zero ho.ne w.pos.ne')
  exact hw (by exact_mod_cast h0)

theorem Local.exact_speed (w : Local u v) (ho : w.θ ≤ v.o u.K)
    (hp : At v (u.P*u.K) b) (hb : b ≠ 0) :
    v.o u.K = w.θ ∧ At v (u.K/w.t) (-2*b) := by
  obtain ⟨d,hd⟩ := w.residue (_root_.div_mem (mem_K u) w.tE) (UnitPlace.div_reg w.nt
    (by rw [w.ot]; exact ho))
  have he := (w.speed hd).eq hp
  have hn : d ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hb)
  have ht := w.scale hd u.nK hn
  refine ⟨ht,?_⟩
  have hm : (w.m:ℂ) = 1/2 := by
    have hm' : w.m = 1/2 := by
      rw [ord_K] at ht
      apply mul_right_cancel₀ w.pos.ne'
      rw [w.mθ]
      linarith
    rw [hm']; norm_num
  rw [hm] at he
  rwa [show -2*b = d by linear_combination 2*he]

theorem Local.match_shift (w : Local u v) (ho : v.o u.K = w.θ)
    (ht : At v (u.x*u.K) (j*u.n)) :
    v.small (u.shift j*w.t) ∧ w.t/u.K ∈ v.reg := by
  have hr := UnitPlace.div_reg (v := v) (x := w.t) u.nK (by rw [ho,w.ot])
  exact ⟨by simpa only [mul_assoc,mul_div_cancel₀ _ u.nK] using (shift_small ht).mul hr,hr⟩

structure Leading (u : Curve) (v : Place) (j m : ℂ) (e : ℤ) : Prop where
  sign : j^2 = -1
  nz : m ≠ 0
  next : m+1 ≠ 0
  side : e = 1 ∨ e = -1
  tilt : At v (u.x*u.K) ((m+1-e*m)*(j*u.n))
  rate : At v (u.p*u.K) ((m+1)*(j*u.n))
  spin : v.small (PhaseTest.q u j*u.K)

theorem Root.leading (h : Root u v j x b) (hb : b ≠ 0) (hn : b ≠ 1)
    (he : x = j ∨ x = 2*(j*b)-j) :
    ∃ e, Leading u v j (b-1) e := by
  obtain ⟨e,hs,hx⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ x = (b-1+1-e*(b-1))*j := by
    rcases he with rfl|rfl
    · exact ⟨1,Or.inl rfl,by push_cast; ring⟩
    exact ⟨-1,Or.inr rfl,by push_cast; ring⟩
  refine ⟨e,h.sign,sub_ne_zero.mpr hn,by rwa [sub_add_cancel],hs,?_,?_,?_⟩
  · convert h.tilt using 1
    rw [hx,mul_assoc]
  · convert h.rate using 1
    ring
  apply At.zero.mp
  rw [PhaseTest.q,sub_mul,mul_assoc]
  convert h.rate.sub ((At.fixed v j).mul h.spin) using 1
  ring

namespace Leading

variable (h : Leading u v j m e)
include h

theorem speed (w : Local u v) (ho : w.θ ≤ v.o u.K) :
    v.o u.K = w.θ ∧ At v (u.K/w.t) (-2*(e*m*(j*u.n))) := by
  have he : (e:ℂ) ≠ 0 := by rcases h.side with rfl|rfl <;> norm_num
  apply w.exact_speed ho _ (mul_ne_zero (mul_ne_zero he h.nz) (mul_ne_zero (sign_ne h.sign) u.nn))
  convert h.rate.sub h.tilt using 1
  · rw [u.pn,add_mul,add_sub_cancel_right]
  ring

end Leading

end

end QS.ClockCurve.Curve.ZeroPlace
