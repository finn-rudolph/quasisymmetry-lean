module

public import QS.Lib.ClockZeroPlaceSigned
public import QS.Lib.ClockZeroPlaceFastAlgebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Small signed factor at fast speed

With ord K below the cost of differentiation, the only initial tilt
coefficients are 0 and 1. In either case q = O(t). The first tilt
admits a regular shift. For the other the order-t equations remove
the real obstruction. Both arguments can then continue to O(Kt).
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code Code.Fast PressurePlace

noncomputable section

variable {u : Curve} {v : Place} {w : Local u v} {r : Ser} {x j : ℂ}

theorem Local.band_cone (w : Local u v) (ho : v.o u.K < w.θ)
    (hr : r ≠ 0) {d : ℤ} (hh : v.o r < w.θ) (hl : -w.θ-d*v.o u.k < v.o r) :
    Inside (w.scales w.nt hr) v (band d) := by
  rintro ⟨i,j,k⟩ hb hn
  simp [band,dot] at hb
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o w.t + (k:ℚ)*v.o r
  rw [ord_K] at ho
  rw [w.ot]
  have h₁ : 0 ≤ (i:ℚ)+j*2+k*2 := by exact_mod_cast hb.1
  have h₂ : 0 ≤ (j:ℚ)+k := by exact_mod_cast hb.2.1
  have h₃ : 0 ≤ (i:ℚ)+j*2+k*(-2-d) := by exact_mod_cast hb.2.2.1
  have h₄ : 0 ≤ (j:ℚ)+ -(k:ℚ) := by
    have he : (k:ℚ) ≤ j := by exact_mod_cast hb.2.2.2
    linarith
  rcases lt_trichotomy (k:ℚ) 0 with hk|hk|hk
  · nlinarith only [mul_nonneg h₁ w.hk.le,mul_nonneg h₂ (sub_nonneg.mpr ho.le),
      mul_neg_of_neg_of_pos hk (sub_pos.mpr hh)]
  · have hk' : k = 0 := by exact_mod_cast hk
    subst k
    simp only [Int.cast_zero,zero_mul,add_zero] at h₁ h₂ ⊢
    rcases h₂.eq_or_lt with he|he
    · have h0 : j = 0 := by exact_mod_cast he.symm
      subst j
      have hi : 0 < (i:ℚ) := by
        simp only [Int.cast_zero,zero_mul,add_zero] at h₁
        exact h₁.lt_of_ne (by
          intro h
          have h' : i = 0 := by exact_mod_cast h.symm
          exact hn (by rw [h']; rfl))
      simpa using mul_pos hi w.hk
    nlinarith only [mul_nonneg h₁ w.hk.le,mul_pos he (sub_pos.mpr ho)]
  nlinarith only [mul_nonneg h₃ w.hk.le,mul_nonneg h₄ (sub_nonneg.mpr ho.le),
    mul_pos hk (sub_pos.mpr hl)]

namespace Steep

def exp (w : Local u v) (j : ℂ) := v.o (PhaseTest.q u j)⁻¹/w.θ

theorem upper (h : Steep w j x) (hn : PhaseTest.q u j ≠ 0) :
    v.o (PhaseTest.q u j)⁻¹ < w.θ := by
  have hs := h.small.resolve_left (mul_ne_zero hn w.nt)
  rw [v.law.mul _ _ hn w.nt,w.ot] at hs
  rw [v.law.inv hn]
  linarith

theorem section_slots (h : Steep w j x) (hn : PhaseTest.q u j ≠ 0)
    {y : ℕ → ℂ} (f : Frame u v (PhaseTest.data u j) y u.x u.p (PhaseTest.q u j)) :
    Slots (w.scales w.nt (inv_ne_zero hn)) v middle (PhaseTest.data u j)
      (vals y x (x-w.m) 1 1 1 (exp w j)) := by
  have hr := inv_ne_zero hn
  exact f.slots w.toChart rfl (w.dt_at hr) (w.base_rate (w.dt_at hr))
    (w.rt_rate hr (b := exp w j) (div_mul_cancel₀ _ w.pos.ne')) (X := dt)
    (by rw [w.dt_eq]; exact h.tilt) (by rw [w.dt_eq]; exact w.p_at h.tilt)
    (by rw [w.rt_eq]; exact at_self _ hn)

theorem first (h : Steep w j x) (hx : x = 0 ∨ x = 1) (ch : Checks) :
    PhaseTest.q u j/w.t ∈ v.reg := by
  by_contra hp
  obtain ⟨hn,hh⟩ := pole hp
  have hq := (div_ne_zero_iff.mp hn).1
  rw [v.law.div hq w.nt,w.ot] at hh
  have hl : -w.θ < v.o (PhaseTest.q u j)⁻¹ := by rw [v.law.inv hq]; linarith
  have he : -1 < exp w j := (lt_div_iff₀ w.pos).mpr (by linarith)
  have hi := w.band_cone h.fast (inv_ne_zero hq) (h.upper hq) (d := 0) (by simpa using hl)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn' : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  obtain ⟨eQ,eC,_⟩ := PhaseTest.signed_rows u h.sign
  rcases hx with rfl|rfl
  · have H : Slots (w.scales w.nt (inv_ne_zero hq)) v middle (PhaseTest.data u j)
        (points Y Fast.sub (params Y j 0 w.m 1 0 0 (exp w j))) := by
      simpa [points,Fast.sub,drop,Code.neg,Code.num,Formula.val,Code.P,Code.Q,Code.B,params,Y]
        using h.section_slots hq f
    have eq := test_ok ch.qa eQ hi hn' h19 h.sign H
    exact he.ne' (roots0 w.mpos (by linarith [w.mpos]) eq)
  have H : Slots (w.scales w.nt (inv_ne_zero hq)) v middle (PhaseTest.data u j)
      (points Y Fast.top (params Y j 0 w.m 1 0 0 (exp w j))) := by
    simpa [points,Fast.top,input,Code.neg,Code.num,Formula.val,Code.P,Code.Q,Code.B,params,Y,
      sub_eq_add_neg] using h.section_slots hq f
  exact no_high h.sign w.mpos (w.lt_half h.fast) (test_ok ch.qb eQ hi hn' h19 h.sign H)
    (test_ok ch.cb eC hi hn' h19 h.sign H)

theorem low_shift (h : Steep w j 0) (ch : Checks) : u.shift j ∈ v.reg := by
  have hs := div_small u.nK (v := v) (x := w.t) (by rw [w.ot]; exact h.fast)
  have hq : PhaseTest.q u j/u.K ∈ v.reg := by
    simpa only [← mul_div_assoc,div_mul_cancel₀ _ w.nt] using
      v.reg.mul_mem (h.first (Or.inl rfl) ch) hs.regular
  apply w.shift_reg h.sign _ (v.reg.mul_mem w.st.regular hq)
  rw [shift,sub_mul,div_mul_eq_mul_div,mul_div_assoc]
  exact (At.zero.mp h.tilt).sub (by
    rw [mul_comm (c _)]
    exact hs.mul (v.const _))

theorem high_cut (h : Steep w j 1) (ch : Checks) : u.B = 0 ∧ u.d.profiles.I₂ = 0 := by
  obtain ⟨q,hq⟩ := w.residue (_root_.div_mem (mem_q u j) w.tE) (h.first (Or.inr rfl) ch)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  have hi := w.steep_cone w.nt (by rw [w.ot]; exact h.fast)
  let l := w.scales w.nt w.nt
  have hb : Rate w.toChart l (0,-1,0) 1 (-1) := by simp [Rate,l,Local.scales,Scales.order,w.ot]
  have hq' : At v (PhaseTest.q u j*l.atW (0,-1,0)) q := by
    simpa [l,Local.scales,Scales.atW,div_eq_mul_inv] using hq
  have H : Slots l v capQ (PhaseTest.data u j)
      (points Y (input (num 1) (num (-1))) (params Y j 0 w.m q 0 0 0)) := by
    simpa [points,input,Code.neg,num,Formula.val,Code.P,Code.Q,params,Y,sub_eq_add_neg] using!
      f.slots w.toChart rfl (w.dt_at w.nt) (w.base_rate (w.dt_at w.nt)) hb (X := dt)
        (X₀ := 1) (P₀ := 1-w.m) (by rw [w.dt_eq]; exact h.tilt)
        (by rw [w.dt_eq]; exact w.p_at h.tilt) hq'
  obtain ⟨eQ,eC,_⟩ := PhaseTest.signed_rows u h.sign
  exact kill_real h.sign (obstruction h.sign w.mpos (w.lt_half h.fast)
    (test_ok ch.qc eQ hi hn h19 h.sign H) (test_ok ch.cc eC hi hn h19 h.sign H))

theorem low_frame (h : Steep w j 0) (ch : Checks) :
    ∃ a : ℂ, At v (u.shift (1*j)*1) a := by
  simpa only [one_mul,mul_one] using w.residue (mem_shift u j) (h.low_shift ch)

theorem second (h : Steep w j x) (hx : x = 0 ∨ x = 1) (ch : Checks) :
    PhaseTest.q u j/(u.K*w.t) ∈ v.reg := by
  by_contra hp
  obtain ⟨hn,hh⟩ := pole hp
  have hq := (div_ne_zero_iff.mp hn).1
  rw [v.law.div hq (mul_ne_zero u.nK w.nt),v.law.mul _ _ u.nK w.nt,w.ot,ord_K] at hh
  have hl : -w.θ-2*v.o u.k < v.o (PhaseTest.q u j)⁻¹ := by rw [v.law.inv hq]; linarith
  have he : -1-2*w.m < exp w j := (lt_div_iff₀ w.pos).mpr (by
    rw [sub_mul,mul_assoc,w.mθ]
    linarith)
  have hr := inv_ne_zero hq
  have hi := w.band_cone h.fast hr (h.upper hq) (d := 2) (by norm_num; exact hl)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn' : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  obtain ⟨eQ,eC,_⟩ := PhaseTest.signed_rows u h.sign
  rcases hx with rfl|rfl
  · obtain ⟨a,ha⟩ := h.low_frame ch
    have H : Slots (w.scales w.nt hr) v low (shifted u j 1)
        (points Y bottom (params Y j a w.m 1 0 0 (exp w j))) := by
      have hh := (shift_frame (e := 1) f).slots w.toChart rfl (w.dt_at hr)
        (w.base_rate (w.dt_at hr)) (w.rt_rate hr (b := exp w j) (div_mul_cancel₀ _ w.pos.ne'))
        (X := 0) (X₀ := a) (P₀ := 0-w.m) (Q₀ := 1)
        (by rw [Scales.z]; simpa only [Int.cast_one] using ha)
        (by rw [w.dt_eq]; exact w.p_at h.tilt) (by rw [w.rt_eq]; exact at_self _ hq)
      simpa [points,bottom,drop,Code.neg,Code.num,Formula.val,Code.P,Code.Q,Code.B,Code.X,params,Y]
        using! hh
    exact no_low h.sign w.mpos (w.lt_half h.fast) he
      (test_ok ch.qd (shifted_row ch.mq h.sign eQ) hi hn' h19 h.sign H)
      (test_ok ch.cd (shifted_row ch.mc h.sign eC) hi hn' h19 h.sign H)
  obtain ⟨hB,hI⟩ := h.high_cut ch
  have H : Slots (w.scales w.nt hr) v middle (PhaseTest.data u j)
      (points Y Fast.top (params Y j 0 w.m 1 0 0 (exp w j))) := by
    simpa [points,Fast.top,input,Code.neg,Code.num,Formula.val,Code.P,Code.Q,Code.B,params,Y,
      sub_eq_add_neg] using h.section_slots hq f
  exact no_high h.sign w.mpos (w.lt_half h.fast)
    (test_ok ch.qe (cut_row hB hI eQ) hi hn' h19 h.sign H)
    (test_ok ch.ce (cut_row hB hI eC) hi hn' h19 h.sign H)

theorem impossible (h : Steep w j x) (hx : x = 0 ∨ x = 1) (ch : Checks) : False := by
  obtain ⟨q,hq⟩ := w.residue (_root_.div_mem (mem_q u j) (mul_mem (mem_K u) w.tE))
    (h.second hx ch)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have hn : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  have hi := w.steep_cone w.nt (by rw [w.ot]; exact h.fast)
  let l := w.scales w.nt w.nt
  have hb : Rate w.toChart l (-2,-1,0) 1 (-1 + -2*(w.m:ℂ)) := by
    have hm : (w.m:ℂ)*(w.θ:ℂ) = (v.o u.k:ℂ) := by exact_mod_cast w.mθ
    simp [Rate,l,Local.scales,Scales.order,w.ot]
    linear_combination 2*hm
  have hq' : At v (PhaseTest.q u j*l.atW (-2,-1,0)) q := by
    simpa [l,Local.scales,Scales.atW,div_eq_mul_inv,K,mul_comm,mul_left_comm,mul_assoc] using hq
  obtain ⟨eQ,eC,eM,eN⟩ := all_rows u ch h.sign
  rcases hx with rfl|rfl
  · obtain ⟨a,ha⟩ := h.low_frame ch
    have H : Slots l v (last 0) (shifted u j 1)
        (points Y last0 (params Y j a w.m q 0 0 0)) := by
      have hh := (shift_frame (e := 1) f).slots w.toChart rfl (w.dt_at w.nt)
        (w.base_rate (w.dt_at w.nt)) hb (X := 0) (X₀ := a) (P₀ := 0-w.m)
        (by rw [Scales.z]; simpa only [Int.cast_one] using ha)
        (by rw [w.dt_eq]; exact w.p_at h.tilt) hq'
      simpa [points,last0,lastB,drop,Code.poly,Face.zeroF,Code.neg,num,Formula.val,Code.P,
        Code.Q,Code.X,params,Y,mul_comm] using! hh
    exact no_low_end h.sign w.mpos (w.lt_half h.fast)
      (test_ok ch.qf (shifted_row ch.mq h.sign eQ) hi hn h19 h.sign H)
      (test_ok ch.cf (shifted_row ch.mc h.sign eC) hi hn h19 h.sign H)
  obtain ⟨hB,hI⟩ := h.high_cut ch
  have H : Slots l v (last dt) (PhaseTest.data u j)
      (points Y last1 (params Y j 0 w.m q 0 0 0)) := by
    simpa [points,last1,lastB,Code.poly,Face.zeroF,input,Code.neg,num,Formula.val,
      Code.P,Code.Q,params,Y,sub_eq_add_neg,mul_comm] using!
      f.slots w.toChart rfl (w.dt_at w.nt) (w.base_rate (w.dt_at w.nt)) hb (X := dt)
        (X₀ := 1) (P₀ := 1-w.m) (by rw [w.dt_eq]; exact h.tilt)
        (by rw [w.dt_eq]; exact w.p_at h.tilt) hq'
  exact no_high_end h.sign w.mpos (w.lt_half h.fast)
    (test_ok ch.qg (cut_row hB hI eQ) hi hn h19 h.sign H)
    (test_ok ch.cg (cut_row hB hI eC) hi hn h19 h.sign H)
    (test_ok ch.mg (cut_row hB hI eM) hi hn h19 h.sign H)
    (test_ok ch.ng (cut_row hB hI eN) hi hn h19 h.sign H)

end Steep

theorem Local.normal (w : Local u v) (ch : Initial) (cc : Fast.Checks) :
    w.θ ≤ v.o u.K := by
  by_contra! h
  obtain ⟨j,hj|hj⟩ := w.steep_signed ch h
  · exact hj.impossible (Or.inl rfl) cc
  exact hj.impossible (Or.inr rfl) cc

end

end QS.ClockCurve.Curve.ZeroPlace
