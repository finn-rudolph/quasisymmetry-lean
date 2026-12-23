module

public import QS.Lib.ClockZeroPlaceInitial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The derivative-scale parameter t at a curvature zero and the order
a = ord k / ord t. Thus tP tends to -a. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code

noncomputable section

structure Local (u : Curve) (v : Place) extends UnitPlace.Chart u v where
  hk : 0 < v.o u.k

variable {u : Curve} {v : Place} {s r x y : Ser} {a b μ : ℂ}

theorem local_of (hv : v.o u.z = 0) (hk : 0 < v.o u.k) : Nonempty (Local u v) := by
  obtain ⟨w⟩ := make hv (inv_mem u.state.1)
    (pole_of (inv_ne_zero u.nk) (by rw [v.law.inv u.nk]; exact neg_neg_of_pos hk))
  exact ⟨⟨w,hk⟩⟩

theorem scalar2 (v : Place) : At v 2 2 := by simpa only [map_ofNat] using At.fixed v 2

theorem times_right (h : At v x a) (hy : v.small y) : At v (x*y) 0 :=
  reg_scale h.reg hy

theorem cancel_small (h : At v x a) (hy : v.small y) : At v (x+y) a := by
  simpa only [add_zero] using h.add (At.zero.mpr hy)

theorem unit_scaled (h : At v (x*s) a) (ha : a ≠ 0) :
    x ≠ 0 ∧ v.o x = -v.o s := by
  obtain ⟨hn,ho⟩ := h.unit ha
  obtain ⟨hx,hs⟩ := mul_ne_zero_iff.mp hn
  rw [v.law.mul _ _ hx hs] at ho
  exact ⟨hx,by linarith⟩

theorem order_prod (hx : x ≠ 0) (hy : y ≠ 0) (h : 0 < v.o x+v.o y) : v.small (x*y) :=
  Or.inr (by rwa [v.law.mul _ _ hx hy])

theorem ord_K (v : Place) (u : Curve) : v.o u.K = 2 * v.o u.k := by
  rw [K,v.law.pow u.nk]; norm_num

theorem mem_K (u : Curve) : u.K ∈ u.E := pow_mem u.state.1 2
theorem mem_P (u : Curve) : u.P ∈ u.E := div_mem (u.E_closed _ u.state.1) u.state.1
theorem mem_x (u : Curve) : u.x ∈ u.E := u.state.2.2.2.1
theorem mem_p (u : Curve) : u.p ∈ u.E := u.state.2.2.2.2.1
theorem mem_Y (u : Curve) : u.Y ∈ u.E := u.state.2.2.2.2.2
theorem mem_q (u : Curve) (j : ℂ) : PhaseTest.q u j ∈ u.E :=
  sub_mem (mem_p u) (mul_mem (memC u _) (mem_Y u))

namespace Local

variable (w : Local u v)

def m := v.o u.k / w.θ

theorem mpos : 0 < w.m := div_pos w.hk w.pos

theorem mθ : w.m*w.θ = v.o u.k := div_mul_cancel₀ _ w.pos.ne'

theorem tP : At v (u.P*w.t) (-(w.m:ℂ)) := by
  have he := w.log u.state.1 u.nk
  rw [UnitPlace.Chart.wt,Rat.cast_neg,mul_comm w.t] at he
  simpa only [Curve.P,m,div_mul_eq_mul_div] using he

include w in
theorem sK : v.small u.K := Or.inr (by rw [ord_K]; linarith [w.hk])

def scales (_w : Local u v) (hs : s ≠ 0) (hr : r ≠ 0) : Scales := ⟨u.k,s,r,u.nk,hs,hr⟩

theorem base_rate {l : Scales} {D : Vec} (hs : At v (l.atW D/w.t) μ) :
    Rate w.toChart l D μ μ := by
  by_cases hm : μ = 0
  · simp [Rate,hm]
  have he := w.scale hs (l.nonzero D) hm
  rw [l.ord] at he
  rw [Rate,he,mul_comm]

theorem steep_cone (hs : s ≠ 0) (h : v.o u.K < v.o s) :
    Inside (w.scales hs w.nt) v steep := by
  rintro ⟨i,j,k⟩ hb hn
  simp only [steep,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    dot,mul_zero,mul_one,add_zero,zero_add] at hb
  rw [ord_K] at h
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o s + (k:ℚ)*v.o w.t
  rw [w.ot]
  have hi : 0 ≤ (i:ℚ)+j*2 := by exact_mod_cast hb.1
  have hj : 0 ≤ (j:ℚ) := by exact_mod_cast hb.2.1
  have hk : 0 ≤ (k:ℚ) := by exact_mod_cast hb.2.2
  have ht := sub_pos.mpr h
  have hm := mul_nonneg hi w.hk.le
  have hm' := mul_nonneg hj ht.le
  have hm'' := mul_nonneg hk w.pos.le
  rcases hi.eq_or_lt with he|he
  · rcases hj.eq_or_lt with he'|he'
    · have h' : (k:ℚ) ≠ 0 := by
        intro h0
        apply hn
        have h1 : i = 0 := by exact_mod_cast (show (i:ℚ) = 0 by linarith)
        have h2 : j = 0 := by exact_mod_cast he'.symm
        have h3 : k = 0 := by exact_mod_cast h0
        rw [h1,h2,h3]; rfl
      nlinarith only [hm,hm',mul_pos (lt_of_le_of_ne hk (Ne.symm h')) w.pos]
    nlinarith only [hm,hm'',mul_pos he' ht]
  nlinarith only [hm',hm'',mul_pos he w.hk]

theorem axis_cone : Inside (w.scales w.nt w.nt) v axis := by
  rintro ⟨i,j,k⟩ hb hn
  simp [axis,dot] at hb
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o w.t + (k:ℚ)*v.o w.t
  rw [w.ot]
  have hi : 0 ≤ (i:ℚ) := by exact_mod_cast hb.1
  have hj : 0 ≤ (j:ℚ)+(k:ℚ) := by exact_mod_cast (add_nonneg hb.2.1 hb.2.2)
  rw [add_assoc,← add_mul]
  rcases hi.eq_or_lt with he|he
  · have h' : 0 < (j:ℚ)+(k:ℚ) := by
      have h0 : i = 0 := by exact_mod_cast he.symm
      have h1 : 0 < j+k := by
        by_contra! h
        exact hn (by rw [h0,show j = 0 by omega,show k = 0 by omega]; rfl)
      exact_mod_cast h1
    exact add_pos_of_nonneg_of_pos (mul_nonneg hi w.hk.le) (mul_pos h' w.pos)
  exact add_pos_of_pos_of_nonneg (mul_pos he w.hk) (mul_nonneg hj w.pos.le)

theorem between_cone (hr : r ≠ 0) (hl : w.θ < v.o r) (hh : v.o r < 2*w.θ-v.o u.K) :
    Inside (w.scales w.nt hr) v between := by
  rintro ⟨i,j,k⟩ hb hn
  simp [between,dot] at hb
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o w.t + (k:ℚ)*v.o r
  rw [w.ot]
  rw [ord_K] at hh
  have hi : 0 ≤ (i:ℚ)+j*2+k*2 := by exact_mod_cast hb.1
  have hj : 0 ≤ (j:ℚ)+k := by exact_mod_cast hb.2.1
  have hk : 0 ≤ (j:ℚ)+k*2 := by exact_mod_cast hb.2.2
  have ht := sub_pos.mpr hh
  have hs := sub_pos.mpr hl
  have hm := mul_nonneg hi w.hk.le
  have hm' := mul_nonneg hj ht.le
  have hm'' := mul_nonneg hk hs.le
  rcases hi.eq_or_lt with he|he
  · rcases hj.eq_or_lt with he'|he'
    · have h' : (j:ℚ)+k*2 ≠ 0 := by
        intro h0
        apply hn
        have h1 : i = 0 := by exact_mod_cast (show (i:ℚ) = 0 by linarith)
        have h2 : j = 0 := by exact_mod_cast (show (j:ℚ) = 0 by linarith)
        have h3 : k = 0 := by exact_mod_cast (show (k:ℚ) = 0 by linarith)
        rw [h1,h2,h3]; rfl
      nlinarith only [hm,hm',mul_pos (lt_of_le_of_ne hk (Ne.symm h')) hs]
    nlinarith only [hm,hm'',mul_pos he' ht]
  nlinarith only [hm',hm'',mul_pos he w.hk]

end Local

end

end QS.ClockCurve.Curve.ZeroPlace
