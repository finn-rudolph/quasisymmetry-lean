module

public import QS.Lib.ClockZeroPlaceSmallCode
public import QS.Lib.ClockZeroPlaceSpeed
public import QS.Lib.ClockZeroPlaceSteep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Order regions for vanishing initial spin

The two signed halves have exponents m,z smaller than two. While
neither is O(K) and their product is not O(K), the point (m,z)
is in the interior of a pentagon. On the opposing sign chart the
later test needs only the rectangle 0 < m < 2, -4 < z < 0.
-/

public section

namespace QS.ClockCurve.Curve.ZeroPlace

open UnitPlace Code PressurePlace

variable {u : Curve} {v : Place} {r s : Ser}

theorem onlyK {i j k : ℤ} (hn : (i,j,k) ≠ (0 : Vec))
    (hi : 0 ≤ (i:ℚ)) (hj : (j:ℚ) = 0) (hk : (k:ℚ) = 0) : 0 < (i:ℚ) := by
  refine hi.lt_of_ne (fun h => hn ?_)
  rw [show i = 0 by exact_mod_cast h.symm,show j = 0 by exact_mod_cast hj,
    show k = 0 by exact_mod_cast hk]
  rfl

namespace Local

variable (w : Local u v)

theorem pentagon (hs : s ≠ 0) (hr : r ≠ 0)
    (hl : -2*v.o u.k < v.o s) (hh : v.o s < 2*v.o u.k)
    (hl' : -2*v.o u.k < v.o r) (hh' : v.o r < 2*v.o u.k)
    (ha : -2*v.o u.k < v.o s+v.o r) :
    Inside (w.scales hs hr) v Small.pentagon := by
  rintro ⟨i,j,k⟩ hb hn
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o s + (k:ℚ)*v.o r
  simp only [Small.pentagon,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,dot,mul_one,mul_zero,add_zero] at hb
  have a : 0 ≤ (i:ℚ)+j*2+k*2 := by exact_mod_cast hb.1
  have b : 0 ≤ (i:ℚ)+j*2+k*(-2) := by exact_mod_cast hb.2.1
  have c : 0 ≤ (i:ℚ)+j*(-2)+k*2 := by exact_mod_cast hb.2.2.1
  have d : 0 ≤ (i:ℚ)+k*(-2) := by exact_mod_cast hb.2.2.2.1
  have e : 0 ≤ (i:ℚ)+j*(-2) := by exact_mod_cast hb.2.2.2.2
  rcases lt_or_ge (j:ℚ) 0 with hj|hj
  · rcases le_total (k:ℚ) 0 with hk|hk
    · nlinarith only [mul_nonneg a w.hk.le,mul_neg_of_neg_of_pos hj (sub_pos.mpr hh),
        mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hh'.le)]
    nlinarith only [mul_nonneg b w.hk.le,mul_neg_of_neg_of_pos hj (sub_pos.mpr hh),
      mul_nonneg hk (sub_nonneg.mpr hl'.le)]
  rcases lt_or_ge (k:ℚ) 0 with hk|hk
  · nlinarith only [mul_nonneg c w.hk.le,mul_nonneg hj (sub_nonneg.mpr hl.le),
      mul_neg_of_neg_of_pos hk (sub_pos.mpr hh')]
  rcases lt_trichotomy (j:ℚ) k with h|h|h
  · nlinarith only [mul_nonneg d w.hk.le,mul_pos (sub_pos.mpr h) (sub_pos.mpr hl'),
      mul_nonneg hj (sub_nonneg.mpr ha.le)]
  · rcases hj.eq_or_lt with h'|h'
    · have hp := onlyK hn (by linarith) h'.symm (by linarith)
      rw [← h,← h']
      simpa using mul_pos hp w.hk
    rw [← h]
    nlinarith only [mul_nonneg e w.hk.le,mul_pos h' (sub_pos.mpr ha)]
  nlinarith only [mul_nonneg e w.hk.le,mul_pos (sub_pos.mpr h) (sub_pos.mpr hl),
    mul_nonneg hk (sub_nonneg.mpr ha.le)]

theorem box (hs : s ≠ 0) (hr : r ≠ 0)
    (hl : 0 < v.o s) (hh : v.o s < 2*v.o u.k)
    (hl' : -4*v.o u.k < v.o r) (hh' : v.o r < 0) :
    Inside (w.scales hs hr) v Small.box := by
  rintro ⟨i,j,k⟩ hb hn
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o s + (k:ℚ)*v.o r
  simp only [Small.box,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,dot,mul_one,mul_zero,add_zero] at hb
  have a : 0 ≤ (i:ℚ) := by exact_mod_cast hb.1
  have b : 0 ≤ (i:ℚ)+j*2 := by exact_mod_cast hb.2.1
  have c : 0 ≤ (i:ℚ)+k*(-4) := by exact_mod_cast hb.2.2.1
  have d : 0 ≤ (i:ℚ)+j*2+k*(-4) := by exact_mod_cast hb.2.2.2
  rcases lt_or_ge (j:ℚ) 0 with hj|hj
  · rcases le_total (k:ℚ) 0 with hk|hk
    · nlinarith only [mul_nonneg b w.hk.le,mul_neg_of_neg_of_pos hj (sub_pos.mpr hh),
        mul_nonneg_of_nonpos_of_nonpos hk hh'.le]
    nlinarith only [mul_nonneg d w.hk.le,mul_neg_of_neg_of_pos hj (sub_pos.mpr hh),
      mul_nonneg hk (sub_nonneg.mpr hl'.le)]
  rcases lt_trichotomy (k:ℚ) 0 with hk|hk|hk
  · nlinarith only [mul_nonneg a w.hk.le,mul_nonneg hj hl.le,mul_pos_of_neg_of_neg hk hh']
  · rcases hj.eq_or_lt with h|h
    · have hp := onlyK hn a h.symm hk
      rw [hk,← h]
      simpa using mul_pos hp w.hk
    rw [hk]
    simpa using add_pos_of_nonneg_of_pos (mul_nonneg a w.hk.le) (mul_pos h hl)
  nlinarith only [mul_nonneg c w.hk.le,mul_nonneg hj hl.le,mul_pos hk (sub_pos.mpr hl')]

theorem edge (hs : s ≠ 0) (hl : 0 < v.o s) (hh : v.o s < 2*v.o u.k) :
    Inside (w.scales hs w.nt) v Small.edge := by
  rintro ⟨i,j,k⟩ hb hn
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o s + (k:ℚ)*v.o w.t
  rw [w.ot]
  simp [Small.edge,dot] at hb
  have a : 0 ≤ (i:ℚ) := by exact_mod_cast hb.1
  have b : 0 ≤ (i:ℚ)+j*2 := by exact_mod_cast hb.2.1
  have c : 0 ≤ (k:ℚ) := by exact_mod_cast hb.2.2
  rcases lt_trichotomy (j:ℚ) 0 with hj|hj|hj
  · nlinarith only [mul_nonneg b w.hk.le,mul_neg_of_neg_of_pos hj (sub_pos.mpr hh),
      mul_nonneg c w.pos.le]
  · rw [hj,zero_mul,add_zero]
    rcases c.eq_or_lt with h|h
    · rw [← h,zero_mul,add_zero]
      exact mul_pos (onlyK hn a hj h.symm) w.hk
    exact add_pos_of_nonneg_of_pos (mul_nonneg a w.hk.le) (mul_pos h w.pos)
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg a w.hk.le)
    (mul_pos hj hl)) (mul_nonneg c w.pos.le)

theorem K_rate {l : Scales} {a : Vec} (ht : v.o u.K = w.θ)
    {d : ℚ} (hd : l.order v a = d*v.o u.k) (x : ℂ) :
    Rate w.toChart l a (2*x) (d*x) := by
  rw [Rate,← ht,ord_K,hd]
  push_cast
  ring

end Local

end QS.ClockCurve.Curve.ZeroPlace
