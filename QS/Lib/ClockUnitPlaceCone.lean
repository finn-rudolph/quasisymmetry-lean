module

public import QS.Lib.ClockUnitPlaceFaces
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Pass from endpoint weight checks to strict inequalities for the actual
orders. In the signed chart one needs all four vertices of -1 < b < a,
0 < a < 1. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

def Allows (v : Place) (l : Scales) (f : Grade → Bool) :=
  ∀ g, f g = true → g ≠ Grade.plain 0 → v.small (l.atG g)

variable {l : Scales} {f : Grade → Bool}

def leading (h : Allows v l f) : Window where
  l := l
  allow := f
  keep := false
  rel x a b := At v x a ∧ b = 0
  fixed a := ⟨At.fixed v a,rfl⟩
  add h k := ⟨h.1.add k.1,by rw [h.2,k.2,add_zero]⟩
  mul h k := ⟨h.1.mul k.1,by rw [h.2,k.2,mul_zero,zero_mul,add_zero]⟩
  unique h := ⟨h.1.eq (At.zero.mpr (Or.inl rfl)),h.2⟩
  lower hh hg hn := ⟨reg_scale hh.1.reg (h _ hg hn),by simp⟩

private theorem zp (v : Place) (hx : x ≠ 0) (d : ℤ) :
    v.o (x^d) = d*v.o x := by
  obtain ⟨n,rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [zpow_natCast,v.law.pow hx,Int.cast_natCast]
  rw [zpow_neg,zpow_natCast,v.law.inv (pow_ne_zero _ hx),v.law.pow hx,
    Int.cast_neg,Int.cast_natCast,neg_mul]

theorem graded (v : Place) (l : Scales) {g : Grade}
    (h : 0 < g.d*v.o l.t + g.p*v.o l.p + g.q*v.o l.q) :
    v.small (l.atG g) := by
  have ht := zpow_ne_zero g.d l.nt
  have hp := zpow_ne_zero g.p l.np
  have hq := zpow_ne_zero g.q l.nq
  exact Or.inr (by rwa [Scales.atG,v.law.mul _ _ (mul_ne_zero ht hp) hq,
    v.law.mul _ _ ht hp,zp v l.nt,zp v l.np,zp v l.nq])

private theorem vertex {a b s t : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hst : 0 < s) (ht : 0 < t)
    (hn : 0 < a ∨ 0 < b) : 0 < a*s + b*t := by
  rcases hn with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hst) (mul_nonneg hb ht.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hst.le) (mul_pos h ht)

theorem pure_ok (h : 0 < v.o l.t) : Allows v l pureG := by
  rintro ⟨d,p,q⟩ hc hn
  change ¬ (Grade.mk d p q = ⟨0,0,0⟩) at hn
  obtain ⟨rfl,rfl,hd⟩ : p = 0 ∧ q = 0 ∧ 0 ≤ d := of_decide_eq_true hc
  apply graded
  have hd' : 0 < d := lt_of_le_of_ne hd (fun he => hn (by rw [he]))
  simpa using mul_pos (show (0:ℚ) < d by exact_mod_cast hd') h

theorem low_ok (hp : 0 < v.o l.p) (ht : v.o l.p < v.o l.t) : Allows v l lowG := by
  rintro ⟨d,p,q⟩ hc hn
  simp only [ne_eq,Grade.plain,Grade.mk.injEq] at hn
  obtain ⟨rfl,hd,ha⟩ : q = 0 ∧ 0 ≤ d ∧ 0 ≤ d+p := of_decide_eq_true hc
  have he : 0 < d ∨ 0 < d+p := by omega
  have hh := vertex (a := (d:ℚ)) (b := d+p) (by exact_mod_cast hd) (by exact_mod_cast ha)
    (sub_pos.mpr ht) hp (by exact_mod_cast he)
  apply graded
  simp only [Int.cast_zero,zero_mul,add_zero]
  linarith

theorem high_ok (h₁ : v.o l.t < v.o l.q) (h₂ : v.o l.q < 2*v.o l.t) :
    Allows v l highG := by
  rintro ⟨d,p,q⟩ hc hn
  simp only [ne_eq,Grade.plain,Grade.mk.injEq] at hn
  obtain ⟨rfl,hd,ha⟩ : p = 0 ∧ 0 ≤ d+q ∧ 0 ≤ d+2*q := of_decide_eq_true hc
  have he : 0 < d+q ∨ 0 < d+2*q := by omega
  have hh := vertex (a := (d:ℚ)+q) (b := d+2*q) (by exact_mod_cast hd) (by exact_mod_cast ha)
    (sub_pos.mpr h₂) (sub_pos.mpr h₁) (by exact_mod_cast he)
  apply graded
  simp only [Int.cast_zero,zero_mul,add_zero]
  linarith

theorem near_ok (h₁ : -v.o l.t < v.o l.q) (h₂ : v.o l.q < v.o l.t) :
    Allows v l nearG := by
  rintro ⟨d,p,q⟩ hc hn
  simp only [ne_eq,Grade.plain,Grade.mk.injEq] at hn
  obtain ⟨rfl,hd,ha⟩ : p = 0 ∧ 0 ≤ d-q ∧ 0 ≤ d+q := of_decide_eq_true hc
  have he : 0 < d-q ∨ 0 < d+q := by omega
  have hh := vertex (a := (d:ℚ)-q) (b := d+q) (by exact_mod_cast hd) (by exact_mod_cast ha)
    (sub_pos.mpr h₂) (show 0 < v.o l.t + v.o l.q by linarith) (by exact_mod_cast he)
  apply graded
  simp only [Int.cast_zero,zero_mul,add_zero]
  linarith

theorem mid_ok (hp : 0 < v.o l.p) (ht : v.o l.p < v.o l.t)
    (h₁ : -v.o l.t < v.o l.q) (h₂ : v.o l.q < v.o l.p) : Allows v l midG := by
  rintro ⟨d,p,q⟩ hc hn
  simp only [ne_eq,Grade.plain,Grade.mk.injEq] at hn
  obtain ⟨hd,h₀,ha,hb⟩ : 0 ≤ d-q ∧ 0 ≤ d ∧ 0 ≤ d+p-q ∧ 0 ≤ d+p+q :=
    of_decide_eq_true hc
  apply graded
  change 0 < (d:ℚ)*v.o l.t+p*v.o l.p+q*v.o l.q
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have hh := mul_pos (neg_pos.mpr (show (q:ℚ) < 0 by exact_mod_cast hq))
      (sub_pos.mpr h₂)
    have h := mul_nonneg (show (0:ℚ) ≤ d+p+q by exact_mod_cast hb) hp.le
    have h' := mul_nonneg (show (0:ℚ) ≤ d by exact_mod_cast h₀) (sub_nonneg.mpr ht.le)
    linarith
  · have he : 0 < d ∨ 0 < d+p := by omega
    have hh := vertex (a := (d:ℚ)) (b := d+p) (by exact_mod_cast h₀)
      (by exact_mod_cast (show 0 ≤ d+p by omega)) (sub_pos.mpr ht) hp (by exact_mod_cast he)
    rw [Int.cast_zero]
    linarith
  · have hh := mul_pos (show (0:ℚ) < q by exact_mod_cast hq)
      (show 0 < v.o l.t + v.o l.q by linarith)
    have h := mul_nonneg (show (0:ℚ) ≤ d+p-q by exact_mod_cast ha) hp.le
    have h' := mul_nonneg (show (0:ℚ) ≤ d-q by exact_mod_cast hd) (sub_nonneg.mpr ht.le)
    linarith

end

end QS.ClockCurve.Curve.UnitPlace
