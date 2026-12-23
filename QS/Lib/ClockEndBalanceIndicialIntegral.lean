module

public import QS.Lib.ClockEndBalanceIndicialMissing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! No off-grid axial input through half the order tested in C42.
The singular determinant at 7/16 requires a separate use of M. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Axis

open ActiveClock Coupled

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b : ℂ}

theorem quiet (h : Axis f 1 t a b) :
    Fit f 1 t a b 0 0 ∧ AtValue w (Coupled.lowerM u/f.e) 0 := by
  obtain ⟨ha,hb⟩ := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.branch.absent.1
  obtain ⟨hd,he⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h.branch.absent.2
  constructor
  · refine ⟨h,?_,?_,?_,?_⟩ <;> simpa [cosMode,sinMode,ha,hb,hd,he] using f.const 0
  have hm := exactM u
  have hp : Coupled.first u = 0 := by simp [Coupled.first,sinMode,cosMode,ha,hb]
  have hg : polarM u = 0 := by simp [polarM,Coupled.second,other,cosMode,sinMode,hd,he]
  rw [hp,mul_zero,hg,add_zero,add_zero] at hm
  rw [hm,zero_div]
  exact Coupled.zero (Or.inl rfl)

theorem seven (h : Axis f 1 t a b) (hr : w.index u.k = 7/16) (ht : t^2 = 1/32)
    (hl : -21/32 ≤ w.index f.e) : a = 0 ∧ b = 0 := by
  obtain ⟨hh,hm⟩ := h.quiet
  have he := hh.system
  rw [hr,ht] at he
  by_cases hz : w.index f.e = -9/16
  · rw [hz] at he
    have hv := hh.residual rfl hm (by rw [hr,ht,hz]; push_cast; exact he.seven_pivot.1)
    rw [hr,ht,hz] at hv
    push_cast at hv
    exact he.seven_kill ((mul_eq_zero.mp hv).resolve_left (pow_ne_zero 2 u.nn))
  exact he.seven hl (div_neg_of_pos_of_neg f.pos w.pole) hz

theorem positive (h : Axis f 1 t a b) (hl : 2*w.o f.e ≤ -3*w.o u.k) :
    a = 0 ∧ b = 0 := by
  rcases h.branch.cases with ⟨_,he,_⟩|⟨hr,_,ht⟩|⟨hr,_,ht⟩
  · norm_num at he
  · apply h.seven hr ht
    rw [EndPlace.index,div_eq_iff w.pole.ne] at hr
    rw [EndPlace.index,le_div_iff_of_neg w.pole]
    linarith
  have he := h.quiet.1.system
  rw [hr,ht] at he
  apply he.third _ (div_neg_of_pos_of_neg f.pos w.pole)
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hr
  rw [EndPlace.index,le_div_iff_of_neg w.pole]
  linarith

theorem negative (h : Axis f (-1) t a b) (hl : w.o f.e < -w.o u.k) :
    a = 0 ∧ b = 0 := by
  rcases h.branch.cases with ⟨hr,_,ht⟩|⟨_,he,_⟩|⟨_,he,_⟩
  swap
  · norm_num at he
  swap
  · norm_num at he
  have hh := hr
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hh
  have h₁ : AtValue w (u.cosMode 1 1/u.K/f.e) 0 := by
    apply Coupled.zero
    have hm : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
    by_cases h₀ : u.present 1 1
    · obtain ⟨hx,hy⟩ := (w.phase_exact (by decide) hm h₀).1
      right
      rw [w.law.div (div_ne_zero hx u.nK) f.nz,w.law.div hx u.nK,hy,K,w.law.pow u.nk,
        Nat.cast_one,Nat.cast_ofNat]
      linarith
    obtain ⟨hz,_⟩ := inactive_zero u.hr u.hs (by decide) hm h₀
    left
    rw [cosMode,hz,zero_div,zero_div]
  have h₂ : AtValue w (u.cosMode 2 2/(u.K*u.k)/f.e) 0 := by
    apply Coupled.zero
    have hm : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
    by_cases h₀ : u.present 2 2
    · obtain ⟨hx,hy⟩ := (w.phase_exact (by decide) hm h₀).1
      right
      rw [w.law.div (div_ne_zero hx (mul_ne_zero u.nK u.nk)) f.nz,
        w.law.div hx (mul_ne_zero u.nK u.nk),hy,w.law.mul _ _ u.nK u.nk,
        K,w.law.pow u.nk,Nat.cast_ofNat]
      linarith
    obtain ⟨hz,_⟩ := inactive_zero u.hr u.hs (by decide) hm h₀
    left
    rw [cosMode,hz,zero_div,zero_div]
  have hm : Early f (-1) t a b 0 0 :=
    ⟨h,hl,by rwa [mul_zero],by rwa [mul_zero,mul_zero]⟩
  have he := hm.fit.system
  rw [hr,ht] at he
  apply he.neg _ (div_neg_of_pos_of_neg f.pos w.pole)
  rw [EndPlace.index,le_div_iff_of_neg w.pole]
  linarith

end QS.ClockCurve.Curve.Rates.Indicial.Axis
