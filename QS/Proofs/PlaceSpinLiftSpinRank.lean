module

public import QS.Proofs.PlaceSpinLiftSpinMinor
public import QS.Proofs.PlaceSpinLiftSpinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Eliminating the two amplitudes at a noninteger order. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows

noncomputable section

def Range (b : Case) (R : ℚ) : Prop :=
  0 < R ∧ (R ≤ 1/2 ∨ b = .seven ∧ R ≤ 3)

variable {a : ℕ → ℂ} {b : Case} {R : ℚ}

theorem Legal.speed (l : Legal a b.g) : b.r.val a = b.speed := by
  have he := l.hb
  cases b <;> norm_num [Case.r,Case.speed,sc,val]
  · linear_combination 2 * he / 3
  · linear_combination 7 * he / 16

private theorem det {x y u v p t : ℂ} (hn : ¬(p = 0 ∧ t = 0))
    (h : x*p + y*t = 0) (k : u*p + v*t = 0) : x*v-y*u = 0 := by
  by_contra he
  apply hn
  constructor
  · apply mul_left_cancel₀ he
    linear_combination v*h-y*k
  · apply mul_left_cancel₀ he
    linear_combination x*k-u*h

theorem det_zero (l : Legal a b.g) (hn : ¬(a 10 = 0 ∧ a 11 = 0))
    (hQ : (q b.r (x 10) (x 11)).val a = 0)
    (B : Row) (ht : check b.g (linear b.r B) = true)
    (hB : (B b.r (x 10) (x 11)).val a = 0) :
    (minor b.r B).val a = 0 := by
  have col (L : Row) (hl : check b.g (linear b.r L) = true)
      (hz : (L b.r (x 10) (x 11)).val a = 0) :
      (L b.r (c 1) (c 0)).val a * a 10 + (L b.r (c 0) (c 1)).val a * a 11 = 0 := by
    have he := l.ok hl
    rw [linear,val_subF,hz,val,val,val,val,val] at he
    linear_combination -he
  rw [minor,val_subF,val,val]
  exact det hn (col q (linearQ b) hQ) (col B ht hB)

theorem no_pair (hr : Range b R) (ha : a 8 = R)
    (ht : a 18 ≠ 0) (hc : b.C.val a = 0) (hm : b.M.val a = 0) : False := by
  rcases hr with ⟨hp,hr⟩
  cases b with
  | full =>
    have hR : R ≤ 1/2 := hr.resolve_right (by simp)
    norm_num [Case.C,Case.M,fullC,fullM,quad,sqF,sc,val,ha,ht] at hc hm
    exact full_cut (g := a 18^2) hR (by linear_combination hc) (by linear_combination hm)
  | slow =>
    have hR : R ≤ 1/2 := hr.resolve_right (by simp)
    norm_num [Case.C,quad,sqF,sc,val,ha] at hc
    exact slow_cut hp hR (by linear_combination hc)
  | seven =>
    norm_num [Case.C,Case.M,quad,lin,sqF,sc,val,ha] at hm
    simp only [Case.C,val,lin,sc,ha] at hc
    push_cast at hc
    exact seven_cut hp (by linear_combination hc) (by linear_combination hm)

theorem rank (l : Legal a b.g) (ht : a 18 ≠ 0) (hr : Range b R) (ha : a 8 = R)
    (hQ : (q b.r (x 10) (x 11)).val a = 0)
    (hC : (cRow b.r (x 10) (x 11)).val a = 0)
    (hM : (mRow b.r (x 10) (x 11)).val a = 0) : a 10 = 0 ∧ a 11 = 0 := by
  by_contra h
  have hn := left_ne_zero_of_mul_eq_one l.hn
  have dc := det_zero l h hQ cRow (linearC b) hC
  have dm := det_zero l h hQ mRow (linearM b) hM
  have hc := l.ok (minorC b)
  have hm := l.ok (minorM b)
  have h₁ : (b.c₂ : ℂ) ≠ 0 := by cases b <;> norm_num [Case.c₂]
  have h₂ : (b.m₂ : ℂ) ≠ 0 := by cases b <;> norm_num [Case.m₂]
  have hf : b.factor.val a ≠ 0 := by
    have hR := hr.2
    cases b <;> norm_num [Case.factor,lin,sc,val,ha] <;> intro he
    · have hq : (R:ℚ) + -3 = 0 := by exact_mod_cast he
      simp at hR; linarith
    · have hq : 2*R + -9 = 0 := by exact_mod_cast he
      simp at hR; linarith
    · have hq : 7*R + -48 = 0 := by exact_mod_cast he
      rcases hR with hR|⟨_,hR⟩ <;> linarith
  rw [cTest,val_subF,val_sc,dc,mul_zero,zero_sub,neg_eq_zero,val_sc,val,val_power,val,val,val,val] at hc
  rw [mTest,val_subF,val_sc,dm,mul_zero,zero_sub,neg_eq_zero,val_sc,val,val_power,val,val] at hm
  simp [h₁,h₂,hn,ht,hf] at hc hm
  exact no_pair hr ha ht hc hm

end
end QS.PressurePlace.LiftJet.Spin
