module

public import QS.Lib.ClockEndBalanceEnvelopeRows
public import QS.Lib.ClockEndBalanceBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Separate the positive Fourier modes and bound their growth. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open MomentField ActiveClock Envelope EndPlace

variable {u : Curve} {v : EndPlace u} {s : ℚ}

structure Signed (v : EndPlace u) (s : ℚ) : Prop where
  hk : v.o u.k < 0
  sign : s = 1 ∨ s = -1
  hx : AtValue v u.x (rate u (-s))

theorem EndPlace.sign_exists (w : EndPlace u) (hk : w.o u.k < 0) : ∃ s, Signed w s := by
  rcases w.signed_pole hk with h|h
  · exact ⟨1,hk,Or.inl rfl,by simpa [rate,AtValue] using h⟩
  · exact ⟨-1,hk,Or.inr rfl,by simpa [rate,AtValue] using h⟩

theorem EndPlace.return_mode (w : EndPlace u) {j m : ℕ} (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) :
    u.sinMode j m + c Complex.I*u.cosMode j m ∈ w.reg := by
  have he : u.sinMode j m+c Complex.I*u.cosMode j m =
      c Complex.I*(u.cosMode j m-c Complex.I*u.sinMode j m) := by
    linear_combination u.sinMode j m*ci_sq
  rw [he,u.minus hj hm]
  exact w.reg.mul_mem (w.const _) (w.reg.mul_mem (w.const _) (w.reg.pow_mem (w.inv_mem w.pole.le) _))

theorem EndPlace.each_third (w : EndPlace u) {t : ℚ}
    (ht : OrdGe w.o (c (-72)*u.cosMode 3 1+c 216*u.cosMode 3 3) t) :
    OrdGe w.o (u.cosMode 3 1) t ∧ OrdGe w.o (u.cosMode 3 3) t := by
  have h₁ : OrdGe w.o (u.cosMode 3 1) (w.o u.z) := by
    have hm : TransportPairs.slot 3 1 := by unfold TransportPairs.slot; decide
    by_cases ha : u.present 3 1
    · exact OrdGe.of_eq (by simpa only [Nat.cast_one,one_mul] using (w.phase_exact (by decide) hm ha).1.2)
    exact Or.inl (inactive_zero u.hr u.hs (by decide) hm ha).1
  have h₃ : OrdGe w.o (u.cosMode 3 3) t := by
    have hm : TransportPairs.slot 3 3 := by unfold TransportPairs.slot; decide
    by_cases ha : u.present 3 3
    swap
    · exact Or.inl (inactive_zero u.hr u.hs (by decide) hm ha).1
    obtain ⟨hn,he⟩ := (w.phase_exact (by decide) hm ha).1
    have hu : c 216 ≠ 0 := (map_ne_zero c).mpr (by norm_num)
    have h₂ := w.law.ge_mul (w.mem.mp (w.const (-72))) h₁
    rw [zero_add] at h₂
    have hh := w.law.ge_sub (ht.mono (min_le_left t (w.o u.z))) (h₂.mono (min_le_right _ _))
    rw [add_sub_cancel_left] at hh
    have h₄ := (w.cancel hu (w.ord_c hu) hh).resolve_left hn
    rw [min_le_iff] at h₄
    refine Or.inr (h₄.resolve_right ?_)
    rw [he,Nat.cast_ofNat]
    linarith [w.pole]
  have h₂ := w.law.ge_mul (w.mem.mp (w.const 216)) h₃
  rw [zero_add] at h₂
  have hh := w.law.ge_sub ht h₂
  rw [add_sub_cancel_right] at hh
  have hu : c (-72) ≠ 0 := (map_ne_zero c).mpr (by norm_num)
  exact ⟨w.cancel hu (w.ord_c hu) hh,h₃⟩

namespace Signed

variable (h : Signed v s)
include h

theorem hp : AtValue v u.p (rate u (v.index u.k-s)) := by
  have hh : AtValue v u.P (rate u (v.index u.k)) := v.speed_near
  rw [u.pn]
  convert hh.add h.hx using 1
  simp only [rate,Rat.cast_sub,Rat.cast_neg]
  ring

theorem early (hr : v.index u.k < 1/2) : v.o (2*(u.p-c (Complex.I*u.n))) = 0 ∧
    2*(u.p-c (Complex.I*u.n)) ≠ 0 := by
  have ht := (AtValue.fixed v 2).mul (h.hp.sub (AtValue.fixed v (Complex.I*u.n)))
  rw [map_ofNat] at ht
  have hn : 2*(rate u (v.index u.k-s)-Complex.I*u.n) ≠ 0 := by
    apply mul_ne_zero two_ne_zero
    apply sub_ne_zero.mpr
    intro he
    have he' := mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero u.nn)
      (show Complex.I*u.n*((v.index u.k-s:ℚ):ℂ) = Complex.I*u.n*1 by rw [mul_one]; exact he)
    have eq : v.index u.k-s = 1 := by exact_mod_cast he'
    rcases h.sign with hs|hs <;> linarith [v.positive h.hk]
  exact (Place.small.unit ht hn).symm

theorem first_bound {t : ℚ} (ht : t ≤ 2*v.o u.k)
    (hp : OrdGe v.o (2*u.p*u.cosMode 1 1+2*c u.n*u.sinMode 1 1) t) :
    OrdGe v.o (u.cosMode 1 1) t := by
  by_cases ha : u.present 1 1
  swap
  · exact Or.inl (inactive_zero u.hr u.hs (by decide)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) ha).1
  have hm : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  by_cases hr : 1/2 ≤ v.index u.k
  · rw [index,le_div_iff_of_neg v.pole] at hr
    refine Or.inr ?_
    rw [(v.phase_exact (by decide) hm ha).1.2,Nat.cast_one,one_mul]
    linarith
  obtain ⟨ho,hn⟩ := h.early (lt_of_not_ge hr)
  have hu := v.reg.mul_mem (v.const (2*u.n)) (v.return_mode (by decide) hm)
  have hc := (v.mem.mp hu).mono (show t ≤ 0 by linarith [h.hk])
  apply v.cancel hn ho
  convert v.law.ge_sub hp hc using 1
  rw [map_mul,map_mul,map_ofNat]
  ring

theorem bounds (b : Blend) (hk : v.o u.k = b.t+b.z) (hy : OrdGe v.o u.Y (b.cost Level.y))
    (ha : b.cost Level.a ≤ 2*v.o u.k) :
    OrdGe v.o (u.cosMode 1 1) (b.cost Level.a) ∧
    OrdGe v.o (u.cosMode 2 2) (b.cost Level.b) := by
  have he : Basic v b := ⟨hk,h.hx.regular,h.hp.regular,hy⟩
  have hf := h.first_bound ha he.first
  have hg := he.second hf
  exact ⟨hf,hg⟩

end Signed

end QS.ClockCurve.Curve
