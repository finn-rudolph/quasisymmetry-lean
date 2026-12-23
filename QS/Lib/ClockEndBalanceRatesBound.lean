module

public import QS.Lib.ClockEndBalanceEnvelopeEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Uniform harmonic bounds from the bounded chart to the k chart. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock Envelope MomentField IntermediateField

variable {u : Curve} {w : EndPlace u} {s : ℚ} {y : Ser}

namespace Signed

variable (h : Signed w s)
include h

theorem lower (hy : u.Y/y ∈ w.reg) (hn : y ≠ 0) (hi : w.o u.k ≤ w.o y) (hl : w.o y ≤ 0) :
    u.cosMode 1 1/u.K ∈ w.reg ∧ u.cosMode 2 2/(u.K*y) ∈ w.reg := by
  let b : Blend := ⟨low,mid,w.o u.k-w.o y,w.o y,sub_nonpos.mpr hi,hl,
    Or.inl rfl,Or.inr (Or.inl rfl)⟩
  have hy' : b.cost Level.y = w.o y := by norm_num [Blend.cost,b,low,mid]
  have ha : b.cost Level.a = 2*w.o u.k := by norm_num [Blend.cost,b,low,mid]; ring
  have hb : b.cost Level.b = 2*w.o u.k+w.o y := by norm_num [Blend.cost,b,low,mid]; ring
  have ho : OrdGe w.o u.Y (b.cost Level.y) := by
    by_cases h₀ : u.Y = 0
    · exact Or.inl h₀
    have hh := (w.mem.mp hy).resolve_left (div_ne_zero h₀ hn)
    rw [w.law.div h₀ hn] at hh
    rw [hy']
    exact Or.inr (sub_nonneg.mp hh)
  obtain ⟨hh,hg⟩ := h.bounds b (by dsimp [b]; ring) ho ha.le
  constructor
  · rw [K,w.mem,w.norm_ge,zero_add,Nat.cast_ofNat,← ha]
    exact hh
  by_cases hz : u.cosMode 2 2 = 0
  · rw [hz,zero_div]; exact w.reg.zero_mem
  refine Or.inr ?_
  rw [w.law.div hz (mul_ne_zero u.nK hn),w.law.mul _ _ u.nK hn,K,w.law.pow u.nk,
    Nat.cast_ofNat,sub_nonneg,← hb]
  exact hg.resolve_left hz

theorem bounded_modes (hy : u.Y ∈ w.reg) (hd : stable 23 Level.d tailD = true) :
    u.cosMode 1 1/u.K ∈ w.reg ∧ u.cosMode 2 2/u.K ∈ w.reg ∧
      u.cosMode 3 1/u.k^4 ∈ w.reg ∧ u.cosMode 3 3/u.k^4 ∈ w.reg := by
  let b : Blend := ⟨low,low,w.o u.k,0,h.hk.le,le_rfl,Or.inl rfl,Or.inl rfl⟩
  have hh : Basic w b := by
    refine ⟨by dsimp [b]; ring,h.hx.regular,h.hp.regular,?_⟩
    simpa only [Blend.cost,b,low,Int.cast_zero,zero_mul,zero_add] using! hy
  have ha := hh.first
  have hf := h.first_bound (by norm_num [Blend.cost,b,low] : b.cost Level.a ≤ 2*w.o u.k) ha
  have hg := hh.second hf
  obtain ⟨hi,hj⟩ := w.each_third (hh.third hd hf hg)
  simp only [Blend.cost,b,low,Int.cast_ofNat,mul_zero,add_zero] at hf hg hi hj
  simp only [K,w.mem,w.norm_ge,zero_add,Nat.cast_ofNat]
  exact ⟨hf,hg,hi,hj⟩

end Signed

namespace EndPlace

variable (v : EndPlace u)

theorem second_value (he : y ∈ u.E) (hn : y ≠ 0) (hl : v.o y ≤ 0) (hk : v.o u.k < 0)
    (hh : u.cosMode 2 2/(u.K*y) ∈ v.reg) :
    ∃ b : ℂ, AtValue v (u.cosMode 2 2/(u.K*y)) (Complex.I*(u.n^2*b)) ∧
      AtValue v (u.sinMode 2 2/(u.K*y)) (u.n^2*b) ∧
      (b ≠ 0 → 2*v.index u.k+v.index y = 2) ∧
      (b = 0 → 2*v.index u.k+v.index y = 2 → ¬u.present 2 2) := by
  have hm : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
  obtain ⟨a,ha⟩ := v.regular_value (div_mem (u.modes (by decide) hm).1
    (mul_mem (pow_mem u.state.1 2) he)) hh
  change AtValue v (u.cosMode 2 2/(u.K*y)) a at ha
  have hn' := pow_ne_zero 2 u.nn
  have hy := mul_ne_zero u.nK hn
  have exactOrd (hp : u.present 2 2) :
      u.cosMode 2 2/(u.K*y) ≠ 0 ∧
      v.o (u.cosMode 2 2/(u.K*y)) = 2*v.o u.z-(2*v.o u.k+v.o y) := by
    obtain ⟨h₀,h₁⟩ := (v.phase_exact (by decide) hm hp).1
    refine ⟨div_ne_zero h₀ hy,?_⟩
    rw [v.law.div h₀ hy,v.law.mul _ _ u.nK hn,h₁,K,v.law.pow u.nk,Nat.cast_ofNat]
  refine ⟨-Complex.I*a/u.n^2,?_,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hn',show Complex.I*(-Complex.I*a) = a by
      linear_combination -a*Complex.I_sq]
    exact ha
  · rw [mul_div_cancel₀ _ hn']
    have hs := (v.inv_K hk).mul (v.reg.mul_mem (v.inv_mem hl) (v.return_mode (by decide) hm))
    unfold AtValue at *
    convert hs.sub (Place.small.mul ha (v.const Complex.I)) using 1
    rw [map_mul,map_neg]
    have hK := u.nK
    field_simp
    ring
  · intro hne
    obtain ⟨h₀,h₁⟩ := Place.small.unit ha (show a ≠ 0 by intro e; apply hne; rw [e,mul_zero,zero_div])
    have hp : u.present 2 2 := by
      by_contra ht
      exact h₀ (by rw [cosMode,(inactive_zero u.hr u.hs (by decide) hm ht).1,zero_div])
    rw [(exactOrd hp).2] at h₁
    rw [index,index,← mul_div_assoc,← add_div,div_eq_iff v.pole.ne]
    linarith
  · intro h₀ h₁ hp
    have hne : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have hz : a = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp h₀).resolve_right hn')).resolve_left hne
    rw [AtValue,hz,map_zero,sub_zero] at ha
    have ht := ha.resolve_left (exactOrd hp).1
    rw [(exactOrd hp).2] at ht
    rw [index,index,← mul_div_assoc,← add_div,div_eq_iff v.pole.ne] at h₁
    linarith

end EndPlace

end QS.ClockCurve.Curve
