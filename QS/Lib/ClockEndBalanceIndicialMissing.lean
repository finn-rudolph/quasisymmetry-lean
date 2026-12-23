module

public import QS.Lib.ClockEndBalanceIndicialThree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The second harmonic would enter before the first one at
speed 3/4. Remove them in this order. At 7/16 neither fits
within the leading growth bounds. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Branch

open ActiveClock IntermediateField Coupled

variable {u : Curve} {w : EndPlace u} {t : ℂ} (h : Branch w 1 t)
include h

theorem missing_second (hr : w.index u.k = 3/4) (ht : t^2 = -11/8) : ¬u.present 2 2 := by
  intro hp
  have hi : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
  obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hi hp).1
  let e := u.cosMode 2 2/(u.K*u.k)
  have hk := h.fast.sign.hk
  have hne : e ≠ 0 := div_ne_zero hn (mul_ne_zero u.nK u.nk)
  have he : w.o e = 2*w.o u.z - 3*w.o u.k := by
    unfold e
    rw [w.law.div hn (mul_ne_zero u.nK u.nk),ho,w.law.mul _ _ u.nK u.nk,K,
      w.law.pow u.nk,Nat.cast_ofNat]
    ring
  have hh := hr
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hh
  have hg : Grid.Good w e := by
    refine ⟨div_mem (u.modes (by decide) hi).1 (mul_mem (pow_mem u.state.1 2) u.state.1),fun _ => ?_⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨f,a,b,r,hf,ha,hb,hv⟩ := h.choose hg hne (by linarith)
  have hl : w.o f.e < -w.o u.k := by linarith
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
  let v := r/(Complex.I*u.n^2*t)
  have hn' := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 u.nn)) h.fast.nt
  have he' : Complex.I*u.n^2*(t*v) = r := by rw [← mul_assoc]; exact mul_div_cancel₀ _ hn'
  have hh' : Early f 1 t a b 0 v := ⟨ha,hl,by rwa [mul_zero],by rw [he']; exact hb⟩
  obtain ⟨h₂,h₃,h₄⟩ := hh'.kill_two hr ht (by
    intro hv'
    have hz := (Place.small.unit hb (show r ≠ 0 from fun hz => hv' (by simp [v,hz]))).2
    rw [w.law.div hne f.nz] at hz
    rw [EndPlace.index,div_eq_iff w.pole.ne]
    linarith)
  exact hv ⟨h₂,h₃,by rw [← he',h₄,mul_zero,mul_zero]⟩

theorem missing_first (hr : w.index u.k = 3/4) (ht : t^2 = -11/8) : ¬u.present 1 1 := by
  intro hp
  have hi : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hi hp).1
  let e := u.cosMode 1 1/u.K
  have hk := h.fast.sign.hk
  have hne : e ≠ 0 := div_ne_zero hn u.nK
  have he : w.o e = w.o u.z - 2*w.o u.k := by
    unfold e
    rw [w.law.div hn u.nK,ho,K,w.law.pow u.nk,Nat.cast_one,one_mul,Nat.cast_ofNat]
  have hh := hr
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hh
  have hg : Grid.Good w e := by
    refine ⟨div_mem (u.modes (by decide) hi).1 (pow_mem u.state.1 2),fun _ => ?_⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨f,a,b,r,hf,ha,hb,hv⟩ := h.choose hg hne (by linarith)
  have hl : w.o f.e < -w.o u.k := by linarith
  obtain ⟨hz,_⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) (h.missing_second hr ht)
  let x := r/(Complex.I*u.n)
  have he' : Complex.I*u.n*x = r := mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero u.nn)
  have hh' : Early f 1 t a b x 0 := by
    refine ⟨ha,hl,by rw [he']; exact hb,?_⟩
    rw [cosMode,hz,zero_div,zero_div,mul_zero,mul_zero]
    exact Coupled.zero (Or.inl rfl)
  obtain ⟨h₂,h₃,h₄⟩ := hh'.kill_one hr ht (by
    intro hx'
    have h₀ := (Place.small.unit hb (show r ≠ 0 from fun hz => hx' (by simp [x,hz]))).2
    rw [w.law.div hne f.nz] at h₀
    rw [EndPlace.index,div_eq_iff w.pole.ne]
    linarith)
  exact hv ⟨h₂,h₃,by rw [← he',h₄,mul_zero]⟩

theorem absent : ¬u.present 1 1 ∧ ¬u.present 2 2 := by
  rcases h.cases with ⟨_,he,_⟩|⟨hr,_⟩|⟨hr,_,ht⟩
  · norm_num at he
  · have hg := h.fast.pair.hb.regular
    rw [K,← pow_succ] at hg
    exact ⟨w.forbidden h.fast.sign.hk (d := 2) (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.fast.pair.ha.regular
        (by norm_num [hr]),
      w.forbidden h.fast.sign.hk (d := 3) (by decide : 2 ≤ 4)
        (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hg (by norm_num [hr])⟩
  exact ⟨h.missing_first hr ht,h.missing_second hr ht⟩

end QS.ClockCurve.Curve.Rates.Indicial.Branch
