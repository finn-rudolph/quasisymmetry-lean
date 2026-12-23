module

public import QS.Lib.ClockEndBalanceGridFlat
public import QS.Lib.ClockEndBalanceSlowFirst
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! At exponent 5/2 the last oscillator is alone. Discarding
unknown integral coefficients of the axial variables and all lower
layers of the row is justified by Grid.polynomial. -/

public section

namespace QS.ClockCurve.Curve.Rates.SlowCase

open ActiveClock IntermediateField Linear Envelope Coupled

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t : ℂ}

theorem Linear.flat (h : Fit f t 0 0 0) (hc : Coupled.test = true) :
    f.Flat (lowerN u) := by
  let X := env f t 0 0 0
  let z := rapid w 1 t 0 0
  have h₁ : Linear.ap.val X = 0 := by rw [ap,Form.val,show Linear.A.val X = 0 from rfl,mul_zero]
  have h₂ (j : ℕ) : (response j).val X = 0 := by
    induction j with
    | zero => rw [response,by',Form.val,show Linear.B.val X = 0 from rfl,mul_zero]
    | succ j ih =>
      rw [response,Form.prod,Form.prod,Form.prod,Form.val,Form.val,Form.val,Form.val,ih,h₁,mul_zero,zero_mul,zero_add]
  have hh (i : ℕ) : (changeOf i).val X = 0 := by
    unfold changeOf
    split_ifs <;> simp only [Cap.Boundary.nilSlot,Form.val,Int.cast_one,Int.cast_neg,
      add_neg_cancel,h₁,h₂,show Linear.U.val X = 0 from rfl,mul_zero]
  have hs (i : ℕ) (hi : i < 39) : f.Flat (Cap.scaled u mid.wt z.jets i) := by
    have he := h.slot i hi
    rw [hh] at he
    exact ⟨_,he⟩
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1
  have he := Grid.polynomial hs hb
  rw [Point.masked_value _ _ ha,show (4:ℤ) = ((4:ℕ):ℤ) from rfl,Cap.scaled_nat] at he
  exact he

namespace Limit

variable (h : Limit w t)
include h

theorem fit_axial {a b : ℂ} (h₀ : Axial f t a b) : Fit f t a b 0 := by
  obtain ⟨ha,hb⟩ := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.first_missing
  have he : f.Has 0 0 0 := by simpa using f.const 0
  exact ⟨h,h₀.tilt,h₀.rate,h₀.spin,
    by rwa [cosMode,ha,zero_div,mul_zero],by rwa [sinMode,hb,zero_div,mul_zero]⟩

theorem third_bound (hc : Coupled.test = true) : u.cosMode 3 3/u.k^4 ∈ w.reg := by
  obtain ⟨l,m,hv⟩ := h.coupled.result hc (h.coupled.positive_waves rfl (by rw [h.index]; norm_num))
  exact hv.three.regular

theorem no_early (hc : Coupled.test = true) : u.NoEarly := by
  have hh := w.forbidden h.signed.hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)
    (h.third_bound hc) (by rw [h.index]; norm_num)
  exact ⟨h.first_missing,h.absent,hh⟩

theorem isolated (hc : Coupled.test = true) : lowerN u = c 72 * (u.cosMode 3 1/u.k^4) := by
  obtain ⟨ha,hb⟩ := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.first_missing
  obtain ⟨hd,he⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h.absent
  obtain ⟨hf,_⟩ := inactive_zero u.hr u.hs (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3) (h.no_early hc).2.2
  have hq := exactN u
  have hp : Coupled.first u = 0 := by simp [Coupled.first,sinMode,cosMode,ha,hb]
  have hg : polarN u = 0 := by simp [polarN,Coupled.second,other,cosMode,sinMode,hd,he]
  have hz : u.cosMode 3 3 = 0 := hf
  rw [hp,mul_zero,hg,add_zero,add_zero,j₃,hz,mul_zero,add_zero,map_neg] at hq
  apply sub_eq_zero.mp
  convert hq using 1
  ring

theorem last_missing (hc : Coupled.test = true) : ¬u.present 3 1 := by
  intro hp
  have hi : TransportPairs.slot 3 1 := by unfold TransportPairs.slot; decide
  obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hi hp).1
  let e := u.cosMode 3 1/u.k^4
  have hne : e ≠ 0 := div_ne_zero hn (pow_ne_zero _ u.nk)
  have hoe : w.o e = w.o u.z-4*w.o u.k := by
    unfold e
    rw [w.law.div hn (pow_ne_zero _ u.nk),ho,w.law.pow u.nk,Nat.cast_one,one_mul,Nat.cast_ofNat]
  have hk := h.signed.hk
  have hr := h.clock
  have hg : Grid.Good w e := by
    refine ⟨div_mem (u.modes (by decide) hi).1 (pow_mem u.state.1 4),fun _ => ?_⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨f,a,b,r,_,ha,hb,hv⟩ := h.select hg hne (by linarith)
  have hs := h.fit_axial ha
  obtain ⟨rfl,rfl⟩ := hs.system.trivial (h.min_index f) rfl
  obtain ⟨d,hd⟩ := Linear.flat hs hc
  rw [h.isolated hc] at hd
  have hx := ((f.const 72).mul (f.lift hb)).unique hd
  rw [mul_zero,add_zero] at hx
  exact hv ⟨rfl,rfl,(mul_eq_zero.mp hx).resolve_left (by norm_num)⟩

theorem finish (hc : Coupled.test = true) : u.Slow :=
  ⟨h.slow_signature,h.no_early hc,h.last_missing hc⟩

end Limit

end QS.ClockCurve.Curve.Rates.SlowCase
