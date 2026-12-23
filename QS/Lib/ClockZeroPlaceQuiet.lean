module

public import QS.Lib.ClockZeroPlaceHalves
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Consequences of the simultaneous signed comparison. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code Pair

noncomputable section

variable {u : Curve} {v : Place} {j : ℂ}

structure Opposite (u : Curve) (v : Place) (j : ℂ) : Prop where
  quiet : Quiet u v (-j)
  pole : u.p ∉ v.reg
  bound : PhaseTest.q u j/u.K ∈ v.reg

namespace Quiet

theorem pair_bounds (h : Quiet u v j) (w : Local u v) (ho : w.θ ≤ v.o u.K) (ch : Small.Checks) :
    Pair.S u j/u.K ∈ v.reg ∨ Pair.R u j/u.K ∈ v.reg ∨ Pair.R u j*Pair.S u j/u.K ∈ v.reg := by
  by_contra! hp
  obtain ⟨hb,ha,hg⟩ := hp
  obtain ⟨hn,ha'⟩ := pole ha
  obtain ⟨hm,hb'⟩ := pole hb
  have na := (div_ne_zero_iff.mp hn).1
  have nb := (div_ne_zero_iff.mp hm).1
  have hg' := (pole hg).2
  rw [v.law.div na u.nK,ord_K] at ha'
  rw [v.law.div nb u.nK,ord_K] at hb'
  rw [v.law.div (mul_ne_zero na nb) u.nK,v.law.mul _ _ na nb,ord_K] at hg'
  have hs : v.small (Pair.S u j*u.K) := by
    rw [Pair.S,mul_assoc,mul_comm (c _)]
    exact (h.small_q j).mul (v.const _)
  have hr : v.small (Pair.R u j*u.K) := by rw [Pair.R,sub_mul]; exact h.p.sub hs
  have ra := ord_add na u.nK hr
  have rb := ord_add nb u.nK hs
  rw [ord_K] at ra rb
  apply Pair.impossible h w ho ch na nb
  all_goals simp only [v.law.inv na,v.law.inv nb]; linarith

theorem weak (h : Quiet u v j) (w : Local u v) (ho : w.θ ≤ v.o u.K)
    (hr : Pair.R u j ∈ v.reg) (hs : Pair.S u j ∈ v.reg) (hg : Pair.R u j*Pair.S u j/u.K ∈ v.reg) :
    ZeroOrd u v j := by
  have hp : u.p ∈ v.reg := by simpa only [Pair.R,sub_add_cancel] using v.reg.add_mem hr hs
  have hq : PhaseTest.q u j ∈ v.reg := by
    rw [(identities u j).1]
    exact v.reg.mul_mem (ofNat_mem _ 2) hs
  have hy : u.Y ∈ v.reg := by
    have hc : c j ≠ 0 := (map_ne_zero c).mpr (sign_ne h.sign)
    simpa only [PhaseTest.q,sub_sub_cancel,mul_div_cancel_left₀ _ hc] using
      v.div_const (v.reg.sub_mem hp hq) j
  obtain ⟨ht,hk⟩ := w.match_shift (h.speed w ho).1 h.tilt
  have h' : w.t*(PhaseTest.q u j/u.K) ∈ v.reg := by
    simpa only [div_mul_eq_mul_div,← mul_div_assoc] using v.reg.mul_mem hk hq
  refine ⟨w.hk,h.sign,w.shift_reg h.sign ht h',v.reg.mul_mem w.sK.regular hp,
    Or.inr ⟨hp,hy,?_⟩⟩
  have he : u.G = 4*(Pair.R u j*Pair.S u j) := by
    rw [PhaseTest.norm_id u h.sign,(identities u j).1]
    have hn := (identities u j).2
    rw [PhaseTest.q,map_neg] at hn
    linear_combination 2*Pair.S u j*hn
  rw [he,mul_div_assoc]
  exact v.reg.mul_mem (ofNat_mem _ 4) hg

theorem classify (h : Quiet u v j) (w : Local u v) (ho : w.θ ≤ v.o u.K)
    (ch : Small.Checks) : ZeroOrd u v j ∨ Opposite u v (-j) := by
  obtain ⟨ht,hk⟩ := w.match_shift (h.speed w ho).1 h.tilt
  rcases h.pair_bounds w ho ch with hs|hr|hg
  · have hq : PhaseTest.q u j/u.K ∈ v.reg := by
      rw [(identities u j).1,mul_div_assoc]
      exact v.reg.mul_mem (ofNat_mem _ 2) hs
    exact Or.inl ⟨w.hk,h.sign,w.shift_reg h.sign ht (v.reg.mul_mem w.st.regular hq),
      by rw [mul_comm]; exact h.p.regular,Or.inl hq⟩
  · by_cases hp : u.p ∈ v.reg
    · have ha : Pair.R u j ∈ v.reg := by
        simpa only [div_mul_cancel₀ _ u.nK] using v.reg.mul_mem hr w.sK.regular
      have hb : Pair.S u j ∈ v.reg := by
        simpa only [Pair.R,sub_sub_cancel] using v.reg.sub_mem hp ha
      apply Or.inl
      apply h.weak w ho ha hb
      simpa only [div_mul_eq_mul_div] using v.reg.mul_mem hr hb
    refine Or.inr ⟨by rwa [neg_neg],hp,?_⟩
    rw [(identities u j).2,mul_div_assoc]
    exact v.reg.mul_mem (ofNat_mem _ 2) hr
  by_cases hr : Pair.R u j ∈ v.reg
  · by_cases hs : Pair.S u j ∈ v.reg
    · exact Or.inl (h.weak w ho hr hs hg)
    have hp : u.p ∉ v.reg := fun hp => hs (by
      simpa only [Pair.R,sub_sub_cancel] using v.reg.sub_mem hp hr)
    obtain ⟨hn,ho'⟩ := pole hs
    have hb : Pair.R u j/u.K ∈ v.reg := by
      have hh := v.div_mem hg ho'.le
      rw [div_right_comm,mul_div_cancel_right₀ _ hn] at hh
      exact hh
    refine Or.inr ⟨by rwa [neg_neg],hp,?_⟩
    rw [(identities u j).2,mul_div_assoc]
    exact v.reg.mul_mem (ofNat_mem _ 2) hb
  obtain ⟨hn,ho'⟩ := pole hr
  have hs : Pair.S u j/u.K ∈ v.reg := by
    have hh := v.div_mem hg ho'.le
    rw [div_right_comm,mul_div_cancel_left₀ _ hn] at hh
    exact hh
  have hq : PhaseTest.q u j/u.K ∈ v.reg := by
    rw [(identities u j).1,mul_div_assoc]
    exact v.reg.mul_mem (ofNat_mem _ 2) hs
  exact Or.inl ⟨w.hk,h.sign,w.shift_reg h.sign ht (v.reg.mul_mem w.st.regular hq),
    by rw [mul_comm]; exact h.p.regular,Or.inl hq⟩

end Quiet

end

end QS.ClockCurve.Curve.ZeroPlace
