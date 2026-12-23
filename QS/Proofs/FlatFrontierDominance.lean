module

public import QS.Proofs.FlatFrontierDynamics
import QS.Proofs.FlatFrontierPropagate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! Local propagation of U and a lower bound for W on the full meridian, without estimating the
integral of a singular inverse. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology

noncomputable def localFactor (K : ℝ) := 2 * Real.exp (K*K)
noncomputable def globalFactor (L K : ℝ) := 2 * Real.exp (K*L)

theorem one_global {L K : ℝ} (hL : 0 < L) (hK : 1 ≤ K) : 1 ≤ globalFactor L K := by
  have := Real.one_le_exp (x := K*L) (by positivity)
  unfold globalFactor
  linarith

variable {f : Path} {L K Λ B ε : ℝ} (r : Regular f L K Λ) (h : Bounds f K Λ B ε)

include r h

theorem fast_bound (x : ℝ) : ‖f.U x‖ ≤ localFactor K * ε * B := by
  obtain ⟨s,hs,hh,hu,-⟩ := h.observe x
  have hK : 0 < K := zero_lt_one.trans_le r.constant
  have hl : 0 < Λ := zero_lt_one.trans_le r.scale
  have hd (t) : HasDerivAt f.U ((Complex.I * (f.a t : ℂ)) • f.U t + f.dU t) t := by
    rw [Path.dU,add_sub_cancel]
    exact (r.fast t).hasDerivAt
  have ha : K * Λ * (x-s) ≤ K * K := by rw [mul_assoc]; gcongr
  refine (propagate r.phase hd h.first (by positivity) (mul_nonneg h.nonneg h.pos.le)
    hs ha).trans ?_
  unfold localFactor
  calc _ ≤ (ε*B+ε*B) * Real.exp (K*K) := by gcongr
    _ = _ := by ring

theorem slow_bound (he : (localFactor K + 1) * ε * globalFactor L K ≤ 1) (x : ℝ) :
    B ≤ globalFactor L K * ‖f.W x‖ := by
  have hK : 0 < K := zero_lt_one.trans_le r.constant
  have hL := r.pos
  have h0 : 0 < localFactor K := by unfold localFactor; positivity
  have h1 : 0 ≤ (localFactor K + 1) * ε :=
    mul_nonneg (by positivity) h.nonneg
  have h2 := (le_mul_of_one_le_right h1 (one_global hL r.constant)).trans he
  have h3 : localFactor K * ε < 1 := by
    rcases h.nonneg.eq_or_lt with h'|h'
    · simp [← h']
    · nlinarith
  obtain ⟨m,hm⟩ := h.peak
  have hmax : B ≤ ‖f.W m‖ := hm.resolve_left (fun hm' =>
    (not_lt.mpr (hm'.trans (fast_bound r h m))) (mul_lt_of_lt_one_left h.pos h3))
  obtain ⟨y,hy,hy'⟩ := r.period.exists_mem_Ico hL m x
  rw [hy'] at hmax
  have hd (t) : HasDerivAt f.W ((Complex.I * (f.a t : ℂ)) • f.W t + f.dW t) t := by
    rw [smul_eq_mul,Path.dW,add_sub_cancel]
    exact (r.slow t).hasDerivAt
  have hv (t) : ‖f.dW t‖ ≤ K * (‖f.W t‖ + (localFactor K+1)*ε*B) := by
    refine (h.second t).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hK.le)
    linarith [fast_bound r h t]
  have ha : K*(y-x) ≤ K*L := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hK.le
  have hu := hmax.trans (propagate r.phase hd hv hK (mul_nonneg h1 h.pos.le) hy.1 ha)
  have ht := mul_le_mul_of_nonneg_right he h.pos.le
  unfold globalFactor at ht ⊢
  linarith

theorem nonzero (he : (localFactor K + 1) * ε * globalFactor L K ≤ 1) (x : ℝ) : f.W x ≠ 0 := by
  intro hz
  have hu := slow_bound r h he x
  rw [hz,norm_zero,mul_zero] at hu
  exact h.pos.not_ge hu

end QS.FrontierOrbit
