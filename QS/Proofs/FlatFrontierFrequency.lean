module

public import QS.Proofs.FlatFrontierObservationData
public import QS.Proofs.FlatFrontierSlopeFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FinCases

/-! Spectral coordinates for the seven constraint rows. The compact parameters are
the reciprocal square root of the azimuthal frequency, and a unit direction. -/

@[expose] public section

namespace QS.FrontierRows

open FlatCollar FrontierStrip Set

noncomputable section

def deg (i : Fin 7) := max 5 (i.val + 4)
def freq (n : ℤ) := (modeRoot n)⁻¹
def disk := Metric.closedBall (0 : ℂ) 1
def param (r : ℝ) (n : ℤ) := (freq n, direction r)
def boxP := disk ×ˢ square

theorem one_le {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  exact_mod_cast Int.one_le_abs hn

theorem sq_root (n : ℤ) : modeRoot n ^ 2 = Complex.I * n := by
  unfold modeRoot
  simp

theorem norm_root (n : ℤ) : ‖modeRoot n‖ = Real.sqrt |(n : ℝ)| := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, sq_root, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_intCast]

theorem root_ge {n : ℤ} (hn : n ≠ 0) : 1 ≤ ‖modeRoot n‖ := by
  rw [norm_root]
  exact Real.one_le_sqrt.mpr (one_le hn)

theorem root_ne {n : ℤ} (hn : n ≠ 0) : modeRoot n ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (root_ge hn))

theorem mu_ne (r : ℝ) {n : ℤ} (hn : n ≠ 0) : modeMu r n ≠ 0 := by
  unfold modeMu
  rw [← sq_root]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne') (pow_ne_zero _ (root_ne hn))

theorem mu_norm (r : ℝ) (n : ℤ) : ‖modeMu r n‖ = slopeNorm r * |(n : ℝ)| := by
  simp [modeMu,Complex.norm_intCast,abs_of_pos (slopeNorm_pos r)]

theorem norm_freq (n : ℤ) : ‖freq n‖ = (Real.sqrt |(n : ℝ)|)⁻¹ := by
  rw [freq,norm_inv,norm_root]

theorem freq_disk {n : ℤ} (hn : n ≠ 0) : freq n ∈ disk := by
  rw [disk,Metric.mem_closedBall,dist_zero_right,freq,norm_inv]
  exact inv_le_one_of_one_le₀ (root_ge hn)

theorem param_mem (r : ℝ) {n : ℤ} (hn : n ≠ 0) : param r n ∈ boxP :=
  ⟨freq_disk hn,direction_mem r⟩

theorem small_freq {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| → ‖freq n‖ ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (ε⁻¹ ^ 2)
  refine ⟨N,fun n hn => ?_⟩
  have h := Real.sqrt_le_sqrt (hN.le.trans hn)
  rw [Real.sqrt_sq (inv_pos.mpr he).le] at h
  rw [norm_freq, ← inv_inv ε]
  exact inv_anti₀ (inv_pos.mpr he) h

end

end QS.FrontierRows
