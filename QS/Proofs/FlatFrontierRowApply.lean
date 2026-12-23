module

public import QS.Proofs.FlatFrontierRowElim
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Smoothness of the correction and elimination coefficients. -/

@[expose] public section

namespace QS.FrontierRows

open Set FlatCollar FrontierStrip Matrix Filter Topology
open scoped ContDiff

theorem mix_smooth (i : Fin 6) : ContDiff ℝ ∞ (mix i) := by
  unfold mix
  exact (contDiff_fst.pow _).mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).pow _)

theorem scaleRow_le (i : Fin 7) {p : Param} (hp : p ∈ boxP) : ‖scaleRow i p‖ ≤ 1 := by
  have ht := Metric.mem_closedBall.mp hp.1
  rw [dist_zero_right] at ht
  have ha : ‖(p.2.2 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hp.2.2
  rw [scaleRow,scale,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow]
  have hb : ∀ i : ℕ, ‖p.1‖ ^ i ≤ 1 := fun _ => pow_le_one₀ (norm_nonneg _) ht
  exact (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (by positivity) (hb _)).trans (pow_le_one₀ (norm_nonneg _) ha))).trans (hb _)

variable {W : Model} {d : FlatCollar} {ε₀ ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ} (hw : Valid W d ε₀ ε G k θ γ)

include hw

theorem Valid.corr_smooth {p : Param} {y : Plane} (hp : p ∈ boxP) (hy : y.1 ∈ Icc 0 ε)
    (he : (W.corner (p.1,y)).det ≠ 0) : ContDiffAt ℝ ∞ W.corr (p,y) := by
  have hwgt := hw.weights_smooth hp.1 hy he
  unfold Model.corr
  refine ((hw.rem 6).smooth p hp y hy).sub (ContDiffAt.sum fun i _ => ?_)
  exact ((((contDiffAt_pi.mp hwgt i).comp (p,y)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)).mul
    ((mix_smooth i).contDiffAt.comp (p,y) contDiffAt_fst)).smul
    (hw.b_smooth i.castSucc hp hy))

theorem Valid.elim_smooth {p : Param} {y : Plane} (hp : p ∈ boxP) (hy : y.1 ∈ Icc 0 ε)
    (he : (W.corner (p.1,y)).det ≠ 0) : ContDiffAt ℝ ∞ W.elim (p,y) := by
  have hs : ContDiff ℝ ∞ fac :=
    contDiff_fst.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd.snd)
  exact (((hw.lead 6).smooth _ hp.2 y hy).comp (p,y)
    (contDiffAt_fst.snd.prodMk contDiffAt_snd)).add
    ((hs.contDiffAt.comp (p,y) contDiffAt_fst).smul (hw.corr_smooth hp hy he))

end QS.FrontierRows
