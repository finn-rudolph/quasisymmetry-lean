module

public import QS.Proofs.FlatFrontierFixedDatum
import QS.Proofs.FlatFrontierFixedFlat
import QS.Proofs.FlatFrontierSeqPair
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Restoring the chart azimuth. Its unit factor is independent of the level, so the very same
estimate holds for every azimuth. -/

public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem chart_shift (g : E3 → ℝ) (n : ℤ) {ψ} (hψ : ψ ∈ Icc (-d.ε) d.ε) (m φ : ℝ) :
    chartMode d g n (ψ,m,φ) = Complex.exp (Complex.I * n * (φ : ℂ)) *
      d.fieldMode g n (ψ,m) := by
  let f (z : ℝ) := (g (d.χ (ψ,m,z)) : ℂ)
  have he : Function.Periodic f (2*Real.pi) := by
    intro z
    have H : d.χ (ψ,m,z+2*Real.pi) = d.χ (ψ,m,z) :=
      (hv.fibers _ ⟨hψ,trivial⟩ _ ⟨hψ,trivial⟩).mpr
        ⟨rfl,⟨0,by simp⟩,⟨1,by simp⟩⟩
    exact congrArg (fun x => (g x : ℂ)) H
  refine Eq.trans ?_ (FlatFrontierComponents.shiftedCoeff he n φ)
  change fourierCoeffOn Real.two_pi_pos
    (fun z => (g (rotatePoint d.o d.e z (d.χ (ψ,m,φ))) : ℂ)) n = _
  simp only [FlatFixedFlat.rotate_chart hv hψ]
  rfl

theorem chart_norm (g : E3 → ℝ) (n : ℤ) {ψ} (hψ : ψ ∈ Icc (-d.ε) d.ε) (m φ : ℝ) :
    ‖chartMode d g n (ψ,m,φ)‖ = ‖d.fieldMode g n (ψ,m)‖ := by
  rw [chart_shift hv g n hψ,norm_mul,FrontierSeq.norm_phase,one_mul]

theorem chart_X_norm (g : E3 → ℝ) (n : ℤ) {ψ} (hψ : ψ ∈ Ioo (-d.ε) d.ε) (m φ : ℝ) :
    ‖deriv (fun z => chartMode d g n (z,m,φ)) ψ‖ = ‖chartX (d.fieldMode g n) (ψ,m)‖ := by
  have he : (fun z => chartMode d g n (z,m,φ)) =ᶠ[𝓝 ψ] fun z =>
      Complex.exp (Complex.I * n * (φ : ℂ)) * d.fieldMode g n (z,m) := by
    filter_upwards [Icc_mem_nhds hψ.1 hψ.2] with z hz using chart_shift hv g n hz m φ
  rw [he.deriv_eq,deriv_const_mul_field,norm_mul,FrontierSeq.norm_phase,one_mul]
  rfl

theorem budget_of_chart {n : ℤ} {ψ δ A : ℝ} (hψ : ψ ∈ Ioc 0 d.ε)
    (h : ∀ m φ : ℝ, ∀ i : Fin 5, ‖chartMode d (ampField d i) n (ψ,m,φ)‖ ≤ A) :
    datum d n δ ψ (A + d.F ψ ^ (2 - δ)) := by
  have hx : ψ ∈ Icc (-d.ε) d.ε := ⟨(neg_neg_of_pos hv.width).le.trans hψ.1.le,hψ.2⟩
  have ha := (norm_nonneg _).trans (h 0 0 0)
  obtain ⟨y,-,hy⟩ := (hv.maximum ψ hψ).1
  have hf : 0 ≤ d.F ψ := hy ▸ norm_nonneg _
  refine ⟨le_add_of_nonneg_left ha,fun m i => ?_⟩
  rw [← chart_norm hv _ _ hx m 0]
  exact (h m 0 i).trans (le_add_of_nonneg_right (Real.rpow_nonneg hf _))

end QS.FlatFixed
