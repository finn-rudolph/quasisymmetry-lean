module

public import QS.Proofs.FlatFrontierRowModel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Smoothness of row symbols and norms of derivatives after scalar multiplication. -/

public section

namespace QS.FrontierRows

open FlatCollar FrontierStrip Set Filter Topology
open scoped ContDiff

variable {W : Model} {d : FlatCollar} {ε₀ ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ} (hw : Valid W d ε₀ ε G k θ γ)

theorem Symbol.slice {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} {K : Set P} {f : P × Plane → E}
    (h : Symbol ε L K f) {p : P} (hp : p ∈ K) {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    ContDiffAt ℝ ∞ (fun z => f (p,z)) y :=
  (h.smooth p hp y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem norm_const_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (c : ℂ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z => c • f z) x‖ =
      ‖c‖ * ‖iteratedFDeriv ℝ i f x‖ := by
  change ‖iteratedFDeriv ℝ i (c • f) x‖ = _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp : (i : ℕ∞ω) ≤ ∞)),norm_smul]

include hw

theorem Valid.b_smooth (i : Fin 7) {p : Param} (hp : p ∈ boxP) {y : Plane}
    (hy : y.1 ∈ Icc 0 ε) : ContDiffAt ℝ ∞ (W.b i) (p,y) := by
  have a : ContDiffAt ℝ ∞ (fun z : Param × Plane => W.lead i (z.1.2,z.2)) (p,y) :=
    ((hw.lead i).smooth _ hp.2 y hy).comp (p,y) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact a.add ((contDiffAt_fst.fst.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst.snd.snd)).smul
    ((hw.rem i).smooth _ hp y hy))

end QS.FrontierRows
