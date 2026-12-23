module

public import QS.Proofs.FlatFrontierInput
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Principal row and its smooth extension across vertical directions.
At the actual slope, the extension agrees on a neighbourhood, also at
the endpoints of the strip. -/

public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip
open scoped ContDiff

theorem Symbol.cplx {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ε L : ℝ} {K : Set P} {f : P × Plane → ℝ} (hf : Symbol ε L K f) :
    Symbol ε L K (fun z => (f z : ℂ)) := hf.apply Complex.ofRealCLM

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hG hk hθ

theorem slope_symbols :
    Symbol ε d.L square (fun z => (slopeC d θ γ z.1 z.2 : ℂ)) ∧
    Symbol ε d.L square (fun z => (slopeG d θ γ z.1 z.2 : ℂ)) ∧
    SmoothPeriod ε d.L (fun y => (slopeQ d y : ℂ)) := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have ha := ht.T hv hG.width hG.le_width
  have hb := hg.T hv hG.width hG.le_width
  have hw : SmoothPeriod ε d.L d.omega := over_base hv hG.le_width hv.regular.smooth_omega
  have he := over_base hv hG.le_width hv.regular.smooth_eta
  have hl := over_base hv hG.le_width hv.regular.smooth_ell
  have hr := over_base hv hG.le_width hv.regular.smooth_rho
  have hs : Symbol ε d.L square (fun z => slopeT d θ γ z.1 z.2) := by
    refine ⟨fun p _ y hy => ?_,fun p hp y hy => ?_⟩
    · exact (contDiffAt_fst.fst.mul ((ha.smooth _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd)).sub
        (contDiffAt_fst.snd.mul ((hb.smooth _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd))
    · simp only [slopeT,ha.step y hy,hb.step y hy]
  refine ⟨Symbol.cplx ⟨?_,?_⟩,Symbol.cplx ⟨?_,?_⟩,SmoothPeriod.complex ⟨?_,?_⟩⟩
  · intro p hp y hy
    exact (hs.smooth _ hp _ hy).sub
      (contDiffAt_fst.snd.mul ((hw.smooth _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd))
  · intro p hp y hy
    simp only [slopeC,hs.step p hp y hy,hw.step y hy]
  · intro p hp y hy
    have hn := hv.regular.rho_pos (FlatFixed.base_mem (y := y) hv
      (FlatFixed.box_of hv hG.le_width hy))
    exact (((hl.smooth _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd).pow 2).mul
      (((((hr.smooth _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd).pow 2).inv
        (pow_ne_zero _ hn.ne')).mul (contDiffAt_fst.snd.pow 2) |>.add ((hs.smooth _ hp _ hy).pow 2))
  · intro p hp y hy
    simp only [slopeG,hl.step y hy,hr.step y hy,hs.step p hp y hy]
  · intro y hy
    have hn := hv.regular.ell_pos (FlatFixed.base_mem (y := y) hv
      (FlatFixed.box_of hv hG.le_width hy))
    exact (contDiffAt_const.add (he.smooth _ hy)).div
      (contDiffAt_const.mul (hl.smooth _ hy)) (mul_ne_zero two_ne_zero hn.ne')
  · intro y hy
    simp only [slopeQ,he.step y hy,hl.step y hy]

theorem lead_symbol (i : ℕ) : Symbol ε d.L square (leadN d θ γ i) := by
  obtain ⟨hc,hg,hq⟩ := slope_symbols hv hG hk hθ
  have ha := (hc.neg.pow i).mul (Symbol.field hq)
  apply Symbol.pi
  intro j
  fin_cases j
  · simpa [leadN] using ha.mul hg
  · exact Symbol.const 0
  · simpa [leadN] using ha

omit hv hG hk in
theorem lead_eq (i : Fin 7) (r : ℝ) (y : Plane) (hy : y.1 ∈ Icc 0 ε) :
    (fun z => principal d θ γ i (direction r,z)) =ᶠ[𝓝 y] d.obsLeading θ γ i.val r := by
  filter_upwards [(contDiffAt_infty.mp (hθ.smooth_θ y hy) 1).eventually (by simp),
    (contDiffAt_infty.mp (hθ.smooth_γ y hy) 1).eventually (by simp)] with z hz hz'
  have ht := T_linear d r (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))
  have hc : -slopeC d θ γ (direction r) z = -d.phaseCoeff θ γ r z / slopeNorm r := by
    unfold phaseCoeff slopeC slopeT direction
    rw [ht]
    simp only [div_eq_mul_inv]
    ring
  have hg : slopeG d θ γ (direction r) z = d.phaseG θ γ r z / slopeNorm r ^ 2 := by
    unfold slopeG phaseG slopeT direction
    rw [ht]
    simp only [div_eq_mul_inv]
    ring
  simp only [principal,obsLeading,hc,hg,slopeQ]

end QS.FrontierRows
