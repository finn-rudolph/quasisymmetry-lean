module

public import QS.Proofs.FlatFrontierPush
public import QS.Proofs.FlatFrontierSlopeFamily
import QS.Proofs.FlatFrontierEstimatesChart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! On active levels use the exact derivative of strength along the marked
tangent, plus the derivative of the global first-order strength mismatch. -/

@[expose] public section

namespace QS.FrontierMarked

open Set Filter Topology Translation FlatCollar FrontierStrip
open scoped ContDiff

noncomputable section

def hScale (d : FlatCollar) (x : E3) := d.frame.ρ x / (2 * d.frame.b x ^ 2)
def hError (d : FlatCollar) (G : E3 → E3) (x : E3) :=
  - hScale d x * fderiv ℝ (d.deltaStrength G) x (d.frame.T x)

def hCoeff (d : FlatCollar) (G : E3 → E3) (θ γ : Plane → ℝ)
    (q : Plane × (ℝ × ℝ × ℝ)) : ℂ :=
  let x := d.χ q.2
  let y := (q.2.1,q.2.2.1)
  (↑(hScale d x * strengthSq d.B (G x) *
    (q.1.2 * d.chartT γ y - q.1.1 * d.chartT θ y)) : ℂ)

end

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem hScale_smooth {x} (hx : x ∈ d.regularSet) : ContDiffAt ℝ ∞ (hScale d) x := by
  have hn := hv.regular.isOpen.mem_nhds hx
  exact (hv.regular.smooth_rho.contDiffAt hn).div
    (contDiffAt_const.mul ((hv.regular.smooth_b.contDiffAt hn).pow 2))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hv.regular.b_pos hx).ne'))

theorem strength_Z {x} (hx : x ∈ d.V) :
    fderiv ℝ (strengthSq d.B) x (d.Z x) = strengthSq d.B x * d.sigmaA x := by
  have he := hv.frontier.band.equilibrium
  have hs : ContDiffOn ℝ ∞ (strengthSq d.B) d.V := he.field_smooth.norm_sq ℝ
  have hn : strengthSq d.B x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (he.nonzero x hx))
  have hd := (hs.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [sigmaA,translationSigma,fderiv.log hd hn,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hn]

variable {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
include hG

theorem hError_bound : d.ScalarBound 1 (hError d G) := by
  have ht (x) (hx : x ∈ d.slab ε) := hv.regular.smooth_T.contDiffAt
    (hv.regular.isOpen.mem_nhds (hv.regular_slab hG.le_width hx))
  have he := (hG.delta_bound hv).direction hv hG.width hG.le_width
    (fun x hx => hG.delta_smooth hv hx) (v := d.frame.T) (fun x hx => (ht x hx).continuousAt)
  refine physical_bound hv hG.width hG.le_width ?_ ?_
  · intro x hx
    exact (hScale_smooth hv (hv.regular_slab hG.le_width hx)).neg.mul
      (((hG.delta_smooth hv hx).fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply (ht x hx))
  · exact he.scale hv hG.width hG.le_width (c := hScale d)
      (fun x hx => (hScale_smooth hv (hv.regular_slab hG.le_width hx)).continuousAt)
      (fun x _ => by rw [hError,norm_mul,norm_neg])

theorem hCoeff_smooth (ht : SmoothPeriod ε d.L (d.chartT θ))
    (hg : SmoothPeriod ε d.L (d.chartT γ)) (p : Plane)
    (y : ℝ × ℝ × ℝ) (hy : y ∈ strip ε) :
    ContDiffAt ℝ ∞ (hCoeff d G θ γ) (p,y) := by
  have hx : d.χ y ∈ d.slab ε := ⟨y,hy,rfl⟩
  have hc := (hv.chart _ (d.mem_box_of_strip hv hG.le_width hy)).1.comp (p,y) contDiffAt_snd
  have ha := (hScale_smooth hv (hv.regular_slab hG.le_width hx)).comp (p,y) hc
  have hb := ((hG.B_smooth hv hx).norm_sq ℝ).comp (p,y) hc
  let a (q : Plane × (ℝ × ℝ × ℝ)) := (q.2.1,q.2.2.1)
  have hs : ContDiffAt ℝ ∞ a (p,y) := contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.fst
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp (p,y) ((ha.mul hb).mul
    ((contDiffAt_fst.snd.mul ((hg.smooth (a (p,y)) hy.1).comp (p,y) hs)).sub
      (contDiffAt_fst.fst.mul ((ht.smooth (a (p,y)) hy.1).comp (p,y) hs))))

theorem hCoeff_step (ht : SmoothPeriod ε d.L (d.chartT θ))
    (hg : SmoothPeriod ε d.L (d.chartT γ)) (p : Plane)
    (y : ℝ × ℝ × ℝ) (hy : y ∈ strip ε) :
    hCoeff d G θ γ (p,y+(0,d.L,0)) = hCoeff d G θ γ (p,y) := by
  have a : ((y+(0,d.L,0)).1,(y+(0,d.L,0)).2.1) = ((y.1,y.2.1) : Plane) + (0,d.L) := rfl
  dsimp only [hCoeff]
  rw [d.chart_add_L hv (d.mem_box_of_strip hv hG.le_width hy),a,
    ht.step _ hy.1,hg.step _ hy.1]

theorem hCoeff_period (p : Plane) (y : ℝ × ℝ × ℝ) (hy : y ∈ strip ε) :
    hCoeff d G θ γ (p,y+(0,0,2*Real.pi)) = hCoeff d G θ γ (p,y) := by
  dsimp only [hCoeff]
  rw [d.chart_add_two_pi hv (d.mem_box_of_strip hv hG.le_width hy)]
  simp

include hθ

theorem h_formula {r : ℝ} {J} (hJ : d.IsSlopeComponent ε k J r)
    (hi : d.SlopeInvariant J k r (strengthSq d.B)) {ψ} (hψ : ψ ∈ J) (m φ : ℝ) :
    (d.Hcoef (d.χ (ψ,m,φ)) : ℂ) = hCoeff d G θ γ (direction r,(ψ,m,φ)) *
      (((slopeNorm r ^ 1 : ℝ) : ℂ) * d.sigma G (ψ,m,φ)) + (hError d G (d.χ (ψ,m,φ)) : ℂ) := by
  let x := d.χ (ψ,m,φ)
  have hs := hJ.mem_strip hψ
  have hx : x ∈ d.slab ε := ⟨(ψ,m,φ),⟨hs,trivial⟩,rfl⟩
  have hz : d.Ψ (G x) ∈ J := by
    rw [hG.level _ hx]
    change d.mean (d.χ (ψ,m,φ)) ∈ J
    rw [(hv.chart (ψ,m,φ) ⟨in_box hv hG hs,trivial⟩).2.2.2.1]
    exact hψ
  have hF : ContDiffOn ℝ ∞ (strengthSq d.B) d.V := hv.frontier.band.equilibrium.field_smooth.norm_sq ℝ
  have hFd := (hF.contDiffAt
    (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hx))).differentiableAt (by simp)
  have hGd := (hG.smoothAt hx).differentiableAt (by simp)
  have hB := ((hG.star_smooth hv hx).norm_sq ℝ).differentiableAt (by simp)
  have he : fderiv ℝ (d.deltaStrength G) x (d.frame.T x) =
      (d.chartT γ (ψ,m) - r * d.chartT θ (ψ,m)) * (strengthSq d.B (G x) * d.sigmaA (G x)) -
      fderiv ℝ (fun z => ‖d.frame.star z‖ ^ 2) x (d.frame.T x) := by
    have hh : d.deltaStrength G = fun z =>
        (strengthSq d.B ∘ G) z - ‖d.frame.star z‖ ^ 2 := rfl
    have ht : fderiv ℝ G x (d.frame.T x) = _ := push_T hv hG hθ hs m φ
    rw [hh,fderiv_fun_sub (hFd.comp x hGd) hB,sub_apply,fderiv_comp _ hFd hGd,
      ContinuousLinearMap.comp_apply,ht,map_add,map_smul,map_smul]
    change d.chartT θ (ψ,m) * fderiv ℝ (strengthSq d.B) (G x) (axis d k (G x)) +
      d.chartT γ (ψ,m) * fderiv ℝ (strengthSq d.B) (G x) (d.Z (G x)) - _ = _
    rw [slope_diff hv (hG.maps _ hx) hF hi hz,strength_Z hv (hG.maps _ hx)]
    ring
  dsimp only [hCoeff,direction,sigma,hError]
  rw [pow_one,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  change d.Hcoef x = hScale d x * strengthSq d.B (G x) *
    (1/slopeNorm r * d.chartT γ (ψ,m) - r/slopeNorm r * d.chartT θ (ψ,m)) *
      (slopeNorm r * d.sigmaA (G x)) + -hScale d x * fderiv ℝ (d.deltaStrength G) x (d.frame.T x)
  rw [he,Hcoef,hScale]
  have hr := (slopeNorm_pos r).ne'
  have hb := (hv.regular.b_pos (hv.regular_slab hG.le_width hx)).ne'
  field_simp
  ring

end QS.FrontierMarked
