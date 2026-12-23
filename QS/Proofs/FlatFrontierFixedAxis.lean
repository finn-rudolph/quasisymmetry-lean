module

public import QS.Proofs.FlatFrontierFixedPitch
public import QS.Proofs.FlatFrontierFixedStrength
import QS.Proofs.FlatFrontierDisplace
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.ZeroJoinMeridianComponents
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The trace of the reference gradient equals the physical flux gradient. The two radial
derivatives of rho are respectively the vertical components of N and -T. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

noncomputable section

def center (d : FlatCollar) (m : ℝ) := d.base (0,m)
def radius (d : FlatCollar) (m : ℝ) := d.frame.ρ (center d m)
def squareR (d : FlatCollar) (m : ℝ) := radius d m ^ 2
def radialT (d : FlatCollar) (m : ℝ) := along d.frame.T d.frame.ρ (center d m)
def radialN (d : FlatCollar) (m : ℝ) := along d.frame.N d.frame.ρ (center d m)

end

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem center_box : (0:ℝ) ∈ Icc (-d.ε) d.ε :=
  ⟨neg_nonpos.mpr hv.width.le,hv.width.le⟩

theorem center_reg (m : ℝ) : center d m ∈ d.regularSet :=
  hv.regular_chart (y := (0,m,0)) ⟨center_box hv,trivial⟩

theorem center_diff (m : ℝ) :
    HasDerivAt (center d) (d.scaleT (0,m) • d.frame.T (center d m)) m :=
  hv.tangent (m := m) (φ := 0) (center_box hv)

theorem scale_abs (m : ℝ) : |d.scaleT (0,m)| = 1 := by
  obtain ⟨a,-,-,h⟩ := hv.meridian
  have he := (h m).1
  rw [hv.meridian_tangent (center_box hv),norm_smul,Real.norm_eq_abs,
    hv.regular.norm_T (x := d.base (0,m)) (center_reg hv m),mul_one] at he
  exact he

theorem radius_pos (m : ℝ) : 0 < radius d m :=
  hv.regular.rho_pos (center_reg hv m)

theorem center_grad (hC : FlatFrontierEstimates)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i) (m : ℝ) :
    gradient d.mean (center d m) = cross (d.B (center d m)) (d.Z (center d m)) := by
  obtain ⟨-,-,hb,-⟩ := hC d hv hjet
  let y := ((0:ℝ),m,(0:ℝ))
  have hs : y ∈ strip 0 := ⟨⟨le_rfl,le_rfl⟩,trivial⟩
  have hz := FlatFrontierLevel.bound_zero hv hb (mem_singleton _) hs 1
  rw [norm_iteratedFDeriv_one,norm_eq_zero] at hz
  have hc := hv.chart y ⟨center_box hv,trivial⟩
  have hx := center_reg hv m
  have hψ := (hv.primitive.smooth.contDiffAt
    (hv.frontier.band.label.isOpen.mem_nhds (hv.sub hx.1))).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ d.mean (center d m) := hv.regular.diff hv.regular.smooth hx
  have hd := Complex.ofRealCLM.hasFDerivAt.comp y
    ((hψ.sub hm).hasFDerivAt.comp y (hc.1.differentiableAt (by simp)).hasFDerivAt)
  have he := hd.fderiv.symm.trans hz
  rw [← hv.primitive.gradient_eq _ (hv.sub hx.1)]
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v,rfl⟩ := hc.2.1.2 w
  have hp := DFunLike.congr_fun he v
  change ((fderiv ℝ (d.Ψ - d.mean) (center d m) (fderiv ℝ d.χ y v) : ℝ) : ℂ) = 0 at hp
  rw [fderiv_sub hψ hm,sub_apply,Complex.ofReal_eq_zero,sub_eq_zero] at hp
  rw [← fderiv_eq_inner_gradient,← fderiv_eq_inner_gradient,hp]

theorem along_ρ_T {x : E3} (hx : x ∈ d.regularSet) :
    along d.frame.T d.frame.ρ x = inner ℝ d.frame.e (d.frame.N x) := by
  have hr := hv.regular
  have h := congrArg (fun v => inner ℝ v (d.frame.E x)) (hr.dR_T hx)
  rw [R_deriv,inner_cross_eq,hr.cross_TE hx,real_inner_smul_left,hr.R_eq hx,
    real_inner_smul_left,real_inner_self_eq_norm_sq,hr.norm_E hx,one_pow,mul_one,t,
    div_mul_cancel₀ _ (hr.rho_pos hx).ne'] at h
  exact h.symm

theorem along_ρ_N {x : E3} (hx : x ∈ d.regularSet) :
    along d.frame.N d.frame.ρ x = -inner ℝ d.frame.e (d.frame.T x) := by
  have hr := hv.regular
  have h := congrArg (fun v => inner ℝ v (d.frame.E x)) (hr.dR_N hx)
  rw [R_deriv,inner_cross_eq,cross_swap,inner_neg_right,real_inner_smul_left,hr.R_eq hx,
    real_inner_smul_left,real_inner_self_eq_norm_sq,hr.norm_E hx,one_pow,mul_one,z,
    div_mul_cancel₀ _ (hr.rho_pos hx).ne'] at h
  exact h.symm

theorem along0 {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.regularSet) (m : ℝ) :
    HasDerivAt (fun m => f (center d m))
      (d.scaleT (0,m) * along d.frame.T f (center d m)) m := by
  have hd := (hv.regular.diff hf (center_reg hv m)).hasFDerivAt.comp_hasDerivAt m
    (center_diff hv m)
  rwa [map_smul,smul_eq_mul] at hd

theorem radius_deriv (m : ℝ) :
    HasDerivAt (radius d) (d.scaleT (0,m) * radialT d m) m :=
  along0 hv hv.regular.smooth_rho m

theorem square_deriv (m : ℝ) :
    HasDerivAt (squareR d) (2 * radius d m * (d.scaleT (0,m) * radialT d m)) m := by
  have h := (radius_deriv hv m).pow 2
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at h
  exact h

end QS.FlatFixed
