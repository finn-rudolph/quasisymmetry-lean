module

public import QS.Proofs.FlatFrontierFixedAxis
public import QS.Proofs.FlatFrontierPrincipal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! Recover the normalized slope and its first transverse jet at every direction by linear
combination of the finite slopes 0 and 1. No continuity argument at infinity is necessary. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierMarked
open scoped ContDiff

noncomputable section

def skew (d : FlatCollar) (k : ℤ × ℤ) (p : Plane) (t : ℝ) :=
  pitchA d t * (p.1 - p.2 * pitchQ d k t)

def ray (d : FlatCollar) (m : ℝ) (z : ℝ) := d.base (z,m)

def target (d : FlatCollar) (G : E3 → E3) (k : ℤ × ℤ) (p : Plane) (m z : ℝ) :=
  p.2 * d.omega (z,m) + ‖d.frame.star (ray d m z)‖ ^ 2 *
    skew d k p (d.s (G (ray d m z))) / d.bRef (z,m)

end

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv

theorem ray_smooth (m) : ContDiffAt ℝ ∞ (ray d m) 0 :=
  (hv.base_smooth (y := (0,m)) (center_box hv)).comp (f := fun z => (z,m)) 0
    (contDiffAt_id.prodMk contDiffAt_const)

theorem ray_diff (m) :
    HasDerivAt (ray d m) (d.frame.X (center d m)) 0 :=
  hv.radial_deriv (m := m) (φ := 0) (center_box hv)

theorem ray_deriv {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.regularSet) (m) :
    HasDerivAt (fun z => f (ray d m z)) (along d.frame.X f (center d m)) 0 :=
  (hv.regular.diff hf (center_reg hv m)).hasFDerivAt.comp_hasDerivAt 0 (ray_diff hv m)

include hG hk

omit hG in
theorem skew_smooth (p : Plane) {t} (ht : t ∈ d.I) :
    ContDiffAt ℝ ∞ (skew d k p) t :=
  (pitchA_smooth hv ht).mul (contDiffAt_const.sub (contDiffAt_const.mul
    ((pitchB_smooth hv k ht).div (pitchA_smooth hv ht) (pitchA_ne hv hk ht))))

include hθ

theorem slope_jet (m : ℝ) (p : Plane) :
    slopeT d θ γ p (0,m) = target d G k p m 0 ∧
    HasDerivAt (fun z => slopeT d θ γ p (z,m)) (deriv (target d G k p m) 0) 0 := by
  let T (z : ℝ) := slopeT d θ γ p (z,m)
  let W (z : ℝ) := d.omega (z,m)
  let f (r z : ℝ) := d.phaseCoeff θ γ r (z,m)
  let g (r z : ℝ) := ‖d.frame.star (ray d m z)‖ ^ 2 / d.bRef (z,m) *
      pitchA d (d.s (G (ray d m z))) * (r - pitchQ d k (d.s (G (ray d m z))))
  have j (r) : f r 0 = g r 0 ∧ deriv (f r) 0 = deriv (g r) 0 := by
    refine ⟨pitch_jet hv hG hk hθ r m 0,?_⟩
    simpa only [iteratedDeriv_one] using! pitch_jet hv hG hk hθ r m 1
  have he (z) (hz : z ∈ Icc 0 ε) : T z = p.2 * W z + p.1*f 1 z + (p.2-p.1)*f 0 z := by
    have H := T_linear d (y := (z,m)) (θ := θ) (γ := γ)
    have h (r) := H r ((hθ.smooth_θ _ hz).differentiableAt (by simp))
      ((hθ.smooth_γ _ hz).differentiableAt (by simp))
    dsimp only [T,W,f,phaseCoeff,slopeT]
    rw [h,h]
    ring
  have he' : target d G k p m = fun z => p.2 * W z + p.1*g 1 z + (p.2-p.1)*g 0 z := by
    funext z
    dsimp only [target,W,g,skew,div_eq_mul_inv]
    ring
  have h0 : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have hx : ray d m 0 ∈ d.slab ε := ⟨(0,m,0),⟨h0,trivial⟩,rfl⟩
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have dW : DifferentiableAt ℝ W 0 := (ray_deriv hv hv.regular.smooth_omega m).differentiableAt
  have dT : DifferentiableAt ℝ T 0 := by
    have h : ContDiffAt ℝ ∞ (slopeT d θ γ p) (0,m) :=
      (contDiffAt_const.mul ((ht.T hv hG.width hG.le_width).smooth (0,m) h0)).sub
        (contDiffAt_const.mul ((hg.T hv hG.width hG.le_width).smooth (0,m) h0))
    exact (h.comp 0 (f := fun z => (z,m)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have df (r) : DifferentiableAt ℝ (f r) 0 :=
    ((((ht.phase_lift hg r).T hv hG.width hG.le_width).smooth (0,m) h0).comp 0
      (f := fun z => (z,m)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by simp) |>.sub dW
  have dg (r) : DifferentiableAt ℝ (g r) 0 := by
    have hh := (label_jet hv hG m).2.differentiableAt
    have hm : d.s (G (ray d m 0)) ∈ d.I :=
      (label_jet hv hG m).1.symm ▸ hv.frontier.mem
    have hq : ContDiffAt ℝ ∞ (pitchQ d k) (d.s (G (ray d m 0))) :=
      (pitchB_smooth hv k hm).div (pitchA_smooth hv hm) (pitchA_ne hv hk hm)
    have h₀ := ray_deriv hv (hv.regular.smooth_star.norm_sq ℝ) m
    have hb := ray_deriv hv hv.regular.smooth_b m
    exact ((h₀.differentiableAt.div hb.differentiableAt
      (hv.regular.b_pos (center_reg hv m)).ne').mul
        (((pitchA_smooth hv hm).differentiableAt (by simp)).comp 0 hh)).mul
          (differentiableAt_const _ |>.sub ((hq.differentiableAt (by simp)).comp 0 hh))
  refine ⟨?_,dT.hasDerivAt.congr_deriv ?_⟩
  · rw [he']
    simpa only [(j 0).1,(j 1).1] using he 0 h0
  · have H := deriv_join hG.width dT.hasDerivAt
      (((dW.hasDerivAt.const_mul p.2).add ((df 1).hasDerivAt.const_mul p.1)).add
        ((df 0).hasDerivAt.const_mul (p.2-p.1))) he
    rw [he',H,(j 0).2,(j 1).2]
    exact (((dW.hasDerivAt.const_mul p.2).add ((dg 1).hasDerivAt.const_mul p.1)).add
        ((dg 0).hasDerivAt.const_mul (p.2-p.1))).deriv.symm

end QS.FlatFixed
