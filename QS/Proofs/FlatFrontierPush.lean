module

public import QS.Proofs.FlatFrontierSlopeProfile
public import QS.Proofs.FlatFrontierSmallField
public import QS.Proofs.FlatFrontierPhaseGeometry
import QS.Proofs.ZeroJoinMeridianEquiv
import QS.Proofs.PropagateFlow
import QS.Proofs.JointBoozerChange
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! Resolve the pushforward of the meridian and its reference field in marked
coordinates. The label is constant along each meridian by radial monotonicity. -/

public section

namespace QS.FrontierMarked

open Set Filter Topology JointBoozer FlatCollar Translation FlatFrontierComponents
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} {θ γ : ℝ × ℝ → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
include hv hG

theorem in_box {ψ} (hψ : ψ ∈ Icc 0 ε) : ψ ∈ Icc (-d.ε) d.ε :=
  ⟨(neg_nonpos.mpr hv.width.le).trans hψ.1,hψ.2.trans hG.le_width⟩

theorem push_R {x} (hx : x ∈ d.slab ε) :
    fderiv ℝ G x (d.frame.R x) = d.Z (G x) := by
  have he := (hG.smoothAt hx).differentiableAt (by simp)
  have he' : HasFDerivAt G (fderiv ℝ G x) (rotatePoint d.o d.e 0 x) := by
    rw [rotatePoint_zero]; exact he.hasFDerivAt
  have hl := hasDerivAt_rotatePoint (o := d.o) hv.frontier.unit x 0
  rw [rotatePoint_zero] at hl
  have ht := hv.frontier.translation.action
  have hr := ht.velocity _ (hG.maps _ hx) 0
  rw [ht.zero _ (hG.maps _ hx)] at hr
  exact (he'.comp_hasDerivAt _ hl).unique
    (hr.congr_of_eventuallyEq (Eventually.of_forall (hG.equivariant x hx)))

theorem inv_b {ψ} (hψ : ψ ∈ Icc 0 ε) (m φ : ℝ) :
    d.frame.b (d.χ (ψ,m,φ)) = d.bRef (ψ,m) := by
  rw [hv.rotation _ (in_box hv hG hψ)]
  exact hv.regular.inv_b (hv.regular_chart (y := (ψ,m,0)) ⟨in_box hv hG hψ,trivial⟩) φ

theorem inv_omega {ψ} (hψ : ψ ∈ Icc 0 ε) (m φ : ℝ) :
    d.frame.pitch (d.χ (ψ,m,φ)) = d.omega (ψ,m) := by
  rw [hv.rotation _ (in_box hv hG hψ)]
  exact hv.regular.inv_pitch (hv.regular_chart (y := (ψ,m,0)) ⟨in_box hv hG hψ,trivial⟩) φ

omit hG in
theorem slope_diff {x} (hx : x ∈ d.V) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V)
    {J : Set ℝ} {r : ℝ} (hi : d.SlopeInvariant J k r f) (hs : d.Ψ x ∈ J) :
    fderiv ℝ f x (axis d k x) = -r * fderiv ℝ f x (d.Z x) := by
  have h := slope_eq hv hf hi hx hs
  have he : d.Z x = axis d (z d) x := gen_eq hv.frontier.band hv.frontier.translation hx
  rw [he]
  exact h

include hθ

theorem marked_at {ψ} (hψ : ψ ∈ Icc 0 ε) (m₀ m φ : ℝ) :
    G (d.χ (ψ,m,φ)) = d.X (d.s (G (d.base (ψ,m₀))))
      (θ (ψ,m) • intVec k + γ (ψ,m) • d.zDir + φ • d.zDir) := by
  have h := hθ.lift (ψ,m) hψ
  change G (d.base (ψ,m)) = d.X (d.s (G (d.base (ψ,m)))) _ at h
  have ha := level_at hv hG hψ m
  have hb := level_at hv hG hψ m₀
  rw [label_eq hv ha.1 hb.1 (ha.2.1.trans hb.2.1.symm)] at h
  rw [ha.2.2,h,orbit hv (mem_label hv hb.1)]

theorem push_T {ψ} (hψ : ψ ∈ Icc 0 ε) (m φ : ℝ) :
    fderiv ℝ G (d.χ (ψ,m,φ)) (d.frame.T (d.χ (ψ,m,φ))) =
      d.chartT θ (ψ,m) • axis d k (G (d.χ (ψ,m,φ))) +
      d.chartT γ (ψ,m) • d.Z (G (d.χ (ψ,m,φ))) := by
  let t := d.s (G (d.base (ψ,m)))
  let u (b : ℝ) := θ (ψ,b) • intVec k + γ (ψ,b) • d.zDir + φ • d.zDir
  have ht : t ∈ d.I := mem_label hv (level_at hv hG hψ m).1
  have he : G ∘ (fun z => d.χ (ψ,z,φ)) = d.X t ∘ u := funext fun z =>
    marked_at hv hG hθ hψ m z φ
  have hx : d.χ (ψ,m,φ) ∈ d.slab ε := ⟨(ψ,m,φ),⟨hψ,trivial⟩,rfl⟩
  have hbox := in_box hv hG hψ
  have h1 := ((hG.smoothAt hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt m
    (hv.tangent (m := m) (φ := φ) hbox)
  have hh {f : ℝ × ℝ → ℝ} (hs : ContDiffAt ℝ ∞ f (ψ,m)) :
      HasDerivAt (fun z => f (ψ,z)) (deriv (fun z => f (ψ,z)) m) m :=
    ((hs.comp m (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  have hu : HasDerivAt u (deriv (fun z => θ (ψ,z)) m • intVec k +
      deriv (fun z => γ (ψ,z)) m • d.zDir) m :=
    (((hh (hθ.smooth_θ _ hψ)).smul_const _).add
      ((hh (hθ.smooth_γ _ hψ)).smul_const _)).add_const _
  have h2 := (chart_differentiable (hv.frontier.translation.family.chart t ht)
    (u m)).hasFDerivAt.comp_hasDerivAt m hu
  rw [he] at h1
  have h := h1.unique h2
  have hZ : fderiv ℝ (d.X t) (u m) d.zDir = d.Z (d.X t (u m)) :=
    (orbit_vec hv.frontier.translation ht _).1.symm
  have hU : d.X t (u m) = G (d.χ (ψ,m,φ)) := (congrFun he m).symm
  rw [map_smul,map_add,map_smul,map_smul,axis_eq hv ht,hZ,hU] at h
  have hα := hv.scaleT_ne (y := (ψ,m)) hbox
  have h' := congrArg (fun z => (d.scaleT (ψ,m))⁻¹ • z) h

  rw [inv_smul_smul₀ hα,smul_add,smul_smul,smul_smul] at h'
  exact h'

theorem push_star {ψ} (hψ : ψ ∈ Icc 0 ε) (m φ : ℝ) :
    fderiv ℝ G (d.χ (ψ,m,φ)) (d.frame.star (d.χ (ψ,m,φ))) =
      d.bRef (ψ,m) • (d.chartT θ (ψ,m) • axis d k (G (d.χ (ψ,m,φ))) +
      (d.chartT γ (ψ,m) + d.omega (ψ,m)) • d.Z (G (d.χ (ψ,m,φ)))) := by
  have hx : d.χ (ψ,m,φ) ∈ d.slab ε := ⟨(ψ,m,φ),⟨hψ,trivial⟩,rfl⟩
  rw [Meridian.star,Meridian.P,inv_b hv hG hψ,inv_omega hv hG hψ,
    map_smul,map_add,map_smul,push_T hv hG hθ hψ,push_R hv hG hx,add_smul,add_assoc]

end QS.FrontierMarked
