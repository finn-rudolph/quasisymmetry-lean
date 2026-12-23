module

public import QS.Proofs.FlatFrontierActive
public import QS.Proofs.FlatFrontierShearJet
import QS.Lib.Vector3
public import QS.Statements.IsodynamicJoinShear
public import QS.Proofs.JointBoozerLocal
public import QS.Proofs.TranslationDefect
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-! Transport of the magnetic coefficient in marked angles. Keep the pitch vector unnormalized, so
`IsodynamicJoinShear` is exactly the required determinant. -/

@[expose] public section

namespace QS.FrontierJets

open Set Filter Topology JointBoozer FlatCollar Translation
open scoped ContDiff

noncomputable def A (d : FlatCollar) (r : ℝ) := rowC d.B d.s (d.X r) (0,1)
noncomputable def B (d : FlatCollar) (r : ℝ) := -rowC d.B d.s (d.X r) (1,0)

noncomputable def presProf (p : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (z : ℝ) := p (X z 0)
noncomputable def forcing (d : FlatCollar) (u : ℝ × ℝ) (r : ℝ) :=
  -(rowDet d.B d.s (d.X r) * (strengthSq d.B (d.X r u))⁻¹ *
    deriv (presProf d.p d.X) r)

def shears (d : FlatCollar) (r : ℝ) :=
  A d r * deriv (B d) r - B d r * deriv (A d) r ≠ 0

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem smooth_pressure : ContDiffOn ℝ ∞ (presProf d.p d.X) d.I := by
  intro z hz
  have hb := hv.frontier.band
  have hX := hv.frontier.translation.family
  exact ((hb.equilibrium.pressure_smooth.contDiffAt
    (hb.label.isOpen.mem_nhds (chart_mem (hX.chart z hz) 0).1)).comp z
      (contDiffAt_base hb.label.interval_open hX hz 0)).contDiffWithinAt

theorem gradient_pressure {x : E3} (hx : x ∈ d.V) :
    gradient d.p x = deriv (presProf d.p d.X) (d.s x) • gradient d.s x := by
  have hb := hv.frontier.band
  have hX := hv.frontier.translation.family
  have he : d.p =ᶠ[𝓝 x] fun y => presProf d.p d.X (d.s y) := by
    filter_upwards [hb.label.isOpen.mem_nhds hx] with y hy
    have hm := FlatFrontierComponents.mem_label hv hy
    exact hb.label.pressure (d.s y) hm y ⟨hy,rfl⟩ _ (chart_mem (hX.chart _ hm) 0)
  have hc : HasFDerivAt (fun y => presProf d.p d.X (d.s y))
      (deriv (presProf d.p d.X) (d.s x) • fderiv ℝ d.s x) x :=
    (((smooth_pressure hv).contDiffAt (hb.label.interval_open.mem_nhds
      (FlatFrontierComponents.mem_label hv hx))).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x
        ((hb.label.smooth.contDiffAt (hb.label.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, he.fderiv_eq, hc.fderiv, real_inner_smul_left,
    ← fderiv_eq_inner_gradient]
  rfl

theorem smooth_A : ContDiffOn ℝ ∞ (A d) d.I := fun _ hr =>
  (contDiffAt_rowC (frameHyp_of_band hv.frontier.band) hv.frontier.band.label.interval_open
    hv.frontier.translation.family hr _).contDiffWithinAt

theorem smooth_B : ContDiffOn ℝ ∞ (B d) d.I := fun _ hr =>
  (contDiffAt_rowC (frameHyp_of_band hv.frontier.band) hv.frontier.band.label.interval_open
    hv.frontier.translation.family hr _).neg.contDiffWithinAt

theorem shear_near (hJ2 : IsodynamicJoinShear)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    ∀ᶠ t in 𝓝 d.t₀, shears d t := by
  let c (t : ℝ) := rowC d.B d.s (d.X t) (1,0)
  have hc : c d.t₀ * deriv (A d) d.t₀ - A d d.t₀ * deriv c d.t₀ ≠ 0 :=
    hJ2 _ _ _ _ _ _ _ _ _ _ _ _ _ hv.frontier hv.below (hjet 2)
  have ho := hv.frontier.band.label.interval_open
  have ht := ho.mem_nhds hv.frontier.mem
  have h1 := (smooth_A hv).continuousOn.continuousAt ht
  have h2 := (smooth_B hv).continuousOn.continuousAt ht
  have h1' := ((smooth_A hv).deriv_of_isOpen ho (m := ∞) (by simp)).continuousOn.continuousAt ht
  have h2' := ((smooth_B hv).deriv_of_isOpen ho (m := ∞) (by simp)).continuousOn.continuousAt ht
  apply ((h1.mul h2').sub (h2.mul h1')).eventually_ne
  change A d d.t₀ * deriv (-c) d.t₀ - -c d.t₀ * deriv (A d) d.t₀ ≠ 0
  rw [deriv.neg]
  convert hc using 1
  ring

theorem smooth_forcing {t : ℝ} (ht : t ∈ d.I) (u : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (forcing d u) t := by
  have hL := hv.frontier.band
  have hF := frameHyp_of_band hL
  have ho := hL.label.interval_open
  have hX := hv.frontier.translation.family
  have hc := contDiffAt_rowC hF ho hX ht
  have hb := contDiffAt_rowB hF ho hX ht
  have hdet : ContDiffAt ℝ ∞ (fun r => rowDet d.B d.s (d.X r)) t :=
    ((hb _).mul (hc _)).sub ((hb _).mul (hc _))
  have hsq : ContDiffOn ℝ ∞ (strengthSq d.B) d.V :=
    (contDiff_norm_sq ℝ).comp_contDiffOn hL.equilibrium.field_smooth
  have hs : ContDiffAt ℝ ∞ (fun r => strengthSq d.B (d.X r u)) t :=
    (smooth_pull hv hsq ht u).comp (f := fun z => (z,u)) t
      (contDiffAt_id.prodMk contDiffAt_const)
  have hn : strengthSq d.B (d.X t u) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hL.equilibrium.nonzero _ (chart_mem (hX.chart t ht) u).1))
  have hp := ((smooth_pressure hv).deriv_of_isOpen ho (m := ∞)
    (by simp)).contDiffAt (ho.mem_nhds ht)
  exact ((hdet.mul (hs.inv hn)).mul hp).neg

theorem l_deriv {x : E3} (hx : x ∈ d.V) :
    fderiv ℝ d.l x (d.B x) = -d.sigmaA x * deriv (presProf d.p d.X) (d.s x) := by
  have hL := hv.frontier.band
  have hX := hv.frontier.translation
  obtain ⟨-,l,-,hl,hlb,-⟩ := TranslationDefect.proof _ _ _ _ _ hL _ _ _ _ _ hX
  have he : d.l =ᶠ[𝓝 x] l := by
    filter_upwards [hL.label.isOpen.mem_nhds hx] with y hy
    have h := hl y hy (gradient d.s y)
    rw [hv.form _ hy, real_inner_self_eq_norm_sq] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (hL.label.regular y hy))) h
  have h := hlb x hx
  rw [gradient_pressure hv hx, smul_smul] at h
  rw [he.fderiv_eq]
  exact smul_left_injective ℝ (hL.label.regular x hx) h

theorem angle_step {t : ℝ} (ht : t ∈ d.I) :
    (A d t, B d t) = rowDet d.B d.s (d.X t) • angleStep d.B d.s (d.X t) (1,0) := by
  have hn := rowDet_ne_zero (frameHyp_of_band hv.frontier.band)
    (hv.frontier.translation.family.chart t ht)
  simp only [A, B, angleStep, linAngles_apply, mul_one, mul_zero, add_zero,
    Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> field_simp

theorem l_transport {t : ℝ} (ht : t ∈ d.I) (u : ℝ × ℝ) :
    transport (A d) (B d) (d.l ∘ Function.uncurry d.X) (t,u) =
      forcing d u t * d.sigmaA (d.X t u) := by
  have hL := hv.frontier.band
  have hX := hv.frontier.translation.family.chart t ht
  have hx := chart_mem hX u
  change D (0,A d t,B d t) _ _ = _
  rw [D_pull hv hv.smooth_l ht, angle_step hv ht, map_smul, fderiv_angleStep
    (frameHyp_of_band hL) hX]
  simp only [frameField, one_smul, zero_smul, add_zero, map_smul, smul_eq_mul, l_deriv hv hx.1,
    hx.2, forcing, strengthSq]
  ring

end QS.FrontierJets
