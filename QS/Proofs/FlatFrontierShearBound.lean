module

public import QS.Proofs.FlatFrontierMixed
public import QS.Proofs.FlatFrontierPeriodicBounds
public import QS.Proofs.FlatFrontierSlopeValue
import QS.Proofs.FlatFrontierPush
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform shear from the aligned lift. The correction to the angular
advance has a periodic transverse derivative even when the lift has monodromy. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierShell FrontierMarked
open scoped ContDiff

noncomputable section

def twist (d : FlatCollar) (y : Plane) := d.scaleT y * d.omega y

def alignment (d : FlatCollar) (k : ℤ × ℤ) (θ γ : Plane → ℝ) :=
  FlatCollar.phase θ γ (pitchQ d k d.t₀)

def shear (d : FlatCollar) (S : Plane → ℝ) (y : Plane) :=
  dm (chartX S) y - chartX (twist d) y

end

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv

theorem twist_period (hε : 0 < ε) (hle : ε ≤ d.ε) :
    SmoothPeriod ε d.L (twist d) := by
  have ha := scale_period hv hε hle
  have hb : SmoothPeriod ε d.L d.omega := over_base hv hle hv.regular.smooth_omega
  exact ⟨fun y hy => (ha.smooth y hy).mul (hb.smooth y hy), fun y hy => by
    rw [twist,ha.step _ hy,hb.step _ hy,twist]⟩

include hG hk hθ

theorem aligned : Lift ε d.L (alignment d k θ γ) := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  exact ht.phase_lift hg _

theorem phase_vanishes (m : ℝ) : d.phaseCoeff θ γ (pitchQ d k d.t₀) (0,m) = 0 := by
  have he := slopeC_value hv hG hk hθ (pitchQ d k d.t₀,1) m
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  rw [phaseCoeff,T_linear d _ ((hθ.smooth_θ _ h0).differentiableAt (by simp))
    ((hθ.smooth_γ _ h0).differentiableAt (by simp))]
  simpa [slopeC,slopeT] using he

theorem shear_ne (hJ2 : IsodynamicJoinShear)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (m : ℝ) :
    shear d (alignment d k θ γ) (0,m) ≠ 0 := by
  let S := alignment d k θ γ
  let c (z : ℝ) := d.phaseCoeff θ γ (pitchQ d k d.t₀) (z,m)
  let a (z : ℝ) := d.scaleT (z,m)
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have hS : Lift ε d.L S := aligned hv hG hk hθ
  have ha : DifferentiableAt ℝ a 0 :=
    (smooth_level ((scale_period hv hG.width hG.le_width).smooth (0,m) h0)).differentiableAt
      (by simp)
  have hn : a 0 ≠ 0 := hv.scaleT_ne (in_box hv hG h0)
  have hc : deriv c 0 ≠ 0 := phase_simple hv hG hk hθ hJ2 hj m
  have he : a * c =ᶠ[𝓝 0] fun z => dm S (z,m) - twist d (z,m) := by
    filter_upwards [ha.continuousAt.eventually_ne hn] with z hz
    change a z * ((a z)⁻¹ * dm S (z,m) - d.omega (z,m)) =
      dm S (z,m) - a z * d.omega (z,m)
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  have h1 := (ha.hasDerivAt.mul (differentiableAt_of_deriv_ne_zero hc).hasDerivAt).deriv
  rw [he.deriv_eq,deriv_fun_sub
    ((smooth_level ((hS.partialM hG.width).smooth (0,m) h0)).differentiableAt (by simp))
    ((smooth_level ((twist_period hv hG.width hG.le_width).smooth (0,m) h0)).differentiableAt
      (by simp)),show c 0 = 0 from phase_vanishes hv hG hk hθ m,mul_zero,zero_add] at h1
  change dm (chartX S) (0,m) - chartX (twist d) (0,m) ≠ 0
  rw [← mixed (hS.smooth _ h0)]
  exact h1.symm ▸ mul_ne_zero hn hc

theorem shear_bound (hJ2 : IsodynamicJoinShear)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ η ∈ Ioc 0 ε, ∀ x ∈ Icc 0 η, ∀ m : ℝ,
      1 ≤ K * |shear d (alignment d k θ γ) (x,m)| := by
  have hh := ((aligned hv hG hk hθ).X hG.width).lift.partialM hG.width
  have ht := (twist_period hv hG.width hG.le_width).lift.X hG.width
  have h : SmoothPeriod ε d.L (shear d (alignment d k θ γ)) :=
    ⟨fun y hy => (hh.smooth _ hy).sub (ht.smooth _ hy), fun y hy => by
      rw [shear,hh.step _ hy,ht.step _ hy,shear]⟩
  exact h.lower hv.length hG.width (shear_ne hv hG hk hθ hJ2 hj)

end QS.FrontierOrbit
