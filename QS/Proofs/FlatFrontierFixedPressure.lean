module

public import QS.Proofs.FlatFrontierFixedInactive
public import QS.Proofs.FlatFrontierSmallField
import QS.Proofs.FlatFrontierFixedWord
import QS.Proofs.FlatFrontierPhaseSource
import QS.Proofs.FlatFrontierModeLocal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The meridional equation for the pressure source. The exact phase relation gives
its forcing as a multiple of sigma plus a global quadratic Fourier error. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar FrontierMarked
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {δ : ℝ} {P : Budget} {n : ℤ}

noncomputable def ph (d : FlatCollar) (n : ℤ) := -(scale d * rot d n)

noncomputable def force (d : FlatCollar) (G : E3 → E3) : Field :=
  fun y => (d.pPrime G y / d.bRef y : ℝ)

theorem nonneg_of_est {f : Field} (hf : Est P f) :
    ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → 0 ≤ K := by
  obtain ⟨C,hC,h⟩ := hf
  exact h.mono fun _ hx _ hk =>
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hx _ hk 0)) hC

include hv

theorem reg_ph (hε : 0 < ε) (hle : ε ≤ d.ε) (n : ℤ) :
    SmoothPeriod ε d.L (ph d n) :=
  ((reg_scale hv hε hle).mul (reg_rot hv hle n)).neg

include hG

theorem reg_force : SmoothPeriod ε d.L (force d G) := by
  have hb := base_period hv hG.le_width
  have hp : SmoothPeriod ε d.L (fun y => d.p (G (d.base y))) := by
    refine ⟨fun y hy => ?_,fun y hy => by rw [hb.step y hy]⟩
    have hm : d.base y ∈ d.slab ε := ⟨(y.1,y.2,0),⟨hy,trivial⟩,rfl⟩
    have hh := hv.frontier.band
    exact (hh.equilibrium.pressure_smooth.contDiffAt
      (hh.label.isOpen.mem_nhds (hG.maps _ hm))).comp y
      ((hG.smoothAt hm).comp y (hb.smooth _ hy))
  have hg : SmoothPeriod ε d.L (d.pPrime G) := hp.lift.X hG.width
  have h : SmoothPeriod ε d.L d.bRef := over_base hv hG.le_width hv.regular.smooth_b
  have hn (y : Plane) (hy : y.1 ∈ Icc 0 ε) : d.bRef y ≠ 0 :=
    (hv.regular.b_pos (base_mem hv (box_of hv hG.le_width hy))).ne'
  apply SmoothPeriod.complex (a := fun y => d.pPrime G y / d.bRef y)
  exact ⟨fun y hy => (hg.smooth _ hy).div (h.smooth _ hy) (hn _ hy),
    fun y hy => by rw [hg.step y hy,h.step y hy]⟩

include hk hθ

theorem phase_dm {J : Set ℝ} {r ψ : ℝ} (hJ : d.IsSlopeComponent ε k J r)
    (hψ : ψ ∈ J) {g : Scalar} (hg : ContDiffOn ℝ ∞ g d.V) (hi : d.SlopeInvariant J k r g)
    (n : ℤ) (m : ℝ) :
    dm (d.fieldMode (g ∘ G) n) (ψ,m) = -(Complex.I * n * Complex.ofReal (dm (phase θ γ r) (ψ,m))) *
      d.fieldMode (g ∘ G) n (ψ,m) := by
  let S := phase θ γ r
  let f := d.fieldMode (g ∘ G) n
  have hs : HasDerivAt (fun z => S (ψ,z)) (dm S (ψ,m)) m :=
    (((hθ.phase_smooth r (y := (ψ,m)) (hJ.mem_strip hψ)).comp m
      (f := fun z => (ψ,z)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasDerivAt
  have hd := (((((hs.ofReal_comp.sub_const (S (ψ,m) : ℂ)).const_mul
    (Complex.I * n)).neg).cexp).mul_const (f (ψ,m)))
  have he (z) : f (ψ,z) = Complex.exp (-(Complex.I * n *
      ((S (ψ,z) : ℂ) - S (ψ,m)))) * f (ψ,m) :=
    FlatFrontierComponents.phase_mode hv hG hk hθ hg.continuousOn hi n
      ⟨hψ,hJ.mem_strip hψ⟩ z m
  have hd' : HasDerivAt (fun z => f (ψ,z)) _ m :=
    hd.congr_of_eventuallyEq (Eventually.of_forall he)
  simpa only [dm,f,S,Pi.neg_apply,sub_self,mul_zero,neg_zero,Complex.exp_zero,one_mul] using hd'.deriv

theorem pressure_resolved (hn : n ≠ 0) {J : Set ℝ} {r ψ : ℝ}
    (hJ : d.IsSlopeComponent ε k J r) (hm : ψ ∈ J) (m : ℝ) :
    (dm (d.sourceMode G n) - ph d n * d.sourceMode G n -
      scale d * force d G * d.sigmaMode G n) (ψ,m) =
    (-scale d * d.fieldMode (d.sourceError G) n) (ψ,m) := by
  have ha := phase_dm hv hG hk hθ hJ hm hv.source_smooth hJ.source n m
  change dm (d.sourceMode G n) (ψ,m) = _ * d.sourceMode G n (ψ,m) at ha
  have hb := error_mode hv hG hθ hJ hn hm m
  have ht : d.phaseCoeff θ γ r (ψ,m) =
      (d.scaleT (ψ,m))⁻¹ * dm (phase θ γ r) (ψ,m) - d.omega (ψ,m) := rfl
  have hn' := hv.scaleT_ne (y := (ψ,m)) (in_box hv hG (hJ.mem_strip hm))
  have hne := Complex.ofReal_ne_zero.mpr hn'
  simp only [Pi.sub_apply,Pi.mul_apply,ha,fieldMode,← hb,ht,ph,Pi.neg_apply,scale,rot,
    value,force,D,omega]
  push_cast
  field_simp
  ring

theorem pressure_error (hj : IsodynamicJoinShear)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    (hn : n ≠ 0) (hp : Pays d δ P) (hs : d.ScalarBound 1 d.source) :
    Error (cut P d.active) (dm (d.sourceMode G n) - ph d n * d.sourceMode G n -
      scale d * force d G * d.sigmaMode G n) := by
  have he := (hG.source_error hv hs).modes hv
  obtain ⟨η,hη,hr⟩ := he.1
  have er := period_of_mode hv hη.2 (d.sourceError G) n (hr _ rfl n hn)
  have hc := Error.scale hη.1 hv.length (reg_scale hv hη.1 hη.2).neg er (hp.error hn he rfl)
  have hc' : Error (cut P d.active) (-scale d * d.fieldMode (d.sourceError G) n) :=
    fun w => (hc w).cut d.active
  refine hc'.local_replace ?_
  filter_upwards [active_cover hv hj hjet hk hG.width] with ψ hψ
  intro K hK m
  obtain ⟨J,r,hJ,hm⟩ := hψ hK.2
  filter_upwards [(continuousAt_fst (p := (ψ,m))).preimage_mem_nhds (hJ.open'.mem_nhds hm)]
      with z hz
  exact pressure_resolved hv hG hk hθ hn hJ hz z.2

omit hθ in
theorem pressure_inactive (hj : IsodynamicJoinShear)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    (hσ : Est P (d.sigmaMode G n)) :
    Est (cut P d.activeᶜ) (dm (d.sourceMode G n) - ph d n * d.sourceMode G n) := by
  obtain ⟨a,ha,-,-,hz⟩ := FlatFrontierComponents.components hj d hv hjet k hk
  apply Est.vanish (nonneg_of_est hσ)
  filter_upwards [Ioc_mem_nhdsGT ha.1,Ioc_mem_nhdsGT hG.width] with ψ hψ hu
  intro hi m
  have he (t : ℝ) : d.sourceMode G n (ψ,t) = 0 :=
    flat_mode hv hG ⟨hu.1.le,hu.2⟩ (hz ψ hψ hi) n t
  simp [dm,he]

end QS.FlatFixed
