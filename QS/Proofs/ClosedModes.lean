module

public import QS.Proofs.ClosedPeriods
public import QS.Lib.UnitFourier
import Mathlib.Analysis.Complex.RealDeriv

/-! # The Fourier coefficients of the strength (step C1.3)

With the period `T`, the waveform of `x` is `ϑ ↦ F(Φ_{ϑT(x)} x)`, of period
one, and `mode n x = c_n(x)` is its `n`-th Fourier coefficient. The `c_n`
are analytic on the solid, `c_{-n}` is the conjugate of `c_n`, and along a
line `c_n(Φ_τ x) = e^{2πinτ/T} c_n(x)`. So `Y(c_n) = (2πin/T) c_n`. If
`c_n = 0` on a closed line, `dc_n` vanishes at all of its points or at
none. If a vector is annihilated by all `dc_n` at `x`, it is annihilated
by `dF`: the differential of the waveform has the coefficients `dc_n`,
and its value at `ϑ = 0` is `dF`.
-/

@[expose] public section

namespace QS.Analytic

open Set Filter Topology SmoothFlow OpenLine UnitFourier Complex
open scoped ComplexConjugate

/-- The waveform `(ϑ, x) ↦ F(Φ_{ϑT(x)} x)`: the squared strength along the line, in units of the period. -/
noncomputable def waveform (B : E3 → E3) (φ : ℝ × E3 → E3) (T : E3 → ℝ)
    (z : ℝ × E3) : ℂ := F B (φ (z.1 * T z.2,z.2))

/-- The Fourier coefficient `c_n(x)` of the waveform of `x`. -/
noncomputable def mode (B : E3 → E3) (φ : ℝ × E3 → E3) (T : E3 → ℝ)
    (n : ℤ) (x : E3) : ℂ := coeff (fun t => waveform B φ T (t,x)) n

variable {U Γ L : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {T : E3 → ℝ}

/-- `c_{-n}` is the complex conjugate of `c_n`. -/
theorem mode_neg (n : ℤ) (x : E3) : mode B φ T (-n) x = conj (mode B φ T n x) :=
  UnitFourier.neg (f := fun t => waveform B φ T (t,x)) (fun _ => conj_ofReal _) n

namespace Period

variable (hT : Period B U φ T) (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)

include hT

/-- The waveform has period one. -/
theorem wave_periodic (hx : x ∈ U) : Function.Periodic (fun t => waveform B φ T (t,x)) 1 := by
  intro t
  simp only [waveform, add_mul, one_mul, hT.flow.add hx, hT.returns x hx]

include ha

/-- The waveform is jointly analytic. -/
theorem wave_analytic : AnalyticOnNhd ℝ (waveform B φ T) (univ ×ˢ U) := by
  intro z hz
  have he : AnalyticAt ℝ (fun w : ℝ × E3 => (w.1 * T w.2, w.2)) z :=
    (analyticAt_fst.mul ((hT.analytic _ hz.2).comp analyticAt_snd)).prod analyticAt_snd
  have hs : AnalyticAt ℝ (fun w : ℝ × E3 => φ (w.1 * T w.2,w.2)) z :=
    (hT.flow.analytic hz.2 _).comp_of_eq he rfl
  exact (ofRealCLM.analyticAt _).comp ((F_analytic ha _ (hT.flow.mem hz.2 _)).comp_of_eq hs rfl)

/-- The coefficients `c_n` are analytic on the solid. -/
theorem mode_analytic (n : ℤ) : AnalyticOnNhd ℝ (mode B φ T n) U :=
  UnitFourier.analytic hT.flow.isOpen (hT.wave_analytic ha) n

/-- `dc_{-n}` is the conjugate of `dc_n`. -/
theorem mode_neg_deriv (n : ℤ) (hx : x ∈ U) (v : E3) :
    fderiv ℝ (mode B φ T (-n)) x v = conj (fderiv ℝ (mode B φ T n) x v) := by
  have he : mode B φ T (-n) = conjCLE ∘ mode B φ T n := funext (mode_neg n)
  rw [he, fderiv_comp _ conjCLE.differentiableAt (hT.mode_analytic ha n x hx).differentiableAt,
    conjCLE.fderiv]
  rfl

/-- A vector annihilated by `dc_n(x)` for all `n ≥ 0` is annihilated by
`dF(x)`. -/
theorem recover (hx : x ∈ U) (v : E3)
    (hz : ∀ n : ℤ, 0 ≤ n → fderiv ℝ (mode B φ T n) x v = 0) : fderiv ℝ (F B) x v = 0 := by
  let f (t : ℝ) := fderiv ℝ (fun y => waveform B φ T (t,y)) x v
  have hc : Continuous f := by
    have hc' : Continuous (fun t => fderiv ℝ (fun y => waveform B φ T (t,y)) x) :=
      continuousOn_univ.mp ((UnitFourier.space (hT.wave_analytic ha)).comp (f := fun t => (x,t))
        (by fun_prop) fun _ _ => ⟨hx,trivial⟩)
    exact hc'.clm_apply continuous_const
  have hp : Function.Periodic f 1 := by
    intro t
    have he : (fun y => waveform B φ T (t+1,y)) =ᶠ[𝓝 x] fun y => waveform B φ T (t,y) :=
      Filter.eventually_of_mem (hT.flow.isOpen.mem_nhds hx) fun y hy => hT.wave_periodic hy t
    exact DFunLike.congr_fun he.fderiv_eq v
  have hall (n : ℤ) : coeff f n = 0 := by
    unfold f
    rw [← UnitFourier.deriv hT.flow.isOpen (hT.wave_analytic ha) hx n v]
    change fderiv ℝ (mode B φ T n) x v = 0
    rcases le_total 0 n with hn|hn
    · exact hz n hn
    have he := hT.mode_neg_deriv ha (-n) hx v
    rwa [neg_neg, hz _ (neg_nonneg.mpr hn), map_zero] at he
  have he : (fun y => waveform B φ T (0,y)) =ᶠ[𝓝 x] ofRealCLM ∘ F B := by
    filter_upwards [hT.flow.isOpen.mem_nhds hx] with y hy
    simp [waveform, hT.flow.zero hy]
  have h0 := UnitFourier.zero hp hc hall 0
  unfold f at h0
  rw [he.fderiv_eq, fderiv_comp _ ofRealCLM.differentiableAt
    (F_analytic ha x hx).differentiableAt, ofRealCLM.fderiv] at h0
  exact ofReal_eq_zero.mp h0

include h

/-- Along a line the coefficient rotates: `c_n(Φ_a x) = e^{2πina/T(x)} c_n(x)`. -/
theorem shift (n : ℤ) (hx : x ∈ U) (a : ℝ) :
    mode B φ T n (φ (a,x)) = exp (freq n * (↑(a / T x) : ℂ)) * mode B φ T n x := by
  have he (t : ℝ) : waveform B φ T (t,φ (a,x)) = waveform B φ T (t + a / T x,x) := by
    simp only [waveform, hT.invariant h ha hx, add_mul, div_mul_cancel₀ _ (hT.pos x hx).ne',
      hT.flow.add hx]
  simp only [mode, he]
  exact UnitFourier.shift (hT.wave_periodic hx) n _

/-- `Y(c_n) = (2πin/T) c_n`. -/
theorem along_Y (n : ℤ) (hx : x ∈ U) :
    fderiv ℝ (mode B φ T n) x (Y B x) = freq n / T x * mode B φ T n x := by
  have hd := hT.flow.deriv hx 0
  rw [hT.flow.zero hx] at hd
  have hd' := ((hT.mode_analytic ha n _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (hT.flow.zero hx).symm)
  have hs := ((((hasDerivAt_id' (0 : ℝ)).div_const (T x)).ofReal_comp.const_mul
    (freq n)).cexp.mul_const (mode B φ T n x))
  have he := hd'.unique (hs.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (hT.shift h ha n hx)))
  simpa [div_eq_mul_inv] using he

/-- `B(c_n) = (2πn F/T) · i c_n`. -/
theorem along_B (n : ℤ) (hx : x ∈ U) :
    fderiv ℝ (mode B φ T n) x (B x) =
    (2 * Real.pi * (n : ℝ) / T x * F B x : ℝ) • (Complex.I * mode B φ T n x) := by
  rw [B_eq_smul_Y (h.nonzero x hx), map_smul, hT.along_Y h ha n hx, real_smul, real_smul, freq]
  push_cast
  ring

/-- On a closed line on which `c_n` vanishes at a point where `dc_n ≠ 0`,
`dc_n ≠ 0` at every point of the line. -/
theorem propagate (n : ℤ) (hL : IsMagneticAxis U L B) (hx : x ∈ L)
    (hz : mode B φ T n x = 0) (hd : fderiv ℝ (mode B φ T n) x ≠ 0) :
    ∀ y ∈ L, fderiv ℝ (mode B φ T n) y ≠ 0 := by
  intro y hy he
  obtain ⟨r,rfl⟩ := (axis_times h ha hT.flow hL hx).2 y hy
  let g (z : E3) := exp (freq n * (↑(r / T z) : ℂ))
  have hg : DifferentiableAt ℝ g x := by
    have hv : AnalyticAt ℝ (fun z => r / T z) x :=
      analyticAt_const.div (hT.analytic _ (hL.1 hx)) (hT.pos x (hL.1 hx)).ne'
    exact (differentiableAt_const (freq n) |>.mul
      (ofRealCLM.differentiableAt.comp x hv.differentiableAt)).cexp
  have hc := (hT.mode_analytic ha n x (hL.1 hx)).differentiableAt
  have hf : DifferentiableAt ℝ (fun z => φ (r,z)) x :=
    (hT.flow.analytic (hL.1 hx) r).differentiableAt.comp x
      ((differentiableAt_const r).prodMk differentiableAt_id)
  have heq : mode B φ T n ∘ (fun z => φ (r,z)) =ᶠ[𝓝 x] fun z => g z * mode B φ T n z :=
    Filter.eventually_of_mem (hT.flow.isOpen.mem_nhds (hL.1 hx)) fun z hzu => hT.shift h ha n hzu r
  have hh := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f := fun z => φ (r,z)) x (hT.mode_analytic ha n _ (hT.flow.mem (hL.1 hx) r)).differentiableAt hf,
    he, fderiv_fun_mul hg hc, hz] at hh
  apply hd
  ext v : 1
  have hv := DFunLike.congr_fun hh v
  simpa [g, exp_ne_zero] using hv.symm

end Period
end QS.Analytic
