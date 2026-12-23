module

public import QS.Proofs.FlatFrontierTrajectory
public import QS.Proofs.FlatFrontierFixedPulled
public import QS.Proofs.FlatFrontierFixedStrain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! Smooth periodicity of the actual scaled fields on the full strip. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FlatFixed
open scoped ContDiff

noncomputable section

def pairField (d : FlatCollar) : Field := fun y => d.A y.1
def coeffField (d : FlatCollar) := value d (fun x => d.frame.ℓ x / d.frame.ρ x^2)
def Sfield (d : FlatCollar) (n : ℤ) := chartX (d.fieldMode (d.frame.u d.departure) n) -
  coeffField d * D n * d.fieldMode (d.frame.d d.departure) n

end

theorem slow_eq {n : ℤ} (hn : n ≠ 0) (d : FlatCollar) (G : E3 → E3) :
    slow d G n = fun y => (chartX (d.sourceMode G n) y +
      pairField d y * chartX (Sfield d n) y) / modeRoot n ^ 5 := by
  have he : (fun z => modeRoot n ^ 3 * d.obsU G n z 4) = Sfield d n := by
    funext y
    exact mul_div_cancel₀ _ (pow_ne_zero 3 (root_ne hn))
  unfold slow
  simp only [he]
  rfl

theorem divide {ε L : ℝ} {f : Field} (h : SmoothPeriod ε L f) (z : ℂ) :
    SmoothPeriod ε L (fun y => f y / z) := by
  simp only [div_eq_mul_inv]
  exact h.mul (SmoothPeriod.const _)

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)

include hv

theorem pair_period (hle : ε ≤ d.ε) : SmoothPeriod ε d.L (pairField d) := by
  refine ⟨fun y hy => ?_,fun y _ => by simp [pairField]⟩
  have hm := (hv.chart (y.1,y.2,0) ⟨box_of hv hle hy,trivial⟩).2.2.2.1
  have ha : ContDiffAt ℝ ∞ d.A (d.mean (d.base y)) :=
    hv.regular.profile _ (base_mem hv (box_of hv hle hy))
  change d.mean (d.base y) = y.1 at hm
  rw [hm] at ha
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (ha.comp y contDiffAt_fst)

theorem coeff_period (hle : ε ≤ d.ε) : SmoothPeriod ε d.L (coeffField d) :=
  reg_value hv hle (hv.regular.smooth_ell.div (hv.regular.smooth_rho.pow 2)
    (fun _ hx => pow_ne_zero 2 (hv.regular.rho_pos hx).ne'))

theorem S_period (he : 0 < ε) (hle : ε ≤ d.ε) (n : ℤ) : SmoothPeriod ε d.L (Sfield d n) :=
  ((field_period hv hle (hv.regular.smooth_u (smooth_v hv)) n).lift.X he).sub
    (((coeff_period hv hle).mul (SmoothPeriod.const _)).mul
      (field_period hv hle (hv.regular.smooth_d (smooth_v hv)) n))

include hG

theorem U_period (n : ℤ) : SmoothPeriod ε d.L (d.obsU G n) := by
  have hd := field_period hv hG.le_width (hv.regular.smooth_d (smooth_v hv)) n
  have hu := field_period hv hG.le_width (hv.regular.smooth_u (smooth_v hv)) n
  have hy := field_period hv hG.le_width (hv.regular.smooth_y (smooth_v hv)) n
  have he := reg_adv hv hG.width hG.le_width n hd
  have hs := S_period hv hG.width hG.le_width n
  have hh : SmoothPeriod ε d.L (d.sourceMode G n) := pulled_period hv hG hv.source_smooth n
  have h (i : Fin 6) : SmoothPeriod ε d.L (fun y => d.obsU G n y i) := by
    fin_cases i
    · exact hy
    · exact divide hd _
    · exact divide hu _
    · convert divide he (modeRoot n ^ 2) using 1
      funext y
      simp [obsU,adv,FlatFixed.scale,rot,D,value,omega,scaleT,chartT,dm,Complex.real_smul]
    · exact divide hs _
    · exact divide hh _
  exact ⟨fun _ h₁ => contDiffAt_pi.mpr fun i => (h i).smooth _ h₁,
    fun _ h₁ => funext fun i => (h i).step _ h₁⟩

theorem W_period (n : ℤ) (hn : n ≠ 0) : SmoothPeriod ε d.L (slow d G n) := by
  have hh : SmoothPeriod ε d.L (d.sourceMode G n) := pulled_period hv hG hv.source_smooth n
  rw [slow_eq hn]
  exact divide ((hh.lift.X hG.width).add ((pair_period hv hG.le_width).mul
    ((S_period hv hG.width hG.le_width n).lift.X hG.width))) _

end QS.FrontierOrbit
