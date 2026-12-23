module

public import QS.Proofs.FlatFrontierExactPhase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compact normalized symbol for the strictly lower triangular part of P on the source jet,
including vertical slopes. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FrontierOrbit FlatFixed
open scoped ContDiff

noncomputable section

def offset (d : FlatCollar) (θ γ : Plane → ℝ) (z : Y) : ℂ :=
  -(slopeT d θ γ z.1.2 z.2 : ℝ)

def shiftN (d : FlatCollar) (θ γ : Plane → ℝ) (z : Y) : Fin 3 → RowV :=
  let a := offset d (chartX θ) (chartX γ) z
  let b := offset d (chartX (chartX θ)) (chartX (chartX γ)) z
  ![![0,0,0], ![a,0,0], ![z.1.1^2 * z.1.2.2 * b,2*a,0]]

end

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

theorem offset_symbol (he : 0 < ε) (hle : ε ≤ d.ε) (hv : d.Valid) (ht : Lift ε d.L θ)
    (hg : Lift ε d.L γ) : Symbol ε d.L boxP (offset d θ γ) := by
  have ha := ht.T hv he hle
  have hb := hg.T hv he hle
  have hs : Symbol ε d.L square (fun z => slopeT d θ γ z.1 z.2) := by
    refine ⟨fun p _ y hy => ?_,fun p hp y hy => ?_⟩
    · exact (contDiffAt_fst.fst.mul ((ha.smooth _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd)).sub
        (contDiffAt_fst.snd.mul ((hb.smooth _ hy).comp (f := Prod.snd) (p,y) contDiffAt_snd))
    · simp only [slopeT,ha.step y hy,hb.step y hy]
  exact hs.up.cplx.neg

include hv hG hk hθ in
theorem shiftN_symbol : Symbol ε d.L boxP (shiftN d θ γ) := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have ha := (ht.X hG.width).lift
  have hb := (hg.X hG.width).lift
  have hu := offset_symbol hG.width hG.le_width hv ha hb
  have hv' := offset_symbol hG.width hG.le_width hv (ha.X hG.width).lift (hb.X hG.width).lift
  apply Symbol.pi
  intro i
  apply Symbol.pi
  intro j
  fin_cases i <;> fin_cases j <;> first
    | exact Symbol.const 0
    | exact hu
    | exact (Symbol.const 2).mul hu
    | exact (((param_symbol.extend.pow 2).mul right_symbol).mul hv')

theorem rate_offset (d : FlatCollar) (θ γ : Plane → ℝ) (r : ℝ) (n : ℤ) (y : Plane) :
    (FlatFixed.scale d y)⁻¹ * phaseRate θ γ r n y =
      modeMu r n * offset d θ γ (param r n,y) := by
  have hb := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  simp only [FlatFixed.scale,phaseRate,offset,slopeT,param,direction,chartT,scaleT,dm,smul_eq_mul,modeMu]
  push_cast
  field_simp

theorem rate_pole (d : FlatCollar) (θ γ : Plane → ℝ) (r : ℝ) (n : ℤ) (y : Plane) :
    (FlatFixed.scale d y)⁻¹ * phaseRate θ γ r n y + rot d n y =
      modeMu r n * pole d θ γ (param r n,y) := by
  rw [rate_offset]
  have hb := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  simp only [offset,pole,slopeC,modeMu,rot,D,Pi.mul_apply,value,omega,param,direction]
  push_cast
  field_simp
  ring

theorem P_div (d : FlatCollar) (n : ℤ) (f : Field) (y : Plane) (c : ℂ) :
    adv d n (fun z => f z / c) y = adv d n f y / c := by
  simp only [div_eq_inv_mul,P_const]

end QS.FrontierRows
