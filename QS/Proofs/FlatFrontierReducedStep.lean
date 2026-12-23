module

public import QS.Proofs.FlatFrontierResidual
import Mathlib.Tactic.FinCases

/-! Propagate a reduced constraint. The large source coefficients
multiply no error, since the V transport is exact. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FlatFixed
open scoped ContDiff

def Input.Transports (I : Input) (d : FlatCollar) (ε : ℝ) (G : E3 → E3)
    (k : ℤ × ℤ) (θ γ : Plane → ℝ) : Prop :=
  ∀ J r, d.IsSlopeComponent ε k J r → ∀ n : ℤ, n ≠ 0 → ∀ y : Plane, y.1 ∈ J →
    let z := (param r n,y)
    let v := d.obsV G r n y
    actP d n (d.obsV G r n) y =
      (modeMu r n * pole d θ γ z) • v + (fun j => I.N z j ⬝ᵥ v)

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {I : Input} {R : Kernel} (h : Regular R d ε) (hi : Bounded I d ε)
    (hc : Cancellation R ε) (ht : I.Transports d ε G k θ γ)

include hv hG

theorem V_smooth (r : ℝ) (n : ℤ) {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    ContDiffAt ℝ ∞ (d.obsV G r n) y := by
  have hh : SmoothPeriod ε d.L (d.sigmaMode G n) := pulled_period hv hG hv.sigma_smooth _
  have hx := hh.lift.X hG.width
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hh.smooth _ hy
  · exact ((hx.smooth _ hy).div_const _)
  · exact (((hx.lift.X hG.width).smooth _ hy).div_const _)

include hk hθ h hi hc ht

theorem Input.E_step {J : Set ℝ} {r : ℝ} (hJ : d.IsSlopeComponent ε k J r)
    {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ J) (i : ℕ) :
    I.E R d G θ γ (i+1) r n y = adv d n (I.E R d G θ γ i r n) y -
      powU n i * (R.row d false i (freq n,y) ⬝ᵥ I.EU R d G r n y) := by
  have hy' := hJ.mem_strip hy
  have ha := (h.row hv false i).slice (freq_disk hn) hy'
  have hb : ContDiffAt ℝ ∞ (fun z => I.B R d θ γ i (param r n,z)) y :=
    (blend_symbol hv hG hk hθ (rem_symbol hv hG hk hθ h hi i) i).slice (param_mem r hn) hy'
  have hu := (U_period hv hG n).smooth _ hy'
  have hs := V_smooth hv hG r n hy'
  have h₁ := congrArg (fun a => a ⬝ᵥ d.obsU G n y) (Kernel.step d hc hn hy' false i)
  have h₂ := congrArg (fun a => a ⬝ᵥ d.obsV G r n y) (I.step R d θ γ r hn i y)
  simp only [↓reduceIte,Bool.false_eq_true,add_zero,add_dotProduct,smul_dotProduct,
    smul_eq_mul,composeRow_apply] at h₁ h₂
  have h₃ : powU n (i+1) = powU n i * factor n i := (deg_next i).symm
  have he (A : MatU) (v : Vec) : op A v = fun j => A j ⬝ᵥ v := rfl
  unfold E
  dsimp only [EU,Kernel.EU]
  rw [P_add d n (contDiffAt_const.mul (smooth_dot ha hu))
    (contDiffAt_const.mul (smooth_dot hb hs)),P_const,P_const,
    P_dot d n ha hu,P_dot d n hb hs,ht _ _ hJ _ hn _ hy,h₃,mul_assoc _ (factor n i),← h₁,h₂]
  simp only [he,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,meriv]
  ring

end QS.FrontierRows
