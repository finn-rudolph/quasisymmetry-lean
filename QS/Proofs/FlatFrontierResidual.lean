module

public import QS.Proofs.FlatFrontierInputStep
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Scalar errors of the full and reduced normalized equations. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FlatFixed
open scoped ContDiff

noncomputable section

namespace Kernel
variable (R : Kernel) (d : FlatCollar) (G : E3 → E3)

def EU (n : ℤ) (y : Plane) :=
  actP d n (d.obsU G n) y - modeRoot n • op (R.A (freq n,y)) (d.obsU G n y)

def EW (n : ℤ) (y : Plane) :=
  adv d n (slow d G n) y -
    (R.b (freq n,y) ⬝ᵥ d.obsU G n y + R.p y * slow d G n y)

def E (i : ℕ) (n : ℤ) (y : Plane) :=
  R.row d true i (freq n,y) ⬝ᵥ d.obsU G n y + R.weight d i (freq n,y) * slow d G n y

end Kernel

namespace Input

variable (I : Input) (R : Kernel) (d : FlatCollar) (G : E3 → E3) (θ γ : Plane → ℝ)

def EU (r : ℝ) (n : ℤ) (y : Plane) : RowU :=
  R.EU d G n y - (slopeNorm r : ℂ) •
    (fun j => I.L (param r n,y) j ⬝ᵥ d.obsV G r n y)

def E (i : ℕ) (r : ℝ) (n : ℤ) (y : Plane) :=
  powU n i * (R.row d false i (freq n,y) ⬝ᵥ d.obsU G n y) +
    powV r n i * (I.B R d θ γ i (param r n,y) ⬝ᵥ d.obsV G r n y)

theorem E_eq (i : Fin 7) (r : ℝ) :
    (I.model R d θ γ).res d G i r = I.E R d G θ γ i.val r := by
  funext n y
  rw [Model.res,Model.rows,smul_dotProduct,smul_dotProduct]
  rfl

end Input
end

section

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ Icc 0 ε) {R : Kernel}
    (h : Regular R d ε) (hc : Cancellation R ε)

include hv hG hn hy h hc

theorem Kernel.E_step (i : ℕ) :
    let a := R.row d true i (freq n,y)
    let w := R.weight d i (freq n,y)
    factor n i * R.E d G (i+1) n y = adv d n (R.E d G i n) y -
      a ⬝ᵥ R.EU d G n y - w * R.EW d G n y := by
  have ha := (h.row hv true i).slice (freq_disk hn) hy
  have hw := (h.weight hv i).slice (freq_disk hn) hy
  have hu := (U_period hv hG n).smooth _ hy
  have hs := (W_period hv hG n hn).smooth _ hy
  have h₁ := congrArg (fun a => a ⬝ᵥ d.obsU G n y) (Kernel.step d hc hn hy true i)
  have h₂ := R.weight_eq d hn i y
  simp only [↓reduceIte,add_dotProduct,smul_dotProduct,smul_eq_mul,composeRow_apply] at h₁
  unfold E
  dsimp only [EU,EW]
  rw [P_add d n (smooth_dot ha hu) (hw.mul hs),P_dot d n ha hu,P_times d n hw hs,
    mul_add (factor _ _),← h₁,← mul_assoc (factor _ _),← h₂]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,meriv]
  have he (A : MatU) (v : Vec) : op A v = fun j => A j ⬝ᵥ v := rfl
  rw [he]
  ring

end
end QS.FrontierRows
