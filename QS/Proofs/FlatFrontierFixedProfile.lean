module

public import QS.Proofs.FlatFrontierFixedWave
public import QS.Proofs.FlatFrontierDephase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize the fixed observation by μ⁴. The angular phase second derivative contributes one
lower power and disappears at either end. The leading coefficient c²τ² is exactly slopeG
there. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows
open scoped Matrix

noncomputable section

def tau (θ γ : Plane → ℝ) (p y : Plane) :=
  p.1 * dm θ y - p.2 * dm γ y

def profile (θ γ : Plane → ℝ) (z : Param) (y : Plane) : ℂ :=
  (tau θ γ z.2 y : ℂ)^2 - FrontierPair.u z * (tau (dm θ) (dm γ) z.2 y : ℂ)

def fixedRow (d : FlatCollar) (θ γ : Plane → ℝ) (z : Param) (y : Plane) : RowV :=
  let v := profile θ γ z y
  ![v * (normalC d y ^ 2 * v),0,v]

def weight (θ γ : Plane → ℝ) (p : Plane) (m : ℝ) : ℂ :=
  (tau θ γ p (0,m) : ℂ)^2

end

theorem tau_eq (d : FlatCollar) (θ γ : Plane → ℝ) (p y : Plane) :
    slopeT d θ γ p y = (d.scaleT y)⁻¹ * tau θ γ p y := by
  change p.1 * ((d.scaleT y)⁻¹ * dm θ y) - p.2 * ((d.scaleT y)⁻¹ * dm γ y) = _
  unfold tau
  ring

theorem fixedRow_end (d : FlatCollar) (θ γ : Plane → ℝ) {p : Plane} (he : p.2 = 0)
    (t : ℂ) (m : ℝ) :
    fixedRow d θ γ (t,p) (0,m) =
      ![weight θ γ p m * slopeG d θ γ p (0,m),0,weight θ γ p m] := by
  have h : normalC d (0,m) ^ 2 * (tau θ γ p (0,m) : ℂ)^2 = slopeG d θ γ p (0,m) := by
    simp only [normalC,Pi.mul_apply,Pi.inv_apply,value,FlatFixed.scale,slopeG,he,
      tau_eq d θ γ p]
    push_cast
    ring
  simp only [fixedRow,profile,FrontierPair.u,he,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero,
    h,weight]

theorem phaseA_eq (θ γ : Plane → ℝ) (n : ℤ) (r : ℝ) (y) :
    phaseA θ γ n r y = -(modeMu r n * (tau θ γ (direction r) y : ℂ)) := by
  have hn := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  simp only [phaseA,phase,factor,modeMu,tau,direction]
  push_cast
  field_simp

theorem phaseB_eq (θ γ : Plane → ℝ) {n : ℤ} (hn : n ≠ 0) (r : ℝ) (y) :
    phaseB θ γ n r y = modeMu r n ^ 2 * profile θ γ (param r n) y := by
  have hu := FrontierPair.u_param r hn
  have hm := mu_ne r hn
  rw [phaseB,Pi.add_apply,Pi.mul_apply,phaseA_eq,phaseA_eq,profile,hu]
  change _ = _ * ((tau θ γ (direction r) y : ℂ)^2 - (modeMu r n)⁻¹ *
    (tau (dm θ) (dm γ) (direction r) y : ℂ))
  field_simp
  ring

theorem fixedRow_dot (d : FlatCollar) (G : E3 → E3) (θ γ : Plane → ℝ) {n : ℤ} (hn : n ≠ 0)
    (r : ℝ) (y : Plane) (h : dm (dm (d.sigmaMode G n)) y =
      phaseB θ γ n r y * d.sigmaMode G n y) :
    (modeMu r n ^ 4 • fixedRow d θ γ (param r n) y) ⬝ᵥ d.obsV G r n y =
      (phaseB θ γ n r * constraint (normalC d) (d.sigmaMode G n)) y := by
  have hm := mu_ne r hn
  rw [smul_dotProduct]
  simp only [fixedRow,smul_eq_mul,obsV,dotProduct,Fin.sum_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,
    constraint,Pi.mul_apply,Pi.add_apply,h,phaseB_eq θ γ hn,zero_mul,zero_add,add_zero]
  field_simp
  ring

end QS.FlatFixed
