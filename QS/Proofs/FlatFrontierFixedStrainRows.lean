module

public import QS.Proofs.FlatFrontierFixedStrain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Strain rows with the actual divergence and sigma terms. Write the remainders as explicit
contractions of the quadratic covector. -/

@[expose] public section

namespace QS.FlatFixed

open Set FlatCollar Meridian
open scoped ContDiff

structure Quad (d : FlatCollar) (g : E3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g d.regularSet
  small : d.Small 2 g

variable {d : FlatCollar} (hv : d.Valid) {f g : E3 → ℝ}

theorem Quad.add (hf : Quad d f) (hg : Quad d g) : Quad d (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth,hf.small.add hg.small⟩

theorem Quad.sub (hf : Quad d f) (hg : Quad d g) : Quad d (fun x => f x - g x) :=
  ⟨hf.smooth.sub hg.smooth,hf.small.sub hg.small⟩

include hv

theorem Quad.mul (hf : Quad d f) (hg : ContDiffOn ℝ ∞ g d.regularSet) :
    Quad d (fun x => g x * f x) :=
  ⟨hg.mul hf.smooth, hf.small.scale hv hv.width le_rfl
    (fun x hx => (at_slab hv hg x hx).continuousAt) (fun _ _ => (norm_mul _ _).le)⟩

theorem Quad.bound (hf : Quad d f) : d.ScalarBound 2 f :=
  physical_bound hv hv.width le_rfl (at_slab hv hf.smooth) hf.small

theorem quad (hC : FlatFrontierEstimates)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W d.regularSet) : Quad d (defect d W) :=
  ⟨smooth_defect hv hW,defect_small hv hC hjet hW⟩

noncomputable section

def remT (d : FlatCollar) (x : E3) : ℝ :=
  (2 * d.frame.b x)⁻¹ * (defect d d.frame.T x - d.frame.pitch x * defect d d.frame.R x)
def remU (d : FlatCollar) (x : E3) : ℝ :=
  (d.frame.b x * d.frame.ρ x ^ 2)⁻¹ * defect d d.frame.R x
def remY (d : FlatCollar) (x : E3) : ℝ := remT d x + d.frame.L x * remU d x
def remX (d : FlatCollar) (x : E3) : ℝ := (d.frame.ℓ x / d.frame.b x) * defect d d.frame.N x

def qT (d : FlatCollar) (x : E3) : ℝ := (d.frame.η x - 1) / 2
def qY (d : FlatCollar) (x : E3) : ℝ := -(1 + d.frame.η x) / 2

end

theorem quad_rows (hC : FlatFrontierEstimates)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i) :
    Quad d (remT d) ∧ Quad d (remU d) ∧ Quad d (remY d) ∧ Quad d (remX d) := by
  have hr := hv.regular
  have h₀ := quad hv hC hjet d.frame.smooth_R.contDiffOn
  have hb (x) (hx : x ∈ d.regularSet) := (hr.b_pos hx).ne'
  have ht : Quad d (remT d) :=
    ((quad hv hC hjet hr.smooth_T).sub (h₀.mul hv hr.smooth_omega)).mul hv
      ((contDiffOn_const.mul hr.smooth_b).inv (fun x hx => mul_ne_zero two_ne_zero (hb x hx)))
  have hu : Quad d (remU d) := h₀.mul hv
    ((hr.smooth_b.mul (hr.smooth_rho.pow 2)).inv
      (fun x hx => mul_ne_zero (hb x hx) (pow_ne_zero _ (hr.rho_pos hx).ne')))
  exact ⟨ht,hu,ht.add (hu.mul hv hr.smooth_L),
    (quad hv hC hjet hr.smooth_N).mul hv (hr.smooth_ell.div hr.smooth_b hb)⟩

variable {x : E3}

theorem projections_star (hx : x ∈ d.regularSet) :
    inner ℝ (d.frame.star x) (d.frame.T x) = d.frame.b x ∧
    inner ℝ (d.frame.star x) (d.frame.R x) = d.frame.b x * d.frame.L x ∧
    inner ℝ (d.frame.star x) (d.frame.N x) = 0 := by
  have hr := hv.regular
  have he : d.frame.P x = (1:ℝ) • d.frame.T x + (0:ℝ) • d.frame.N x +
      d.frame.pitch x • d.frame.R x := by simp [Meridian.P]
  simp only [Meridian.star,he,real_inner_smul_left,hr.proj_T hx,hr.proj_R hx,hr.proj_N hx,
    mul_one,mul_zero,hr.pitch_rho hx,and_self]

theorem split_T (hx : x ∈ d.regularSet) :
    d.frame.errT d.departure d.source x = qT d x * d.sigmaA x + remT d x := by
  obtain ⟨ht,hr,-⟩ := projections_star hv hx
  rw [errT,remT,defect,defect,ht,hr,qT,η]
  have hb := (hv.regular.b_pos hx).ne'
  field_simp
  ring

theorem split_U (hx : x ∈ d.regularSet) :
    d.frame.errU d.departure d.source x =
      remU d x - d.frame.pitch x * d.sigmaA x := by
  obtain ⟨-,hr,-⟩ := projections_star hv hx
  rw [errU,remU,defect,hr,pitch]
  have hb := (hv.regular.b_pos hx).ne'
  have hρ := (hv.regular.rho_pos hx).ne'
  field_simp
  ring

theorem split_Y (hx : x ∈ d.regularSet) :
    d.frame.errY d.departure d.source x = qY d x * d.sigmaA x + remY d x := by
  rw [errY,split_T hv hx,split_U hv hx,qT,qY,η,remY]
  ring

theorem split_X (hx : x ∈ d.regularSet) :
    d.frame.errX d.departure d.source x = remX d x := by
  rw [errX,remX,defect,(projections_star hv hx).2.2,mul_zero,add_zero]
  ring

theorem normal_D (hx : x ∈ d.regularSet) :
    let f := d.frame
    let v := d.departure
    along f.X (f.d v) x = -f.ℓ x * (f.q x * f.a v x + (1 + f.η x) * f.Q v x +
      (1 + qT d x) * d.sigmaA x + remT d x) := by
  have he := (defect_true hv (reg_sub hv hx)).1
  rw [hv.regular.divergence_components (smooth_v hv) hx,
    hv.regular.Ta d.source (smooth_v hv) hx, split_T hv hx] at he
  dsimp only
  rw [along_X]
  linear_combination d.frame.ℓ x * he

end QS.FlatFixed
