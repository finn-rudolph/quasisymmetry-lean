module

public import QS.Proofs.FlatFrontierMatrixSmooth
import QS.Proofs.ZeroJoinMeridianComponents
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! Both fast coefficients are real. At the join, Ld is exactly the multiple of the radial
derivative used in the high-mode argument. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

noncomputable section

def slope (d : FlatCollar) (x : E3) : ℝ :=
  -4 * (d.frame.b x)⁻¹ * (d.frame.ρ x)⁻¹ ^ 3 *
    ((1+d.frame.η x)*(d.frame.q x-d.frame.t x)+d.frame.η x*d.frame.q x)

def drift (d : FlatCollar) (x : E3) : ℝ :=
  Meridian.along d.frame.X d.frame.pitch x - d.frame.ℓ x * d.frame.k x * d.frame.pitch x

def couple (d : FlatCollar) (x : E3) : ℝ := d.frame.A x * d.Hcoef x * (-d.frame.ℓ x)

def firstD (y : Plane) := (s.rep s.p.Ld y).re
def firstU (y : Plane) := (s.rep s.p.Lu y).re

theorem read_S1 : s.ev y hy s.p.S1 = slope d (d.base y) := by
  rw [p,(s.geo 0).K8]
  change s.ev y hy (-4*s.bi*s.ρi^3*((1+(s.geo 0).η)*(s.q-s.t)+(s.geo 0).η*s.q)) = _
  simp only [map_mul,map_add,map_neg,map_pow,map_one,map_ofNat,map_sub,
    s.read_bi,s.read_ρi,s.read_eta,s.read_q,s.read_t,slope]
  push_cast
  rfl

theorem read_m : s.ev y hy s.g.m = drift d (d.base y) := by
  change s.ev y hy (s.X s.omega - s.bi*s.ρi*s.k*s.omega) = _
  rw [map_sub,map_mul,map_mul,s.ell,s.read_k,s.ω_eq,s.atom_X,s.atom_read]
  simp [drift]

theorem read_ga : s.ev y hy s.g.ga = couple d (d.base y) := by
  change s.ev y hy (s.A*s.g.H*s.g.c) = _
  rw [map_mul,map_mul,s.read_A,s.read_H,s.read_c]
  simp [couple]

theorem read_Ld : s.ev y hy s.p.Ld =
    ((slope d (d.base y)*beta d (d.base y) -
      4*drift d (d.base y)*couple d (d.base y)*FrontierOrbit.B d (d.base y) : ℝ) : ℂ) := by
  rw [s.p.L_d]
  change s.ev y hy (s.p.S1*s.g.β-4*s.g.m*s.g.ga*s.g.B) = _
  simp only [map_sub,map_mul,map_ofNat,s.read_S1,s.read_β,s.read_m,s.read_ga,s.read_B]
  push_cast
  rfl

theorem read_Lu : s.ev y hy s.p.Lu =
    ((slope d (d.base y)*couple d (d.base y) -
      4*drift d (d.base y)*J d (d.base y) : ℝ) : ℂ) := by
  rw [s.p.L_u]
  change s.ev y hy (s.p.S1*s.g.ga-4*s.g.m*s.g.J) = _
  simp only [map_sub,map_mul,map_ofNat,s.read_S1,s.read_J,s.read_m,s.read_ga]
  push_cast
  rfl

theorem firstD_read : s.ev y hy s.p.Ld = s.firstD y := by
  rw [firstD,s.read _ hy,s.read_Ld,Complex.ofReal_re]

theorem firstU_read : s.ev y hy s.p.Lu = s.firstU y := by
  rw [firstU,s.read _ hy,s.read_Lu,Complex.ofReal_re]

theorem firstD_period : SmoothPeriod ε d.L s.firstD :=
  ⟨fun _ h => Complex.reCLM.contDiff.contDiffAt.comp _ ((s.reg _).smooth _ h),
    fun _ h => congrArg Complex.re ((s.reg _).step _ h)⟩

theorem axis (c : ∀ m, d.Hcoef (center d m) = 0) (m : ℝ) :
    s.firstD (0,m) = onAxis d m * radialT d m := by
  have hh := c m
  have hq : d.frame.q (center d m) = -(1+d.frame.η (center d m))*d.frame.t (center d m) := by
    have h := c m
    rw [H_formula s.valid (center_reg s.valid m)] at h
    have hg := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (radius_pos s.valid m).ne')
    rw [s.valid.regular.g_eq (center_reg s.valid m)] at hg
    linarith
  have he : d.frame.ℓ (center d m) = (d.frame.b (center d m))⁻¹ * (d.frame.ρ (center d m))⁻¹ := by
    have ha := s.ell (y := (0,m)) ⟨le_rfl,s.width.le⟩
    rw [map_mul,s.read_bi,s.read_ρi] at ha
    exact_mod_cast ha.symm
  rw [firstD,s.read _ (show (0:ℝ) ∈ Icc 0 ε from ⟨le_rfl,s.width.le⟩),s.read_Ld,Complex.ofReal_re]
  change slope d (center d m)*beta d (center d m) -
    4*drift d (center d m)*couple d (center d m)*_ = _
  rw [couple,hh,mul_zero,zero_mul,mul_zero,zero_mul,sub_zero,slope,hq]
  simp only [onAxis,he,Meridian.t,radialT,Meridian.along,div_eq_mul_inv,inv_pow]
  ring

end
end QS.FrontierRows.Strip
