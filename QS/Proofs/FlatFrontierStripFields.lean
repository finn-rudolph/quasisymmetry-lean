module

public import QS.Proofs.FlatFrontierStripSpeed
public import QS.Proofs.FlatFrontierFixedStrength
import QS.Proofs.ZeroJoinMeridianComponents
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Evaluate the chart derivatives of reference functions in the strip algebra. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {g : Scalar}
    (hg : ContDiffOn ℝ ∞ g d.regularSet) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

noncomputable section

def atom := s.name (reg_value s.valid s.le hg)

def recip (hne : ∀ x ∈ d.regularSet, g x ≠ 0) :=
  s.name ((reg_value s.valid s.le hg).inv
    (fun _ hz => Complex.ofReal_ne_zero.mpr (hne _ (s.mem hz))))

theorem atom_read : s.ev y hy (s.atom hg) = g (d.base y) := rfl

theorem recip_read (hne : ∀ x ∈ d.regularSet, g x ≠ 0) :
    s.ev y hy (s.recip hg hne) = (g (d.base y) : ℂ)⁻¹ := rfl

theorem atom_unit (hne : ∀ x ∈ d.regularSet, g x ≠ 0) : s.atom hg * s.recip hg hne = 1 := by
  refine s.ext fun z hz => ?_
  rw [map_mul,s.atom_read,s.recip_read,map_one]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hne _ (s.mem hz)))

theorem atom_X : s.ev y hy (s.X (s.atom hg)) = Meridian.along d.frame.X g (d.base y) := by
  rw [atom,s.read_X]
  have h := (s.valid.regular.diff hg (s.mem hy)).hasFDerivAt.comp_hasDerivAt y.1
    (s.valid.radial_deriv (m := y.2) (φ := 0) (box_of s.valid s.le hy))
  exact h.ofReal_comp.deriv

theorem atom_T : s.ev y hy (s.T (s.atom hg)) = Meridian.along d.frame.T g (d.base y) := by
  rw [atom,s.read_T]
  have h := (s.valid.regular.diff hg (s.mem hy)).hasFDerivAt.comp_hasDerivAt y.2
    (s.valid.tangent (m := y.2) (φ := 0) (box_of s.valid s.le hy))
  have he : dm (value d g) y = FlatFixed.scale d y * Meridian.along d.frame.T g (d.base y) := by
    refine h.ofReal_comp.deriv.trans ?_
    rw [map_smul,smul_eq_mul,Complex.ofReal_mul]
    rfl
  rw [he,inv_mul_cancel_left₀ (scale_ne s.valid s.le hy)]

def ρ := s.atom s.valid.regular.smooth_rho
def b := s.atom s.valid.regular.smooth_b
def ρi := s.recip s.valid.regular.smooth_rho (fun _ hx => (s.valid.regular.rho_pos hx).ne')
def bi := s.recip s.valid.regular.smooth_b (fun _ hx => (s.valid.regular.b_pos hx).ne')
def k := s.atom s.valid.regular.smooth_k
def t := s.atom s.valid.regular.smooth_t
def q := s.atom s.valid.regular.smooth_q
def z := s.atom s.valid.regular.smooth_z
def A := s.atom s.valid.regular.smooth_A

theorem ell : s.ev y hy (s.bi * s.ρi) = d.frame.ℓ (d.base y) := by
  rw [map_mul,bi,ρi,s.recip_read,s.recip_read]
  have h := s.valid.regular.ell_mul_b_rho (s.mem hy)
  have he := (s.valid.regular.b_pos (s.mem hy)).ne'
  have hr := (s.valid.regular.rho_pos (s.mem hy)).ne'
  norm_cast
  field_simp
  linear_combination -h

theorem Xspeed : s.X s.speed = -(s.speed * (s.bi*s.ρi*s.k)) := by
  refine s.ext fun z hz => ?_
  rw [s.speed_read,map_neg,map_mul,map_mul,s.ell]
  rfl

theorem TA : s.T s.A = 0 := by
  refine s.ext fun z hz => ?_
  rw [A,s.atom_T,map_zero,s.valid.regular.TA (s.mem hz),Complex.ofReal_zero]

theorem Tρ : s.T s.ρ = s.t*s.ρ := by
  refine s.ext fun z hz => ?_
  rw [ρ,t,s.atom_T,map_mul,s.atom_read,s.atom_read,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (div_mul_cancel₀ _ (s.valid.regular.rho_pos (s.mem hz)).ne').symm

theorem Tb : s.T s.b = -(s.q+s.t)*s.b := by
  refine s.ext fun z hz => ?_
  rw [b,q,t,s.atom_T,map_mul,map_neg,map_add,s.atom_read,s.atom_read,s.atom_read]
  have he := s.valid.regular.g_eq (s.mem hz)
  rw [Meridian.g,div_eq_iff (s.valid.regular.b_pos (s.mem hz)).ne'] at he
  rw [Meridian.along,he]
  push_cast
  ring

end
end QS.FrontierRows.Strip
