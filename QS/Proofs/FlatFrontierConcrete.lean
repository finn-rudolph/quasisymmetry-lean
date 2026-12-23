module

public import QS.Proofs.FlatFrontierStripFields
import QS.Proofs.ZeroJoinMeridianComponents
public import QS.Proofs.FlatFrontierFixedTerms
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! The concrete coefficients on the actual strip. The only datum depending on the
frequency is D. Use the zero-frequency copy for coefficients. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

noncomputable section

def iz (n : ℤ) := s.const (Complex.I*n)

def geo (n : ℤ) : Concrete s.C where
  T := s.T
  X := s.X
  Tmul := s.Tmul
  Xmul := s.Xmul
  D := s.iz n
  TD := s.Tconst _
  XD := s.Xconst _
  ρ := s.ρ
  b := s.b
  ρi := s.ρi
  bi := s.bi
  A := s.A
  t := s.t
  z := s.z
  k := s.k
  q := s.q
  ρinv := s.atom_unit _ (fun _ hx => (s.valid.regular.rho_pos hx).ne')
  binv := s.atom_unit _ (fun _ hx => (s.valid.regular.b_pos hx).ne')
  Tρ := s.Tρ
  Tb := s.Tb
  TA := s.TA
  XT := s.comm s.Xspeed

def g := (s.geo 0).data
def p := (s.geo 0).frame
def P (n : ℤ) := (s.geo n).frame.P

def omega := (s.geo 0).ω
def Q := s.atom (inv_qY s.valid).smooth
def halfF := s.const (2:ℂ)⁻¹ * s.g.f

theorem read_iz (n : ℤ) : s.ev y hy (s.iz n) = Complex.I * n := rfl
theorem read_bi : s.ev y hy s.bi = (d.frame.b (d.base y):ℂ)⁻¹ := rfl
theorem read_ρi : s.ev y hy s.ρi = (d.frame.ρ (d.base y):ℂ)⁻¹ := rfl
theorem read_A : s.ev y hy s.A = d.frame.A (d.base y) := rfl
theorem read_t : s.ev y hy s.t = d.frame.t (d.base y) := rfl
theorem read_k : s.ev y hy s.k = d.frame.k (d.base y) := rfl
theorem read_q : s.ev y hy s.q = d.frame.q (d.base y) := rfl
theorem read_z : s.ev y hy s.z = d.frame.z (d.base y) := rfl
theorem read_ρ : s.ev y hy s.ρ = d.frame.ρ (d.base y) := rfl

theorem read_L : s.ev y hy (s.geo 0).L = d.frame.L (d.base y) := by
  change s.ev y hy (s.A * s.bi) = _
  rw [map_mul,s.read_A,s.read_bi,Meridian.L,Complex.ofReal_div,div_eq_mul_inv]

theorem read_ω : s.ev y hy s.omega = d.frame.pitch (d.base y) := by
  change s.ev y hy ((s.geo 0).L * s.ρi^2) = _
  rw [map_mul,s.read_L,map_pow,s.read_ρi,Meridian.pitch,Complex.ofReal_div,Complex.ofReal_pow,
    div_eq_mul_inv,inv_pow]

theorem read_eta : s.ev y hy (s.geo 0).η = d.frame.η (d.base y) := by
  change s.ev y hy (s.A^2*s.bi^2*s.ρi^2) = _
  rw [Meridian.η,Complex.ofReal_mul,← s.read_L hy,← s.read_ω hy]
  change _ = _ * s.ev y hy ((s.geo 0).L * s.ρi^2)
  rw [← map_mul]
  change _ = s.ev y hy ((s.A*s.bi) * (s.A*s.bi*s.ρi^2))
  congr 1
  ring

theorem L_eq : (s.geo 0).L = s.atom s.valid.regular.smooth_L := s.ext fun _ h => s.read_L h

theorem ω_eq : s.omega = s.atom s.valid.regular.smooth_omega := s.ext fun _ h => s.read_ω h

theorem read_H : s.ev y hy s.g.H = d.Hcoef (d.base y) := by
  rw [H_formula s.valid (s.mem hy),s.valid.regular.g_eq (s.mem hy)]
  change s.ev y hy (-s.ρ*(s.q+(1+(s.geo 0).η)*s.t)) = _
  rw [map_mul,map_neg,s.read_ρ,map_add,map_mul,s.read_t,map_add,map_one,s.read_eta,s.read_q]
  push_cast
  ring

theorem read_c : s.ev y hy s.g.c = -(d.frame.ℓ (d.base y):ℂ) := by
  change s.ev y hy (-(s.bi*s.ρi)) = _
  rw [map_neg,s.ell]

theorem read_B : s.ev y hy s.g.B = (B d (d.base y):ℂ) := by
  change s.ev y hy (-s.ρi^2) = _
  rw [map_neg,map_pow,s.read_ρi,FrontierOrbit.B,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_pow,inv_pow]

theorem read_β : s.ev y hy s.g.β = beta d (d.base y) := by
  change s.ev y hy (s.k-(s.geo 0).η*s.z) = _
  rw [map_sub,map_mul,s.read_k,s.read_z,s.read_eta,beta,Complex.ofReal_sub,Complex.ofReal_mul]

theorem read_J : s.ev y hy s.g.J = J d (d.base y) := by
  change s.ev y hy ((s.geo 0).data.ci * (s.geo 0).data.β * (s.geo 0).data.f) = _
  rw [(s.geo 0).K5_J,map_mul,map_add,map_one,s.read_eta]
  change _ * s.ev y hy s.g.β = _
  rw [s.read_β,J,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]

theorem read_I : s.ev y hy (s.g.δ*s.g.B) = I' d (d.base y) := by
  change s.ev y hy ((s.geo 0).data.δ * (s.geo 0).data.B) = _
  rw [(s.geo 0).K5_I]
  change s.ev y hy (s.bi*s.ρi^2) = _
  rw [map_mul,map_pow,s.read_bi,s.read_ρi]
  simp [I',inv_pow,mul_comm]

theorem read_P {f : Field} (hf : SmoothPeriod ε d.L f) (n : ℤ) :
    s.ev y hy (s.P n (s.name hf)) = adv d n f y := by
  change s.ev y hy (s.T (s.name hf) + s.omega*s.iz n*s.name hf) = _
  rw [map_add,map_mul,map_mul,s.read_T hf hy,s.read_ω,s.read_iz,s.named]
  rfl

theorem P_name {f : Field} (hf : SmoothPeriod ε d.L f) (n : ℤ) :
    s.P n (s.name hf) = s.name (reg_adv s.valid s.width s.le n hf) :=
  s.ext fun _ h => s.read_P h hf n

end
end QS.FrontierRows.Strip
