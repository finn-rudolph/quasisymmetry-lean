module

public import QS.Proofs.ParticularAlgChart
public import QS.Proofs.AlgFastBranchDimension
public import QS.Lib.ParticularAlgAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The polar functions used at a principal direction. They are
defined in the ambient germ field, before choosing a valuation. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open LaurentSeries Pressure TaylorField

noncomputable section

structure Polar where
  k : Germ
  X : Germ
  p : Germ
  T : Germ
  G : Germ
  n : Germ
  norm : G = p^2+T^2
  moving : p-X ≠ 0
  hk : Transcendental ℂ k
  hg : G ≠ 0
  dk : derivative ℂ k = k*(p-X)
  dx : derivative ℂ X = X^2 + Tilt.W k n T

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

def polar (h : Chart d J s) : Polar where
  k := taylorAt d.k s
  X := taylorAt d.x s
  p := taylorAt d.pD s
  T := taylorAt d.Yc s
  G := taylorAt d.Gc s
  n := frequency d
  norm := taylor_Gc h.regular h.center
  moving := by
    intro he
    have hd := taylor_k_rate h.regular h.center
    rw [he,mul_zero,← taylor_deriv] at hd
    exact taylor_ne_zero (h.moving s h.center) hd
  hk := taylor_transcendental h.connected h.center h.analytic.1
    (moves_of_rate h.regular h.center (h.moving s h.center))
  hg := taylor_ne_zero (h.positive s h.center).ne'
  dk := taylor_k_rate h.regular h.center
  dx := taylor_x_rate h.regular (PressureRowModel.ratesOn_of_riccatiOn h.regular h.rows.1) h.center

namespace Polar

variable (w : Polar)

def α := (w.p * derivative ℂ w.p + w.T * derivative ℂ w.T)/w.G
def β := (w.p * derivative ℂ w.T - w.T * derivative ℂ w.p)/w.G
def c := w.p⁻¹
def x := w.X*w.c
def v := w.T*w.c
def a := w.α*w.c
def B := w.β*w.c
def S := derivative ℂ w.β*w.c^2
def Y := w.k^2/w.G
def ell := w.k⁻¹^2
def r := w.p/w.k
def i := (1-w.x)⁻¹

def D : Derivation ℂ Germ Germ := relative w.p

theorem apply (f : Germ) : w.D f = w.c * derivative ℂ f := by
  rw [D,relative_apply,div_eq_inv_mul,c]

theorem components : derivative ℂ w.p = w.α*w.p - w.β*w.T ∧
    derivative ℂ w.T = w.α*w.T + w.β*w.p := by
  have hg := w.hg
  unfold α β
  constructor <;> field_simp <;> rw [w.norm] <;> ring

theorem dg : derivative ℂ w.G = 2*w.α*w.G := by
  unfold α
  rw [mul_assoc,div_mul_cancel₀ _ w.hg]
  have he : w.G = Tilt.norm w.p w.T := w.norm
  rw [he,Speed.D_norm]
  ring

theorem cp (hp : w.p ≠ 0) : w.c*w.p = 1 := inv_mul_cancel₀ hp

theorem shift (hp : w.p ≠ 0) : 1-w.x ≠ 0 := by
  rw [x,← w.cp hp,mul_comm w.c w.p,← sub_mul]
  exact mul_ne_zero w.moving (inv_ne_zero hp)

theorem rq (hp : w.p ≠ 0) : w.r^2 * (w.Y*(1+w.v^2)) = 1 := by
  have hk := w.hk.ne_zero
  have hg := w.hg
  unfold r Y v c
  field_simp
  rw [w.norm]

theorem dy (hp : w.p ≠ 0) : w.D w.Y = 2*(1-w.x-w.a)*w.Y := by
  have he : w.G*w.Y = w.k^2 := by rw [Y,mul_div_cancel₀ _ w.hg]
  have hd := congrArg w.D he
  rw [w.D.leibniz,smul_eq_mul,smul_eq_mul,w.apply w.G,w.dg,sq,w.D.leibniz,
    smul_eq_mul,w.apply w.k,w.dk] at hd
  apply mul_left_cancel₀ w.hg
  unfold x a
  linear_combination hd - 2*w.c*(w.p-w.X)*he + 2*w.G*w.Y*w.cp hp

theorem dr (hp : w.p ≠ 0) : w.D w.r = (w.a-w.B*w.v-(1-w.x))*w.r := by
  have he : w.r*w.k = w.p := div_mul_cancel₀ _ w.hk.ne_zero
  have hd := congrArg w.D he
  rw [w.D.leibniz,smul_eq_mul,smul_eq_mul,w.apply w.k,w.dk,w.apply w.p,w.components.1] at hd
  apply mul_left_cancel₀ w.hk.ne_zero
  unfold x a B v
  linear_combination hd - (w.α*w.c-w.β*w.T*w.c^2)*he -
    (w.k*w.r - w.β*w.T*w.c)*w.cp hp

theorem dc (hp : w.p ≠ 0) : w.D w.c = -(w.a-w.B*w.v)*w.c := by
  have hd := congrArg w.D (w.cp hp)
  rw [w.D.leibniz,smul_eq_mul,smul_eq_mul,w.apply w.p,w.components.1,w.D.map_one_eq_zero] at hd
  apply mul_left_cancel₀ hp
  unfold a B v
  linear_combination hd - w.β*w.T*w.c^2*w.cp hp

theorem dv (hp : w.p ≠ 0) : w.D w.v = w.B*(1+w.v^2) := by
  rw [v,w.D.leibniz,smul_eq_mul,smul_eq_mul,w.dc hp,w.apply w.T,w.components.2]
  unfold a B v
  linear_combination w.β*w.c*w.cp hp

theorem db (hp : w.p ≠ 0) : w.D w.B = w.S-(w.a-w.B*w.v)*w.B := by
  rw [B,w.D.leibniz,smul_eq_mul,smul_eq_mul,w.dc hp,w.apply w.β]
  unfold S B
  ring

end Polar

end

end QS.ParticularAlg.Fast.Branch
