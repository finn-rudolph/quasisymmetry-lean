module

public import QS.Lib.ClockRationalProjectionFlow
public import QS.Lib.ClockCurveExclusionCircle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The two signs of the angular chart. The equal-root specialization
also parametrizes the quadratic orbit, with H = 4m+1. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open Curve

noncomputable section

structure End where
  P : Parameters
  g : ℂ
  t : ℂ
  S : ℂ
  H : ℂ
  D : ℂ
  extra : ℕ → ℂ
  j : ℂ
  y : Rat
  nn : P.n ≠ 0
  ng : g ≠ 0
  tr : Transcendental ℂ y
  dy : euler j y = -y
  sq : j^2 = -1
  fourth : P.n^4 = 4*(S^2-g*t)*(H-1)^2

namespace End

variable (e : End)

def u := C₀ e.g + 2*(C₀ e.g+C₀ e.S)*e.y +
  (2*C₀ e.S*(C₀ e.H+1)+C₀ e.g+C₀ e.t)*e.y^2 +
  2*(C₀ e.t+C₀ e.S)*C₀ e.H*e.y^3 + C₀ e.t*C₀ e.H^2*e.y^4

def v := -C₀ e.g - 2*C₀ e.S*e.y + (C₀ e.g-C₀ e.t)*e.y^2 +
  2*C₀ e.S*C₀ e.H*e.y^3 + C₀ e.t*C₀ e.H^2*e.y^4

def p := C₀ e.g - C₀ e.S + (C₀ e.g-C₀ e.t)*e.y +
  (C₀ e.S-C₀ e.t)*C₀ e.H*e.y^2

def z := -((C₀ e.g+C₀ e.t)*e.y+C₀ e.S+C₀ e.S*C₀ e.H*e.y^2)*e.u + e.v*e.p

def form : Data where
  K := e.u / (e.y^2 * C₀ e.P.n^2)
  A := C₀ e.j * e.v / (e.y^2 * C₀ e.P.n^2)
  b := (C₀ (A₁ e.D e.S e.g) + C₀ (A₁ e.D e.S e.t)*C₀ e.H*e.y^2) / (e.y*C₀ e.P.n)
  d := (C₀ (A₂ e.D e.g) + C₀ (A₂ e.D e.t)*C₀ e.H^2*e.y^4) / (e.y^2*C₀ e.P.n)

theorem nj : e.j ≠ 0 := by
  intro h
  have he := e.sq
  rw [h] at he
  norm_num at he

theorem j2 : C₀ e.j ^ 2 = -1 := by rw [← map_pow,e.sq,map_neg,map_one]

theorem n4 : C₀ e.P.n^4 = 4*(C₀ e.S^2-C₀ e.g*C₀ e.t)*(C₀ e.H-1)^2 := by
  rw [← map_pow,e.fourth]
  simp only [map_mul,map_sub,map_one,map_ofNat,map_pow]

theorem cn : C₀ e.P.n ≠ 0 := (map_ne_zero C₀).mpr e.nn
theorem ny : e.y ≠ 0 := e.tr.ne_zero

theorem positive (hy : e.y = X₀⁻¹) (hj : e.j = Complex.I) :
    e.form = complexData e.P.n e.g e.t e.S e.H e.D := by
  have hx : X₀ ≠ 0 := RatFunc.transcendental_X.ne_zero
  have hn := e.cn
  unfold form complexData u v
  rw [hy,hj]
  dsimp only
  congr 1 <;> field_simp <;> ring

theorem negative (hy : e.y = X₀/C₀ e.H) (hj : e.j = -Complex.I)
    (hh : e.H ≠ 0) : e.form = complexData e.P.n e.t e.g e.S e.H e.D := by
  have hx : X₀ ≠ 0 := RatFunc.transcendental_X.ne_zero
  have hn := e.cn
  have hH := (map_ne_zero C₀).mpr hh
  unfold form complexData u v
  rw [hy,hj,map_neg]
  dsimp only
  congr 1 <;> field_simp <;> ring

end End

theorem orbit_chart (P : Parameters) (g L D a v m b d : ℂ)
    (hn : P.n ≠ 0) (hg : g ≠ 0)
    (hL : v = 1-L/2) (hμ : a = P.n^2/(16*g))
    (hb : b = -8*g*((2*g+1)*L-2*D-9*g-1)/P.n)
    (hd : d = 8*g*(-(2*g-1)*D-6*g^2+4*g)/P.n) :
    orbitData a v m b d = complexData P.n g g (g*(1-2*v)) (4*m+1) (D+3*g) := by
  have hx : X₀ ≠ 0 := RatFunc.transcendental_X.ne_zero
  have hcn := (map_ne_zero C₀).mpr hn
  have hcg := (map_ne_zero C₀).mpr hg
  rw [hb,hd,hμ,hL]
  simp only [orbitData,complexData,phaseT,A₁,A₂,map_mul,map_add,map_sub,map_pow,
    map_neg,map_one,map_div₀,map_ofNat]
  congr 1 <;> field_simp <;> ring

end
end QS.ClockCurve.Rational.Projection
