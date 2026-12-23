module

public import QS.Lib.ClockCurveExclusionWave
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The angular chart before distinguishing the real and complex
profiles. The stars on series are coefficient conjugation. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def UV (g t S H w y : Ser) :=
  g*w^2+2*(g+S)*w+2*S*(H+1)+g+t+2*(t+S)*y+t*y^2

def XV (g t S w y : Ser) :=
  -c Complex.I*(g*w^2+2*S*w+t-t*y^2-2*S*y-g)

def PV (g t S w y : Ser) :=
  c Complex.I*((g-S)*w-(t-S)*y+g-t)

def ZV (g t S w y : Ser) :=
  (-(g+t)-S*(w+y))*UV g t S (w*y) w y - XV g t S w y * PV g t S w y

def angularK (r L : ℂ) := UV (c u.g) (c (conj u.g)) (c (u.S L)) (c (radius r))
  (u.phaseAt r) (laurentConj (u.phaseAt r))

def angularA (r L : ℂ) := XV (c u.g) (c (conj u.g)) (c (u.S L))
  (u.phaseAt r) (laurentConj (u.phaseAt r))

def angularP (r L : ℂ) := PV (c u.g) (c (conj u.g)) (c (u.S L))
  (u.phaseAt r) (laurentConj (u.phaseAt r))

def angularY (r L : ℂ) := ZV (c u.g) (c (conj u.g)) (c (u.S L))
  (u.phaseAt r) (laurentConj (u.phaseAt r))

namespace Chart

variable {u} {r L : ℂ} (h : u.Chart r L)
include h

theorem v_star : laurentConj u.scaledV =
    2*c (conj u.g)*laurentConj (u.phaseAt r)^2 +
    4*c (u.S L)*laurentConj (u.phaseAt r) + 2*c u.g := by
  rw [h.v_val]
  simp only [map_add,map_mul laurentConj,map_pow,map_ofNat,conj_c,h.real_S,starRingEnd_apply,
    star_star]

theorem sum : c u.n^2*u.K = u.angularK r L := by
  have h₀ : 2*(c u.n^2*u.K) = u.scaledV + laurentConj u.scaledV + 2*u.scaledF := by
    simp only [scaledV,V,scaledF,map_mul laurentConj,map_pow,u.cn',map_add,map_sub,u.cK,u.cF,
      u.cA,conj_c,Complex.conj_I,map_neg]
    ring
  apply mul_left_cancel₀ two_ne
  rw [h₀,h.v_star,h.v_val,h.f_val,angularK,UV,radius]
  simp only [map_mul c,map_add c,map_one c,map_ofNat c]
  ring

theorem diff : c u.n^2*u.A = u.angularA r L := by
  have h₀ : 2*c Complex.I*(c u.n^2*u.A) = u.scaledV - laurentConj u.scaledV := by
    simp only [scaledV,V,map_mul laurentConj,map_pow,u.cn',map_add,map_sub,u.cK,u.cF,
      u.cA,conj_c,Complex.conj_I,map_neg]
    ring
  apply mul_left_cancel₀ (mul_ne_zero two_ne ((map_ne_zero c).mpr Complex.I_ne_zero))
  rw [h₀,h.v_star,h.v_val,angularA,XV]
  linear_combination 2*(c u.g*u.phaseAt r^2+2*c (u.S L)*u.phaseAt r+c (conj u.g)-
    c (conj u.g)*laurentConj (u.phaseAt r)^2-2*c (u.S L)*laurentConj (u.phaseAt r)-c u.g)*ci_sq

theorem nK : u.angularK r L ≠ 0 := by
  rw [← h.sum]
  exact mul_ne_zero (pow_ne_zero _ u.cn) u.nK

theorem x_eq : u.x = c u.n * u.angularA r L / u.angularK r L := by
  rw [← h.sum,← h.diff,A]
  have hn := u.cn
  have hk := u.nK
  field_simp

end Chart

end

end QS.ClockCurve.Curve
