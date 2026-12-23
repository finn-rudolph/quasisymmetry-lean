module

public import QS.Lib.ClockMixedJetLaurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The two by two pivots. After adjusting the link, the change in
P equals m times the change in z. Thus the first column includes
this m. The second row is always the cubic. At three use H for
the first row, retaining Q₃ as a residual. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

structure Matrix2 where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

namespace Matrix2

variable (M : Matrix2)

def determinant := M.a*M.d-M.b*M.c
def dz (u v : ℂ) := (M.b*v-M.d*u)/M.determinant
def dy (u v : ℂ) := (M.c*u-M.a*v)/M.determinant

theorem solve (hn : M.determinant ≠ 0) {u v z y : ℂ}
    (hu : u + (M.a*z + M.b*y) = 0)
    (hv : v + (M.c*z + M.d*y) = 0) :
    z = M.dz u v ∧ y = M.dy u v := by
  constructor
  · apply (eq_div_iff hn).mpr
    unfold determinant
    linear_combination M.d*hu-M.b*hv
  · apply (eq_div_iff hn).mpr
    unfold determinant
    linear_combination M.a*hv-M.c*hu

end Matrix2

def pivot (e : Input) (m : ℕ) : Matrix2 :=
  ⟨if m = 3 then -2*(e.g^2-e.a*e.g) else qp e.g m * m,
   if m = 3 then 2*e.g^2 else qy e.g m, cp e.g m * m, cy e.g m⟩

/-- Only the profile quadratic, g ≠ 0 and the value of a are needed
for the solve. No oscillator, phase, or spectral guard occurs. -/
structure Regular (e : Input) : Prop where
  root : Root e.g
  ng : e.g ≠ 0
  three : 7*e.a*e.g + e.a + 6*e.g^2 ≠ 0

namespace Regular

variable {e : Input}

theorem fast (hg : fastEq e.g = 0) (hn : e.g ≠ 0) (ha : e.a = -(1/2)) : Regular e := by
  refine ⟨Or.inl hg,hn,?_⟩
  rw [ha]
  intro he
  unfold fastEq at hg
  have hh : e.g = (6*3-1228/2 : ℂ)/(1228*7/2-6*172) := by
    apply (eq_div_iff (by norm_num)).mpr
    linear_combination 6*hg-1228*he
  rw [hh] at hg
  norm_num at hg

theorem linear (hg : linearEq e.g = 0) (hn : e.g ≠ 0) (ha : e.a = 20/583) : Regular e := by
  refine ⟨Or.inr hg,hn,?_⟩
  rw [ha]
  intro he
  unfold linearEq at hg
  have hh : e.g = (8497225*20/583-6*5666416 : ℂ)/(6*14984849-8497225*140/583) := by
    apply (eq_div_iff (by norm_num)).mpr
    linear_combination 6*hg-8497225*he
  rw [hh] at hg
  norm_num at hg

theorem nonzero (h : Regular e) {m : ℕ} (hm : 0 < m) : (pivot e m).determinant ≠ 0 := by
  by_cases h3 : m = 3
  · subst m
    have he : (pivot e 3).determinant =
        72*e.g^3*(7*e.a*e.g+e.a+6*e.g^2) := by
      simp [Matrix2.determinant,pivot,cp,cy]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.ng)) h.three
  have he : (pivot e m).determinant = 12*e.g^3*m*((m:ℂ)-3)*det e.g m := by
    simp only [Matrix2.determinant,pivot,ite_eq_right h3,qp,qy,cp,cy,det,Rat.cast_natCast]
    ring
  rw [he]
  have h₃ : (m:ℂ) ≠ 3 := by exact_mod_cast h3
  have h₀ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ h.ng)) h₀) (sub_ne_zero.mpr h₃)) (h.root.det_ne _)

end Regular

end
end QS.ClockCurve.Curve.Mixed.Jet
