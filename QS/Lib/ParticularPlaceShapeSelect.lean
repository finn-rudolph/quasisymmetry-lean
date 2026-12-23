module

public import QS.Lib.ParticularPlaceShapePositive
public import QS.Lib.ParticularPlaceShapeZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace QS.PressurePlace

open TaylorField Tilt
open scoped LaurentSeries

variable {d : PressureData} {s : ℝ}
  {h : Curve (d.germField s) (d.coord s 0)} {b t e c y : ℂ} {z : d.germField s}

theorem affine_real (h : Curve (d.germField s) (d.coord s 0)) (hn : (d.profiles.n : ℂ) ≠ 0)
    (ht : (d.coord s 0) ^ 2 * (d.coord s 3 - algebraMap ℂ (d.germField s) t) =
      algebraMap ℂ (d.germField s) b * algebraMap ℂ (d.germField s) (d.profiles.n : ℂ)) :
    (b.re : ℂ) = b ∧ (t.re : ℂ) = t :=
  real_affine (Y := d.coord s 3) h (by rw [taylor_k, taylor_eq, laurentConj_realToLaurent])
    (by rw [taylor_Y, taylor_eq, laurentConj_realToLaurent]) hn (by simp) ht

theorem shape_real (h : Curve (d.germField s) (d.coord s 0)) (hn : (d.profiles.n : ℂ) ≠ 0)
    (hy : y = -1 / 9 ∨ y = 5 / 583)
    (hb : b ≠ 2) (hb' : (b.re : ℂ) = b)
    (hp : d.coord s 2 - algebraMap ℂ (d.germField s) b * d.germX s =
      (2 - algebraMap ℂ (d.germField s) b) * z)
    (hk : z ^ 2 = algebraMap ℂ (d.germField s) y * (d.coord s 0) ^ 2 - algebraMap ℂ (d.germField s) c)
    (hx : (d.coord s 0) ^ 2 * (d.germX s - z) = algebraMap ℂ (d.germField s) e * z)
    (hc : e ^ 2 * c = (d.profiles.n : ℂ) ^ 2) :
    y = 5 / 583 ∧ (e.re : ℂ) = e ∧ (c.re : ℂ) = c ∧ 0 < c.re := by
  have hy' : y ≠ 0 := by rcases hy with rfl | rfl <;> norm_num
  have hz := h.diff_quadratic (N := y / 2) (c := -c) (f := z) (by
      intro h0
      exact h.diff_k_ne ((congrArg h.diff h0).trans h.diff_zero)) (by simp [hy']) (by
        rw [map_div₀, map_ofNat, map_neg]
        linear_combination hk)
  have nz : z ≠ 0 := by rintro rfl; exact hz h.diff_zero
  obtain ⟨Z, hZ⟩ := real_z (P := taylorSeries d.pD s) (X := taylorSeries d.x s) hb' hb hp (by rw [taylor_p, taylor_eq]) (by rw [taylor_x, taylor_eq])
  have he := real_ratio (k := d.coord s 0) (x := d.germX s) (z := z) (by rw [taylor_k, taylor_eq, laurentConj_realToLaurent])
    (by rw [taylor_x, taylor_eq, laurentConj_realToLaurent]) (by rw [hZ, laurentConj_realToLaurent]) nz hx
  have nm : d.profiles.n ≠ 0 := by exact_mod_cast hn
  have ne : e.re ≠ 0 := by
    intro he0
    rw [← he, he0, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hc
    exact pow_ne_zero 2 hn hc.symm
  have hr : ((d.profiles.n ^ 2 / e.re ^ 2 : ℝ) : ℂ) = c := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, he, ← hc,
      mul_div_cancel_left₀ _]
    rw [← he]
    exact pow_ne_zero 2 (by exact_mod_cast ne)
  have hcr := congrArg Complex.re hr
  rw [Complex.ofReal_re] at hcr
  have hK : (d.coord s 0 : ℂ⸨X⸩) = realToLaurent (taylorSeries d.k s) := by rw [taylor_k, taylor_eq]
  exact ⟨hy.resolve_left (y_positive nm he hK hZ hc hk), he, by rw [← hcr]; exact hr,
    by rw [← hcr]; positivity⟩

end QS.PressurePlace
