module

public import QS.Lib.ClockCurveExclusionSlowModel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Differentiation of the slow rational expressions in the
ambient formal Laurent series field. -/

public section

namespace QS.ClockCurve.Low

open LaurentSeries TaylorField

private theorem Dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℂ (OfNat.ofNat n : Ser) = 0 := by
  rw [← map_ofNat c n,derivative_C]

private theorem Ddiv (x y : Ser) (hy : y ≠ 0) :
    derivative ℂ (x/y) = (derivative ℂ x*y-x*derivative ℂ y)/y^2 := by
  rw [div_eq_mul_inv,derivative_mul,derivative_inv hy]
  field_simp
  ring

private theorem Dconst (x y : Ser) (hy : derivative ℂ y = 0) :
    derivative ℂ (x/y) = derivative ℂ x/y := by
  by_cases he : y = 0
  · rw [he,div_zero,map_zero,div_zero]
  rw [Ddiv _ _ he,hy]
  field_simp
  ring

private theorem Dden (m v : ℂ) (t : Ser) :
    derivative ℂ (L (c m) (c v) t) = (2*t-c v)*derivative ℂ t := by
  simp only [L,map_sub,derivative_mul,derivative_C]
  ring

private theorem DT (m v : ℂ) (t : Ser) :
    derivative ℂ (T (c m) (c v) t) = Tp (c m) (c v) t * derivative ℂ t := by
  rw [T,Dconst _ _ (Dnum _)]
  simp only [Tp,map_sub,map_add,map_neg,derivative_mul,derivative_C,derivative_pow]
  repeat' rw [Dnum]
  push_cast
  ring

private theorem DG (m v : ℂ) (t : Ser) :
    derivative ℂ (G (c m) (c v) t) = Gp (c m) (c v) t * derivative ℂ t := by
  rw [G,Dconst _ _ (Dnum _)]
  simp only [Gp,map_sub,map_add,derivative_mul,derivative_C,derivative_pow]
  repeat' rw [Dnum]
  push_cast
  ring

private theorem DGp (m v : ℂ) (t : Ser) :
    derivative ℂ (Gp (c m) (c v) t) = (8/36)*derivative ℂ t := by
  rw [Gp,Dconst _ _ (Dnum _)]
  simp only [map_sub,map_add,map_neg,derivative_mul,derivative_C]
  repeat' rw [Dnum]
  ring

private theorem DP (v : ℂ) (t : Ser) :
    derivative ℂ (P (c v) t) = derivative ℂ t/3 := by
  rw [P,Dconst _ _ (Dnum _),map_sub,derivative_mul,derivative_C]
  repeat' rw [Dnum]
  ring

namespace Model

variable {u : Curve} {a v m : ℂ} {t Z : Ser} (h : Model u a v m t Z)

include h

theorem hdp : derivative ℂ u.p = -9*c a*C (c m) (c v) t/L (c m) (c v) t^2 := by
  have hz : Z^2 = q (c m) t := h.circle
  have hl : L (c m) (c v) t ≠ 0 := h.toOrbit.denom
  rw [h.hp,Ddiv _ _ hl,derivative_mul,derivative_mul,derivative_C,
    DP,Dden,h.hs,h.hr,C]
  congr 1
  ring_nf
  simp only [h.hn,hz]
  ring

theorem hdy : derivative ℂ u.Y = -9*Z*U (c m) (c v) t/L (c m) (c v) t^2 := by
  have ha := h.ha
  have hl : L (c m) (c v) t ≠ 0 := h.toOrbit.denom
  rw [h.hy,Ddiv _ _ (mul_ne_zero ha hl),derivative_mul,derivative_mul,
    derivative_C,derivative_C,DT,Dden,h.hs,U]
  field_simp
  ring_nf
  simp only [h.hn]
  ring

theorem hdg : derivative ℂ u.G = -9/c a*c u.n*r*Z*Gp (c m) (c v) t := by
  rw [h.hg,derivative_mul,Dconst _ _ (derivative_C _),map_neg,Dnum,DG,h.hs]
  ring

theorem hddg : derivative ℂ (derivative ℂ u.G) = 81*r^2*Gpp (c m) (c v) t := by
  have ha := h.ha
  have hz : Z^2 = q (c m) t := h.circle
  have hr : derivative ℂ (r : Ser) = 0 := by
    rw [r,Dconst _ _ (Dnum _),map_neg,Dnum,neg_zero,zero_div]
  rw [h.hdg,derivative_mul,derivative_mul,derivative_mul,derivative_mul,
    Dconst _ _ (derivative_C _),map_neg,Dnum,derivative_C,hr,DGp,h.hs,h.hr,Gpp]
  field_simp
  ring_nf
  simp only [h.hn,hz]
  ring

end Model

end QS.ClockCurve.Low
