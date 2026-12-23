module

public import QS.Lib.ClockCurveBranchHalfSeed
public import QS.Lib.ClockCurveExclusionExceptional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The coefficient of h² times a Laurent polynomial at the final
index. This reads the constant term at order two and vanishes at 5/2. -/

public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {B : Base w}
  {l : Layer B} {x : Ser} {a b d f r : ℂ}

theorem Layer.J.laurent (hj : l.J (x*B.h^2) a b d f)
    (hh : B.h = clock u r) (hr : r ≠ 0) {A C D : ℂ}
    (hx : x = c A + (c C*u.z^2 + c D*u.z) + laurentConj (c C*u.z^2 + c D*u.z)) :
    f = l.δ*A := by
  let R := laurentConj (c C*u.z^2 + c D*u.z)
  have he : OrdGe w.o R (w.o B.h) := by
    simp only [R,map_add,map_mul,map_pow,conj_c,u.phase.star]
    have hz : w.o u.z⁻¹ = w.o B.h := by rw [w.law.inv u.nz,B.ho]
    have hs := w.law.ge_mul (w.mem.mp (w.const (conj C))) (w.law.ge_pow (OrdGe.of_eq hz) 2)
    have ht := w.law.ge_mul (w.mem.mp (w.const (conj D))) (OrdGe.of_eq hz)
    rw [zero_add] at ht
    exact w.law.ge_add (Higher.of_ge hs (by push_cast; linarith [B.pos])).ge ht
  have ht : l.J (R*B.h^2) 0 0 0 0 := by
    simp only [Layer.J,map_zero,zero_mul,zero_add,sub_zero]
    exact Tail.of_gt (Higher.of_ge (w.law.ge_mul he (w.law.ge_pow (OrdGe.of_eq (rfl :
      w.o B.h = _)) 2)) (by push_cast; linarith [B.pos,l.hi]))
  have h₁ := ((J.h l).mul (J.h l)).smul A
  have h₂ := (J.const l (C*(-1/r)^2)).add ((J.h l).smul (D*(-1/r)))
  have hz : c (-1/r) = B.h*u.z := by rw [hh,clock_z u hr]
  have hp := hj.sub ((h₁.add h₂).add ht)
  have hh' : x*B.h^2 - (c A*(B.h*B.h) +
      (c (C*(-1/r)^2) + c (D*(-1/r))*B.h) + R*B.h^2) = 0 := by
    rw [hx,map_mul,map_mul,map_pow,hz]
    unfold R
    ring
  rw [hh'] at hp
  convert sub_eq_zero.mp hp.coef using 1
  ring

theorem transform {x' : Ser} {f' : ℂ} (hj : l.J x a b d f) (hx : x' = x) (hf : f' = f) :
    ∃ a b d, l.J x' a b d f' := by rw [hx,hf]; exact ⟨_,_,_,hj⟩

namespace Has

variable {z : Point} {w : EndPlace z.u} {B : Base w} {l : Layer B} (h : Has z l)
include h

theorem k_row : ∃ a b d, l.J (z.u.scaledK*B.h^2) a b d
    (z.u.g*(2*z.k+z.δ*z.L^2-2*z.χ*z.L)) := by
  have hk := (h.curv.mul h.curv).smul (z.u.n^2)
  have hn := z.u.nn
  rw [h.hd,h.hc,← h.spin]
  apply transform hk
  · rw [scaledK,map_pow]; ring
  · field_simp; ring

theorem g_row : ∃ a b d, l.J (z.u.scaledG*B.h^2) a b d
    (z.u.g^2*(2*z.y+z.δ*(2-2*z.L)^2+8*z.χ*(2-2*z.L))) := by
  have hp := h.velocity.mul (Layer.J.h l)
  have hh := ((hp.mul hp).add (h.tors.mul h.tors)).smul (z.u.n^2)
  rw [h.hd,h.hc]
  have hn := z.u.nn
  apply transform hh
  · rw [scaledG,Curve.G,map_pow]; ring
  · simp only [mul_zero,zero_mul,zero_add,add_zero]
    field_simp
    ring

theorem sum (hg : z.u.g = -1/4) (hd : z.δ = 0) (hc : z.χ = 1)
    (hl : z.u.LaurentH (-1) 0 z.r z.L) :
    z.y/8-z.k/2+1-z.L/2 = 0 := by
  obtain ⟨_,_,_,hk⟩ := h.k_row
  obtain ⟨_,_,_,hy⟩ := h.g_row
  obtain ⟨a,_,he⟩ := hl
  have hh := hy.add hk
  rw [← add_mul,show z.u.scaledG+z.u.scaledK = z.u.H (-1) 0 by
    simp only [scaledG,scaledK,Curve.K,H,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_zero,map_neg,map_one,map_zero];ring] at hh
  unfold Principal at he
  have hr := hh.laurent h.phase h.coeff.nr he
  rw [hg,hd,hc,← h.hd,hd] at hr
  linear_combination hr

end Has

theorem half_result (checks : Check.EndTests) {L t : ℂ} (he : Expansion w r L t)
    (hc : u.Coeff r L) (hg : u.g = -1/4)
    (f : Fraction w) (b d : ℂ) (hs : f.order = 3/2) (hd : d ≠ 0)
    (hy : w.small ((u.Y/u.k-c t-c (t^2*(2-L)/u.n)/u.k)/f.e-c b))
    (hz : w.small ((u.z/u.k-c (-u.n/(t*r))-c (-L/r)/u.k)/f.e-c d))
    (ha : 2*(t^2+1)*u.n*(t*r)*d + 2*u.n^2*t*b = 0) :
    12*u.W+10*L-7*u.d₀-2 = 0 ∧ 108*u.W+6*L+33*u.d₀+80 = 0 ∧
    (u.LaurentH (-1) 0 r L →
      (24*u.W/5+12*L-12*u.d₀/5-164/15)/8 -
      (24*u.W/5+5*L-32*u.d₀/5+317/30)/2 + 1 - L/2 = 0) := by
  obtain ⟨B,hm,x,k,y,h⟩ := lift_seed he checks.toGuards hc hg f hs hd hy hz ha
  obtain ⟨h₁,h₂⟩ := h.late_rows checks hg (B.s5 hm) rfl rfl
  refine ⟨h₁,h₂,fun hl => ?_⟩
  obtain ⟨_,hk,hy⟩ := h.fifth checks.toGuards hg (B.s5 hm) rfl rfl
  have hh := h.sum hg rfl rfl hl
  rw [hk,hy] at hh
  exact hh

end QS.ClockCurve.Curve.Branch
