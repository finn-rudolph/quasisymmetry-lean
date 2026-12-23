module

public import QS.Lib.ClockCurveBranchLaurent
public import QS.Lib.ClockCurveBranchInduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Order-two comparison. K and G fix U₂ and V₂. The two coefficients
of X₂ in the cleared Q,C equations are -36g(4g+1), -6g²(38g+11).
At d₀ = 3 these do not vanish simultaneously. -/

@[expose] public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField Check
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w w' : EndPlace u} {r L x k y x' k' y' : ℂ}

def Second (w : EndPlace u) (r L x k y : ℂ) : Prop :=
  ∃ (B : Base w) (t : ℂ), B.m = 0 ∧ Has (point B.square t r L x k y) B.square

theorem principal {a : Ser} {e b d : ℂ}
    (h : a = c e + (c b*u.z^2 + c d*u.z) + laurentConj (c b*u.z^2 + c d*u.z)) :
    a - (c b*u.z^2 + c d*u.z) ∈ w.reg := by
  rw [h,add_right_comm,add_sub_cancel_right]
  simp only [map_add,map_mul,map_pow,conj_c,u.phase.star]
  have hi := w.inv_mem w.pole.le
  exact w.reg.add_mem (w.const _) (w.reg.add_mem
    (w.reg.mul_mem (w.const _) (w.reg.pow_mem hi _)) (w.reg.mul_mem (w.const _) hi))

theorem second (hc : u.Coeff r L) (hl : u.LaurentKG r L)
    (he : ∃ t, Expansion w r L t) : ∃ x k y, Second w r L x k y := by
  obtain ⟨t,ht⟩ := he
  obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := hl
  have hi : IntegralTop w r L := ⟨principal ha,principal hb⟩
  obtain ⟨x,k,y,hh⟩ := integral hc hi ht
  exact ⟨x,k,y,basis w hc.nr 0,t,by simp only [basis,map_zero,zero_mul],hh⟩

namespace Second
variable (h : Second w r L x k y)
include h

theorem scalars {a b : ℂ} (ha : u.scaledK = c a+u.topK r L+laurentConj (u.topK r L))
    (hb : u.scaledG = c b+u.topG r L+laurentConj (u.topG r L)) :
    u.g*(2*k+L^2) = a ∧ u.g^2*(2*y+(2-2*L)^2) = b := by
  obtain ⟨B,t,_,hh⟩ := h
  obtain ⟨_,_,_,hk⟩ := hh.k_row
  obtain ⟨_,_,_,hy⟩ := hh.g_row
  have hk' := hk.laurent hh.phase hh.coeff.nr ha
  have hy' := hy.laurent hh.phase hh.coeff.nr hb
  simpa only [point,Base.square,one_mul,mul_zero,zero_mul,sub_zero,add_zero] using And.intro hk' hy'

theorem equations (checks : Guards) (hr : conj u.g = u.g) (hd : u.d₀ = 3) :
    let z := Point.mk u 0 r L x k y 2 1 0
    rq.val z.env = 0 ∧ rc.val z.env = 0 := by
  obtain ⟨B,t,_,hh⟩ := h
  have hp := valid2 (z := point B.square t r L x k y) B.s2 rfl rfl
  have hq := apply_eq hh hr hp (valid3 hd) (mult (rowQ checks hh.rows) 9) rQ
  have hc := apply_eq hh hr hp (valid3 hd) (rowC checks hh.rows) rC
  exact ⟨hq,hc⟩

theorem unique (checks : Guards) (hr : conj u.g = u.g) (hd : u.d₀ = 3)
    (hl : u.LaurentKG r L) (h' : Second w' r L x' k' y') : x = x' ∧ k = k' ∧ y = y' := by
  obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := hl
  obtain ⟨hk,hy⟩ := h.scalars ha hb
  obtain ⟨hk',hy'⟩ := h'.scalars ha hb
  have hg : u.g ≠ 0 := by obtain ⟨_,_,_,hh⟩ := h; exact hh.coeff.ng
  have ek : k = k' := by
    apply mul_left_cancel₀ hg
    linear_combination (hk-hk')/2
  have ey : y = y' := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    linear_combination (hy-hy')/2
  subst k' y'
  obtain ⟨hq,hc⟩ := h.equations checks hr hd
  obtain ⟨hq',hc'⟩ := h'.equations checks hr hd
  norm_num [rq,rc,Form.sum,Form.sq,Form.cube,Form.prod,Form.val,Point.env,
    Slice.Lift.L,W,X,U,V,G] at hq hc hq' hc'
  have eq : (4*u.g+1)*(x-x') = 0 := by
    apply mul_left_cancel₀ hg
    linear_combination (hq'-hq)/36
  have ec : (38*u.g+11)*(x-x') = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    linear_combination (hc'-hc)/6
  refine ⟨?_,rfl,rfl⟩
  linear_combination (2*ec-19*eq)/3

theorem starts (hw : w.o u.z = -1) :
    Higher w.o (u.x - (c (rate u)+c (2*rate u)*clock u r)
      - c (rate u*x)*clock u r^2) 2 ∧
    Higher w.o (u.Y*clock u r -
      (c (u.g/u.n)+c ((2-2*L)*(u.g/u.n))*clock u r+c ((u.g/u.n)*y)*clock u r^2)) 2 := by
  obtain ⟨B,t,hm,hh⟩ := h
  have ho : w.o B.h = 1 := by rw [B.ho,hw,neg_neg]
  have he (A : Ser) (ha : B.square.Tail A) : Higher w.o A 2 := by
    obtain ⟨a,ha,h₁⟩ := ha
    change Higher w.o _ (w.o (B.h^2)) at h₁
    have h₂ : w.o (B.h^2) = 2 := by rw [w.law.pow B.hn,ho];norm_num
    have hz : a = 0 := ha.resolve_right (by change ¬2*w.o B.h < w.o (B.h^2); rw [h₂,ho];norm_num)
    simpa only [hz,map_zero,zero_mul,sub_zero,h₂] using h₁
  have hx := he _ hh.tilt
  have hy := he _ hh.tors
  simp only [point,Base.square,map_zero,hm,mul_zero,add_zero,show B.h = clock u r from hh.phase] at hx hy
  simp only [sub_sub]
  exact ⟨hx,hy⟩

end Second
end
end QS.ClockCurve.Curve.Branch
