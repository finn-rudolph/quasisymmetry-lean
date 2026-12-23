module

public import QS.Proofs.AngularHOneInterpret
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Working to two different precisions at x=1. The error ideal used
for Lie differentiation specializes into both fibre ideals. -/

@[expose] public section

namespace QS.AngularHOne.Frame

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (p : Frame A) (χ : A →ₐ[ℂ] ℂ) (r : Profile) (W : A)

def X := Ideal.span {p.x-1}
def C := Ideal.span {p.c}
def J : Ideal A := Ideal.span {p.c,p.y,p.t-1,5*p.a+1,5*p.b-9,25*p.s+102}
def fibre := p.X ⊔ p.J
def first := p.X ⊔ (p.C ⊔ RingHom.ker χ*p.J)
def second := p.X ⊔ (p.J*p.C ⊔ RingHom.ker χ*(p.J*p.J))

structure Point : Prop where
  x : χ p.x = 1
  t : χ p.t = 1
  a : χ p.a = -1/5
  b : χ p.b = 9/5
  s : χ p.s = -102/25
  y : χ p.y = 0
  c : χ p.c = 0
  l : χ p.l = 0

theorem cj : p.c ∈ p.J := Ideal.subset_span (by simp)
theorem yj : p.y ∈ p.J := Ideal.subset_span (by simp)
theorem C_le : p.C ≤ p.J := by rw [C,Ideal.span_singleton_le_iff_mem]; exact p.cj

theorem tilt_le : p.tilt ≤ p.fibre := by
  let π := Ideal.Quotient.mkₐ ℂ p.fibre
  have hj : ∀ a ∈ p.J, π a = 0 :=
    fun _ e => Ideal.Quotient.eq_zero_iff_mem.mpr ((show p.J ≤ p.fibre from le_sup_right) e)
  have he : π (p.x-1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((show p.X ≤ p.fibre from le_sup_left)
      (Ideal.subset_span (by simp)))
  have ha := hj (5*p.a+1) (Ideal.subset_span (by simp))
  have hb := hj (5*p.b-9) (Ideal.subset_span (by simp))
  have hs := hj (25*p.s+102) (Ideal.subset_span (by simp))
  simp only [map_sub,map_one,sub_eq_zero] at he
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat] at ha hb hs
  apply Ideal.span_le.mpr
  intro u hu
  apply (show π u = 0 → _ from Ideal.Quotient.eq_zero_iff_mem.mp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hj _ p.cj
  · exact hj _ p.yj
  · exact hj _ (Ideal.subset_span (by simp))
  · simp only [map_add,map_mul,map_ofNat,he]
    linear_combination ha
  · simp only [map_sub,map_add,map_ofNat]
    apply (isUnit_iff_ne_zero.mpr (by norm_num : (5:ℂ) ≠ 0) |>.map (algebraMap ℂ (A ⧸ p.fibre))).mul_right_inj.mp
    rw [map_ofNat]
    linear_combination hb-ha
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat]
  apply (isUnit_iff_ne_zero.mpr (by norm_num : (25:ℂ) ≠ 0) |>.map (algebraMap ℂ (A ⧸ p.fibre))).mul_right_inj.mp
  rw [map_ofNat]
  linear_combination hs+10*hb+(10*π p.a-12)*ha

theorem small_le : p.small ≤ p.J := by
  apply Ideal.span_le.mpr
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl
  · exact p.cj
  · exact p.J.mul_mem_left _ p.yj
  exact p.J.mul_mem_left _ p.yj

theorem first_le : p.first χ ≤ p.fibre :=
  sup_le le_sup_left ((sup_le p.C_le Ideal.mul_le_right).trans le_sup_right)

variable {p χ}

theorem Point.fibre_le (g : p.Point χ) : p.fibre ≤ RingHom.ker χ := by
  apply sup_le
  · rw [X,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    rw [map_sub,g.x,map_one,sub_self]
  apply Ideal.span_le.mpr
  intro a ha
  change χ a = 0
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [map_ofNat,g.c,g.y,g.t,g.a,g.b,g.s]

theorem Point.sq (g : p.Point χ) : p.fibre*p.fibre ≤ p.first χ := by
  refine (mul_le_mul_left g.fibre_le p.fibre).trans ?_
  unfold fibre
  rw [Ideal.mul_sup]
  exact sup_le (Ideal.mul_le_right.trans le_sup_left) (le_sup_right.trans le_sup_right)

theorem Point.small_first (g : p.Point χ) : p.small ≤ p.first χ := by
  apply Ideal.span_le.mpr
  intro u hu
  have hc : p.C ≤ p.first χ := le_sup_left.trans le_sup_right
  have hm : RingHom.ker χ*p.J ≤ p.first χ := le_sup_right.trans le_sup_right
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl
  · exact hc (Ideal.subset_span (by simp))
  · exact hm (Ideal.mul_mem_mul (show p.l ∈ RingHom.ker χ from g.l) p.yj)
  exact hm (Ideal.mul_mem_mul (show p.y ∈ RingHom.ker χ from g.y) p.yj)

theorem first_mul (p : Frame A) (χ : A →ₐ[ℂ] ℂ) :
    p.first χ*p.fibre ≤ p.second χ := by
  unfold fibre first second
  rw [Ideal.mul_sup]
  refine sup_le (Ideal.mul_le_right.trans le_sup_left) ?_
  rw [Ideal.sup_mul,Ideal.sup_mul,mul_comm p.C p.J,mul_assoc (RingHom.ker χ)]
  exact sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right

def deviations (p : Frame A) (r : Profile) (W : A) : Fin 8 → A :=
  ![p.a-algebraMap ℂ A (-1/5)-algebraMap ℂ A (26*r.d/285-353/1520)*p.y,
    p.b-algebraMap ℂ A (9/5)-algebraMap ℂ A (1497*r.d/1520+3213/6080)*p.y,
    p.s-algebraMap ℂ A (-102/25)-algebraMap ℂ A (-28993*r.d/11400-28649/15200)*p.y,
    p.t-1-algebraMap ℂ A (25*r.d/304+225/1216)*p.y,W,p.z r,p.h r,p.k r]

theorem Point.high (g : p.Point χ) (i : Fin 8) (hi : 5 ≤ i.val) :
    p.deviations r W i ∈ p.first χ := by
  fin_cases i
  all_goals try contradiction
  · exact (p.first χ).mul_mem_left _ ((p.first χ).mul_mem_left _ (g.small_first p.small_c))
  · exact (p.first χ).mul_mem_left _ (g.small_first p.small_c)
  exact (p.first χ).mul_mem_left _ (g.small_first p.small_l)

theorem Point.dev_fibre (g : p.Point χ) (hw : W ∈ p.tilt) (i : Fin 8) :
    p.deviations r W i ∈ p.fibre := by
  by_cases hi : 5 ≤ i.val
  · exact p.first_le χ (g.high r W i hi)
  have hj : p.J ≤ p.fibre := le_sup_right
  have hy (a : A) := p.J.mul_mem_left a p.yj
  have cut {x : A} (a : A) (hx : x ∈ p.J) : x-a*p.y ∈ p.fibre := hj (p.J.sub_mem hx (hy a))
  have scale {x b : A} (z : ℂ) (hz : z ≠ 0) (e : algebraMap ℂ A z*x = b) (hb : b ∈ p.J) :
      x ∈ p.J := by
    have hh := p.J.mul_mem_left (algebraMap ℂ A z⁻¹) hb
    rwa [← e,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at hh
  fin_cases i
  · apply cut
    apply scale 5 (b := 5*p.a+1) (by norm_num) _ (Ideal.subset_span (by simp))
    rw [mul_sub,← map_mul,show (5:ℂ)*(-1/5) = -1 by norm_num,map_neg,map_one,map_ofNat]; ring
  · apply cut
    apply scale 5 (b := 5*p.b-9) (by norm_num) _ (Ideal.subset_span (by simp))
    rw [mul_sub,← map_mul,show (5:ℂ)*(9/5) = 9 by norm_num,map_ofNat,map_ofNat]
  · apply cut
    apply scale 25 (b := 25*p.s+102) (by norm_num) _ (Ideal.subset_span (by simp))
    rw [mul_sub,← map_mul,show (25:ℂ)*(-102/25) = -102 by norm_num,map_neg,map_ofNat,map_ofNat]; ring
  · exact cut _ (Ideal.subset_span (by simp))
  · exact p.tilt_le hw
  all_goals contradiction

end
end QS.AngularHOne.Frame
