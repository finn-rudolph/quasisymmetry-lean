module

public import QS.Proofs.AngularHOneFibre
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two nonproportional quadratic obstructions have no common
root. This gives the square itself, including when 4d+9 vanishes. -/

@[expose] public section

namespace QS.AngularHOne

noncomputable section

def Checked : Prop :=
  System.firstCheck = true ∧
  System.secondCheck (.binary 235197037281 480201974100 168096940864) = true ∧
  System.secondCheck (.binary 318167615745387 649687482039196 227240713397184) = true

private theorem distinct (d : ℂ)
    (f : 235197037281 + 480201974100*d + 168096940864*d^2 = 0)
    (g : 318167615745387 + 649687482039196*d + 227240713397184*d^2 = 0) : False := by
  have l : d = (227240713397184*235197037281-168096940864*318167615745387)/
      (168096940864*649687482039196-227240713397184*480201974100) := by
    apply (eq_div_iff (by norm_num)).mpr
    linear_combination 168096940864*g-227240713397184*f
  rw [l] at f
  norm_num at f

namespace Frame

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {r : Profile} {D : Derivation ℂ A A} {W : A} {χ : A →ₐ[ℂ] ℂ}

structure Projection (p : Frame A) (χ : A →ₐ[ℂ] ℂ) (d : ℂ) : Prop where
  a : 5*p.a+1-algebraMap ℂ A (5*(26*d/285-353/1520))*p.y ∈ p.first χ
  b : 5*p.b-9-algebraMap ℂ A (5*(1497*d/1520+3213/6080))*p.y ∈ p.first χ
  s : 25*p.s+102-algebraMap ℂ A (25*(-28993*d/11400-28649/15200))*p.y ∈ p.first χ
  t : p.t-1-algebraMap ℂ A (25*d/304+225/1216)*p.y ∈ p.first χ
  yy : p.y*p.y ∈ p.second χ

theorem projection (h : Checked) (g : p.Point χ) (m : p.Laws D r W) :
    p.Projection χ r.d := by
  have e := g.linear m h.1
  refine ⟨?_,?_,?_,e 3,?_⟩
  · have H : 5*(p.a-algebraMap ℂ A (-1/5)-algebraMap ℂ A (26*r.d/285-353/1520)*p.y)
        ∈ p.first χ := (p.first χ).mul_mem_left _ (e 0)
    rw [mul_sub,mul_sub,← map_ofNat (algebraMap ℂ A) 5,← map_mul,
      show (5:ℂ)*(-1/5) = -1 by norm_num,map_neg,map_one,sub_neg_eq_add,← mul_assoc,← map_mul,
      map_ofNat] at H
    exact H
  · have H : 5*(p.b-algebraMap ℂ A (9/5)-algebraMap ℂ A (1497*r.d/1520+3213/6080)*p.y)
        ∈ p.first χ := (p.first χ).mul_mem_left _ (e 1)
    rw [mul_sub,mul_sub,← map_ofNat (algebraMap ℂ A) 5,← map_mul,
      show (5:ℂ)*(9/5) = 9 by norm_num,map_ofNat (algebraMap ℂ A) 9,← mul_assoc,← map_mul,map_ofNat] at H
    exact H
  · have H : 25*(p.s-algebraMap ℂ A (-102/25)-algebraMap ℂ A (-28993*r.d/11400-28649/15200)*p.y)
        ∈ p.first χ := (p.first χ).mul_mem_left _ (e 2)
    rw [mul_sub,mul_sub,← map_ofNat (algebraMap ℂ A) 25,← map_mul,
      show (25:ℂ)*(-102/25) = -102 by norm_num,map_neg,map_ofNat (algebraMap ℂ A) 102,sub_neg_eq_add,← mul_assoc,← map_mul,
      map_ofNat] at H
    exact H
  have f := g.quad m h.1 h.2.1
  have k := g.quad m h.1 h.2.2
  by_contra hn
  have eq {a : ℂ} (ha : algebraMap ℂ A a*(p.y*p.y) ∈ p.second χ) : a = 0 := by
    by_contra ha'
    apply hn
    have hh := (p.second χ).mul_mem_left (algebraMap ℂ A a⁻¹) ha
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ha',map_one,one_mul] at hh
  apply distinct r.d
  · simpa only [Rat.cast_ofNat] using eq f
  simpa only [Rat.cast_ofNat] using eq k

theorem Projection.conclusion {d : ℂ} (q : p.Projection χ d) :
    let Y := Ideal.span {p.y}
    p.J ≤ p.X ⊔ ((p.C ⊔ Y) ⊔ RingHom.ker χ*p.J) ∧ Y*Y ≤ p.second χ := by
  let Y := Ideal.span {p.y}
  let I := p.X ⊔ ((p.C ⊔ Y) ⊔ RingHom.ker χ*p.J)
  have hc : p.C ≤ I := le_sup_left.trans (le_sup_left.trans le_sup_right)
  have hy : Y ≤ I := le_sup_right.trans (le_sup_left.trans le_sup_right)
  have hi : p.first χ ≤ I := sup_le le_sup_left (sup_le hc (le_sup_right.trans le_sup_right))
  have y : p.y ∈ I := hy (Ideal.subset_span (by simp))
  have v {r z : A} (hz : z-r*p.y ∈ p.first χ) : z ∈ I := by
    simpa only [sub_add_cancel] using I.add_mem (hi hz) (I.mul_mem_left r y)
  constructor
  · apply Ideal.span_le.mpr
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hc (Ideal.subset_span (by simp))
    · exact y
    · exact v q.t
    · exact v q.a
    · exact v q.b
    exact v q.s
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem]
  exact q.yy

end Frame
end
end QS.AngularHOne
