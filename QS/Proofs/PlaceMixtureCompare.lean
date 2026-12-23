module

public import QS.Proofs.PlaceMixtureSecond
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Uniqueness of the second jet from the norm and mixed-term identities. This is a comparison
of scalar equations. The two places need not agree on either sign. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Second
open scoped LaurentSeries WithZero

noncomputable section

structure Laws (e : ℕ → ℂ) (r G X p u μ β A B W : ℂ) : Prop where
  G₀ : -(1+r)^2*e 2^2 + G^2/e 2^2*(2*W+u^2) = slopeG G X u * offset (e 2) G X A + μ
  E₀ : -G*(B+(1+r)*A+X*p-u) = slopeE (e 2) r X p * offset (e 2) G X A + β
  ric : (2*r+2)*A+X*p-2*u = 0
  full : r = -1 → X = 2 ∧ u = p ∧
    total e = 3/2+7*G/2-(G+1/2)*p ∧ (2*G+1)*((2*G-1)*p-G+1) = 0 ∧ Couple e G p A B W

variable {e f : ℕ → ℂ} {r G X p u μ β A B W A' B' W' : ℂ}

theorem Laws.uniform (l : Laws e r G X p u μ β A B W)
    (he : ∀ i, i < 39 → f i = e i) : Laws f r G X p u μ β A B W := by
  refine ⟨by rw [he 2 (by decide)]; exact l.G₀,by rw [he 2 (by decide)]; exact l.E₀,l.ric,?_⟩
  intro hr
  obtain ⟨hx,hu,hd,hp,hc⟩ := l.full hr
  refine ⟨hx,hu,?_,hp,hc.uniform he⟩
  simpa only [total,he 25 (by decide),he 37 (by decide)] using hd

theorem Couple.pivot (l : Couple e G p A B W) (m : Couple e G p A' B' W')
    (hg : G ≠ 0) (hd : total e = 3/2+7*G/2-(G+1/2)*p)
    (hp : (2*G+1)*((2*G-1)*p-G+1) = 0)
    (hb : B - B' = (p-1)*(A-A')/2) (hw : W - W' = p*(A-A')/2) :
    A = A' := by
  have q := l.q
  have q' := m.q
  have c := l.c
  have c' := m.c
  rw [hd] at q q' c c'
  by_contra he
  have hh := mul_ne_zero hg (sub_ne_zero.mpr he)
  have he₁ : 4*p-9 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hg hh)
    linear_combination 2*q - 2*q' - 2*G*(4*G+1)*hb - 4*G^2*hw
  have he₂ : 54*G*p+5*p-88*G-7 = 0 := by
    apply mul_left_cancel₀ hh
    linear_combination 2*c - 2*c' - 2*G*(42*G+9)*hb - 2*G*(24*G+2)*hw
  have hP : p = 9/4 := by linear_combination he₁/4
  rw [hP] at he₂ hp
  have hG : G = -17/134 := by linear_combination 2*he₂/67
  rw [hG] at hp
  norm_num at hp

theorem Laws.unique (l : Laws e r G X p u μ β A B W) (m : Laws e r G X p u μ β A' B' W')
    (hg : G ≠ 0) (hn : e 2 ≠ 0) : A = A' ∧ B = B' ∧ W = W' := by
  have hG := l.G₀
  have hG' := m.G₀
  have hE := l.E₀
  have hE' := m.E₀
  have ha : A = A' := by
    by_cases hr : r = -1
    · obtain ⟨hx,hu,hd,hp,hc⟩ := l.full hr
      have hc' := (m.full hr).2.2.2.2
      subst r X u
      apply Couple.pivot hc hc' hg hd hp
      · unfold slopeE offset at hE hE'
        field_simp at hE hE'
        apply mul_left_cancel₀ hg
        linear_combination (-hE+hE')/2
      unfold slopeG offset at hG hG'
      field_simp at hG hG'
      apply mul_left_cancel₀ (pow_ne_zero 2 hg)
      linear_combination (hG-hG')/2
    apply mul_left_cancel₀ (show 2*r+2 ≠ 0 from fun h => hr (by linear_combination h/2))
    linear_combination l.ric-m.ric
  subst A'
  exact ⟨rfl,by
    apply mul_left_cancel₀ hg
    linear_combination hE'-hE,by
    apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 hg) (pow_ne_zero 2 hn))
    linear_combination (hG-hG')/2⟩

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x y Y : F} {h : Curve F k} {j t : ℂ} {b : Case}

theorem Common.full_law (l : Common h v x y Y e j t .full) :
    let V := Case.full.p₁ (t^2) e
    total e = 3/2+7*t^2/2-(t^2+1/2)*V ∧ (2*t^2+1)*((2*t^2-1)*V-t^2+1) = 0 := by
  intro V
  have hd := l.dval
  have he := l.unit_d rfl
  have hV : (2*t^2+1)*V = 2*coef e + 19*t^2+1 := by
    simp only [V,Case.p₁]
    split
    · rename_i h
      rw [h,zero_mul]
      have ht : t^2 = -1/2 := by linear_combination h/2
      rw [ht] at he ⊢
      linear_combination he
    rename_i h
    exact mul_div_cancel₀ _ h
  constructor
  · unfold total
    linear_combination hd+hV/2
  linear_combination (2*t^2-1)*hV+2*he

theorem Common.ric (l : Common h v x y Y e j t b)
    (m : Jets v k x y Y j t (e 2) b.speed X p u A B W) :
    (2*b.speed+2)*A+X*p-2*u = 0 := by
  have fr := (squareStep l.rows.place l.rows.nz l.rows.sz).two h
  have hz : Rep v k⁻¹ 0 (k⁻¹^2) k⁻¹ ⟨0,1,0,0⟩ := by simpa [Rep,vec] using fr.fp
  have hN := fr.const (e 2)
  have hz₂ := Rep.mul fr hz hz
  have hE := Rep.mul fr (Rep.mul fr (fr.const (-1)) m.speed) (Rep.euler fr m.tilt)
  have hv := (Rep.mul fr m.tilt m.tilt).add ((Rep.mul fr (Rep.mul fr hN hN)
    ((fr.const 1).add (Rep.mul fr (fr.const (-1)) (Rep.mul fr hz₂ hz₂)))).add
    (Rep.mul fr (Rep.mul fr (fr.const 2) hN) (Rep.mul fr hz m.spin)))
  have hh := hE.add (Rep.mul fr (fr.const (-1)) hv)
  rw [map_neg,map_one,neg_one_mul,l.equation] at hh
  have hu := hh.last fr (by
    simp only [map_ofNat,map_one,neg_one_mul]
    convert fr.fp using 1
    convert map_zero v using 2
    ring)
  norm_num [Four.plus,Four.scalar,Four.times,Four.eul] at hu
  have hn := l.rows.motion.nn
  field_simp at hu
  ring_nf at hu
  rw [l.hj] at hu
  apply mul_left_cancel₀ (pow_ne_zero 2 l.ht)
  linear_combination hu

end
end QS.PressurePlace.LiftJet.Spin
