module

public import QS.Lib.ParticularAlgPolarRates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {R : Type} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ Germ}
  {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  {q : Collapse A V (relative p) R}
variable {K U G J B S Y : R}

variable (o : Point k n x p T j q K U G J B Y)
  (r : Forced k n x p T i b pp d f H)


theorem p_factor (p : Germ) (m : ℕ) :
    relative p (p⁻¹^m) = -(m:Germ)*p⁻¹^m*(D p*p⁻¹^2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, Nat.cast_succ,
      Derivation.leibniz_inv, smul_eq_mul, relative_apply, div_eq_mul_inv]
    unfold D
    ring

theorem step {m : ℕ} {u : Germ} {a w : R}
    (hw : Marked q p 2 (D p) w) (hu : Marked q p m u a) :
    Marked q p (m+1) (D u) (q.δ a + m*w*a) := by
  have hm : Image q (m:Germ) (m:R) := by
    simpa only [map_natCast] using Image.scalar q (m:ℂ)
  have hh := (Image.diff hu).add ((hm.mul hw).mul hu)
  change Image q (relative p (u*p⁻¹^m)+m*(D p*p⁻¹^2)*(u*p⁻¹^m)) _ at hh
  rw [Derivation.leibniz,p_factor,smul_eq_mul,smul_eq_mul,relative_apply,div_eq_mul_inv] at hh
  rw [Marked]
  convert hh using 1
  unfold D
  ring

include o r

theorem pJets :
    let S := rate q.δ B Y
    Marked q p 3 (D (D p)) (second B S Y) ∧
    Marked q p 4 (D (D (D p))) (third B S Y (q.δ S)) := by
  let S := rate q.δ B Y
  have hd : q.δ B = Y*B+B^2+S := by unfold S rate; ring
  have h₂ := step (o.w r) (o.w r)
  have he : q.δ (first B Y) + (↑(2:ℕ):R)*first B Y*first B Y = second B S Y := by
    rw [first,map_sub,map_neg,o.yD r,hd,second]
    ring
  rw [he] at h₂
  refine ⟨h₂,?_⟩
  have h₃ := step (o.w r) h₂
  have h₂' : q.δ 2 = 0 := q.δ.map_natCast 2
  have h₃' : q.δ 3 = 0 := q.δ.map_natCast 3
  have he' : q.δ (second B S Y) + (↑(3:ℕ):R)*first B Y*second B S Y =
      third B S Y (q.δ S) := by
    simp only [second,first,third,pow_two,map_sub,map_add,q.δ.leibniz,smul_eq_mul,h₂',h₃',o.yD r,hd]
    ring
  rw [he'] at h₃
  exact h₃

theorem crossJets :
    let S := rate q.δ B Y
    Marked q p 2 (cross2 p T) (J*G*det2 B S Y) ∧
    Marked q p 3 (cross3 p T) (J*G*det3 B S Y (q.δ S)) := by
  let S := rate q.δ B Y
  have hd : q.δ B = Y*B+B^2+S := by unfold S rate; ring
  have h₂ := step (o.w r) (o.spin r)
  have he : q.δ (J*G*B) + (↑(1:ℕ):R)*first B Y*(J*G*B) = J*G*det2 B S Y := by
    simp only [det2,first,q.δ.leibniz,smul_eq_mul,o.imagD,o.normD r,hd]
    ring
  have hs : D (spin p T) = cross2 p T := by
    unfold spin cross2 D
    rw [map_sub,TaylorField.derivative_mul,TaylorField.derivative_mul]
    ring
  rw [he,hs] at h₂
  refine ⟨h₂,?_⟩
  have h₃ := step (o.w r) h₂
  have hh := (Image.sub h₃ (Image.mul (o.w r) h₂)).add (Image.mul (pJets o r).1 (o.spin r))
  have h₂' : q.δ 2 = 0 := q.δ.map_natCast 2
  have he' : q.δ (J*G*det2 B S Y) + (↑(2:ℕ):R)*first B Y*(J*G*det2 B S Y)
      - first B Y*(J*G*det2 B S Y) + second B S Y*(J*G*B) = J*G*det3 B S Y (q.δ S) := by
    simp only [det2,first,second,det3,map_sub,q.δ.leibniz,smul_eq_mul,h₂',o.yD r,o.normD r,
      o.imagD,hd]
    ring
  rw [he'] at hh
  rw [Marked]
  convert hh using 1
  unfold cross2 cross3 spin D
  rw [map_sub,TaylorField.derivative_mul,TaylorField.derivative_mul]
  have hp := o.pn
  norm_num
  field_simp
  ring

end

end QS.ParticularAlg.Signed
