module

public import QS.Lib.ParticularAlgReadout
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Speed Tilt LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H : Germ} {V : ValuationSubring Germ}

variable {R : Type} [CommRing R] [Algebra ℂ R] {j : Germ}
  (r : Forced k n x p T i b pp d f H)

variable {q : Collapse (localRing k x p T) V (relative x) R}
  (hc : Image q x⁻¹ 0)

open Symbols Rows Cert
variable {P T₀ Z N W₀ : R} (hp : Image q p P) (ht : Image q T T₀)
  (hz : Image q (k^2/4) Z) (hn : Image q n N)

theorem square_sign {y : Germ} (hy : Image q y W₀) (hw : W₀^2 = -1) :
    ∃ j, Sign j ∧ Near V.valuation y j := by
  obtain ⟨j,hj,hj'⟩ := signs
  have h := ((hy.pow 2).add (Image.one q)).small (by rw [hw,neg_add_cancel])
  rw [show y^2+1 = (y-j)*(y- -j) by linear_combination hj.sq, map_mul] at h
  by_cases hl : V.valuation (y-j) < 1
  · exact ⟨j,hj,hy.bound,hl⟩
  exact ⟨-j,hj',hy.bound,lt_of_le_of_lt (le_mul_of_one_le_left zero_le (le_of_not_gt hl)) h⟩

theorem fixed_inv {a : Germ} (ha : Fixed a) : Fixed a⁻¹ := by
  rw [Fixed,Derivation.leibniz_inv,show relative 1 a = 0 from ha,smul_zero]

theorem solve_line {a e w : Germ} (v : Pole k x V) (hh : Sign j)
    (ha : Fixed a) (he : Fixed e) (hne : n ≠ 0) (hf : Fixed n)
    (hw : Near V.valuation w j) (hb : V.valuation p ≤ 1) (hb' : V.valuation T ≤ 1)
    (hl : Near V.valuation (a*p+e*T+2*n*(k^2/4)*e) (n*j))
    (ht : Near V.valuation (a+w*e) (4*n*e*(p+w*T))) :
    ∃ F, Fixed F ∧ Near V.valuation (p+j*T) F := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  by_cases h₀ : e = 0
  · rw [h₀, mul_zero,add_zero,mul_zero,zero_mul] at ht
    have ha₀ := v.eq (ha.mem _) (zero_mem _) ht
    rw [ha₀,h₀,zero_mul,zero_mul,mul_zero,zero_add,zero_add] at hl
    exact absurd (v.eq (zero_mem _) ((hf.mul hh.fixed).mem _) hl).symm (mul_ne_zero hne hh.ne)
  have hc : 4*n*e ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hne) h₀
  have hc' := ((fixed_num 4).mul hf).mul he
  have h₁ := (ha.near v).add (hw.mul (he.near v))
  have h₂ := (hc'.near v).mul ((Near.refl hb).add (hw.mul (Near.refl hb')))
  have h₃ := ((fixed_inv hc').near v).mul (h₂.symm.trans (ht.symm.trans h₁))
  rw [inv_mul_cancel_left₀ hc] at h₃
  exact ⟨_,(fixed_inv hc').mul (ha.add (hh.fixed.mul he)),h₃⟩

include r hc hp ht hz hn in
theorem horizon_of_turn {a e : Germ} {A B : R}
    (v : Pole k x V) (ha : Image q a A) (he : Image q e B)
    (fa : Fixed a) (fe : Fixed e) (hw : Image q (turn k n p T x) W₀)
    (hr : Image q (torque k n p T*x⁻¹) (N*W₀))
    (hl : Image q (a*p+e*T+2*n*(k^2/4)*e) (N*W₀))
    (hu : U q.δ P T₀ = Z) (hj : J q.δ P T₀ ^ 2 = -Z^2) :
    ∃ j F, Horizon k n p T x j F V := by
  have hG := (hp.pow 2).add (ht.pow 2)
  have hg := hG.unit r.hg (baseIn (inv_mem r.hG))
  have hJ := turn_J r hp ht hz hw
  have hZ := Zunit r hz
  have hsq : W₀^2 = -1 := by
    rw [hJ,mul_pow] at hj
    apply (hZ.pow 2).mul_left_cancel
    rw [hj,mul_neg_one]
  have hline := hl.unique (((ha.mul hp).add (he.mul ht)).add
    ((((Image.num q 2).mul hn).mul hz).mul he))
  have h := spiral q.δ hg hZ (Zrate r hc hz v.x_ne) (fixed_read ha fa)
    (fixed_read he fe) (fixed_read hn r.rn.fixed) hline hsq rfl hu hJ
  have h₁ := (ha.add (hw.mul he)).near ((((Image.num q 4).mul hn).mul he).mul
    (hp.add (hw.mul ht))) h
  obtain ⟨j,hj,hnear⟩ := square_sign hw hsq
  have h₂ := (hn.mul hw)
  have h₃ := (r.rn.fixed.near v).mul hnear
  obtain ⟨F,hf,h₄⟩ := solve_line v hj fa fe r.hn r.rn.fixed hnear hp.bound ht.bound
    ((hl.near h₂ rfl).trans h₃) h₁
  refine ⟨j,F,hj,hf,hp.bound,ht.bound,h₄,?_⟩
  rw [mul_comm j n]
  exact (hr.near h₂ rfl).trans h₃

include r in
theorem endpoint (v : Pole k x V) (hb : V.valuation p ≤ 1)
    (ha : IsAlgebraic (fiberBase k x p) x) (hH : H ≠ 0) {c : ℕ → ℂ}
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) :
    ∃ j F, Horizon k n p T x j F V := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hd := profile_three r v hb ha
  obtain ⟨R,_,_,q,hc⟩ := specialize_local (y := x) r cIn
    (by rw [mul_inv_cancel₀ v.x_ne]; exact one_mem _)
    (by rw [hd,sub_self,zero_mul,zero_mul]; exact zero_mem _) v hb
  have hp := q.read pIn
  have ht := q.read tIn
  have hn := q.read (baseIn r.hm)
  have hz := q.read (baseIn Zmem)
  obtain ⟨hu,hj⟩ := read_modes r hc hp ht hz hn v.x_ne hH hC hM
  obtain ⟨w,hw,hr,hl⟩ := turn_image r hc hn v.x_ne hd
  have fa := (fixed_num 4).mul (r.ri.fixed.sq.sub r.rH.fixed)
  have fe := (fixed_num 12).mul r.rb.fixed
  refine horizon_of_turn r hc hp ht hz hn v (q.read (baseIn (fa.mem k)))
    (q.read (baseIn (fe.mem k))) fa fe hw hr ?_ hu hj
  rw [show 2*n*(k^2/4)*(12*b) = 6*n*k^2*b by ring]
  exact hl

end

end QS.ParticularAlg.EndPoint
