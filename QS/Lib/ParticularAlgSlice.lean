module

public import QS.Lib.ParticularAlgFreeRates
public import QS.Lib.ParticularAlgRealize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  (r : Forced k n x p T i b pp d f H)


namespace Free

variable (v : Free k x p V) (hs : Sign j) (ht : Near V.valuation (T*p⁻¹) (-j))

include r v hs ht

theorem realize :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (q : Collapse (sectionRing k x p T j) V (relative p) R)
      (K U G J B Y : R), Point k n x p T j q K U G J B Y := by
  have hp := v.toPole.x_ne
  obtain ⟨R,_,_,q,hc⟩ := collapse (laws (relative p)) (stable r hp hs) (bound v hs ht)
    cIn (by simpa only [sub_zero] using v.toPole.inverse.diff) ⟨_,neg_mem (wMem r hp),by
      rw [Dc (p := p)]
      ring⟩
  have hu := (q.read xIn).mul hc
  rw [mul_zero] at hu
  have hj := q.read (baseIn (hs.fixed.mem k))
  have hg := q.read (baseIn r.hG)
  have hT := q.read tIn
  have hi := q.read iIn
  have he := (hg.mul (hc.pow 2)).mul hi
  have hd : T*p⁻¹-j ≠ 0 := by
    intro h
    have := den v hs ht
    rw [h,map_zero] at this
    exact not_le_of_gt zero_lt_one this
  have hsq : norm p T * p⁻¹^2 * (T*p⁻¹-j)⁻¹ = T*p⁻¹+j := by
    rw [← div_eq_mul_inv,div_eq_iff hd]
    unfold Tilt.norm
    field_simp
    linear_combination p^2*hs.sq
  rw [hsq,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at he
  have ha := eq_neg_of_add_eq_zero_left ((hT.add hj).unique he)
  have hb : rotation p T j ∈ sectionRing k x p T j := by
    rw [show rotation p T j = -j*(beta p T*p⁻¹) by
      unfold rotation beta spin D
      ring]
    exact mul_mem (neg_mem hj.mem) (bmem r hp)
  refine ⟨R,_,_,q,_,_,_,_,_,_,fun _ h => baseIn h, hs, hp,
    q.read (baseIn (self_mem k)),q.read (baseIn (inv_mem (self_mem k))),
    hg,hj,q.read (baseIn (div_mem (pow_mem (self_mem k) 2)
      (mul_mem (ofNat_mem _ 4) r.hG))),q.read hb,hc,hu,?_,baseIn r.hm⟩
  rw [← ha]
  exact hT

open Cert Symbols Rows


theorem contact {c : ℕ → ℂ}
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) :
    ∃ a ∈ alg k, Near V.valuation (spin p T*p⁻¹) a := by
  obtain ⟨R,_,_,q,K,U,G,J,B,Y,o⟩ := realize r v hs ht
  obtain ⟨sheet⟩ := cut o r hC hM
  obtain ⟨e,he,_,hr⟩ := sheet.choice
  have h' := ((hs.fixed.near v.toPole).mul (v.toPole.base r.hG)).mul hr
  have h₁ : j*norm p T*rotation p T j = spin p T*p⁻¹ := by
    unfold rotation
    rw [← mul_div_assoc,div_eq_iff r.hg]
    linear_combination (-norm p T*(spin p T*p⁻¹))*hs.sq
  rw [h₁] at h'
  exact ⟨_,mul_mem (mul_mem (hs.fixed.mem k) r.hG) (add_mem (ofNat_mem _ 2)
    (div_mem (mul_mem (he.mem k) (pow_mem (self_mem k) 2)) r.hG)),h'⟩

end Free

end

end QS.ParticularAlg.Signed
