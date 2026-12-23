module

public import QS.Lib.ParticularAlgChartStable
public import QS.Lib.ParticularAlgCut
public import QS.Lib.ParticularAlgVertical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  (w : Branch V k x p T j) (r : Forced k n x p T i b pp d f H)

include w r

theorem realize :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (q : Collapse (chartRing k p x T n d j) V (relative p) R)
      (K U G J B Y : R), Point k n x p T j q K U G J B Y := by
  obtain ⟨R,_,_,q,hu⟩ := collapse (laws (relative p)) (stable w r) (chartBound w r)
    uMem (by simpa only [sub_zero] using w.small.diff) (Du w r)
  have hc : Image q p⁻¹ 0 := by
    have ha := hu.mul (q.read lMem)
    rwa [zero_mul, mul_right_comm, mul_inv_cancel₀ w.pole.x_ne, one_mul] at ha
  have hj := q.read (baseMem (w.sign.fixed.mem k))
  have hg := q.read (baseMem r.hG)
  have ht := q.read tMem
  have hi := q.read iMem
  have he := (hg.mul (hc.pow 2)).mul hi
  have hd : T*p⁻¹-j ≠ 0 := by
    intro h
    have := denominator w
    rw [h,map_zero] at this
    exact not_le_of_gt zero_lt_one this
  have hs : norm p T * p⁻¹^2 * (T*p⁻¹-j)⁻¹ = T*p⁻¹+j := by
    rw [← div_eq_mul_inv,div_eq_iff hd]
    unfold Tilt.norm
    have hp := w.pn
    field_simp
    linear_combination p^2*w.sign.sq
  rw [hs,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at he
  have ha := eq_neg_of_add_eq_zero_left ((ht.add hj).unique he)
  have hb : rotation p T j ∈ chartRing k p x T n d j := by
    rw [show rotation p T j = -j*(beta p T*p⁻¹) by
      unfold rotation beta spin D
      ring]
    exact mul_mem (neg_mem hj.mem) (rotMem w r)
  refine ⟨R,_,_,q,_,_,_,_,_,_,fun _ h => baseMem h, w.sign, w.pn,
    q.read (baseMem (self_mem k)),q.read (baseMem (inv_mem (self_mem k))),
    hg,hj,q.read (baseMem (div_mem (pow_mem (self_mem k) 2)
      (mul_mem (ofNat_mem _ 4) r.hG))),q.read hb,hc,hu,?_,baseMem r.hm⟩
  rwa [← ha]

open Cert Symbols Rows

theorem joint_false {c : ℕ → ℂ} (hH : H ≠ 0)
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) : False := by
  obtain ⟨R,_,_,q,K,U,G,J,B,Y,o⟩ := realize w r
  obtain ⟨sheet⟩ := cut o r hC hM
  obtain ⟨e,h⟩ := sheet.contact w.pole w.sign w.large w.small w.polar r.hG r.hg
  exact h.contradiction r hH hC


omit w r in
theorem sign_at_pole (v : Pole k x V) (hp : 1 < V.valuation p)
    (hg : norm p T ∈ alg k) :
    ∃ j, Sign j ∧ Near V.valuation (T*p⁻¹) (-j) := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  have hc := Near.zero (show V.valuation p⁻¹ < 1 from by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hp)
  have he := (v.base hg).mul (hc.pow 2)
  rw [show norm p T*p⁻¹^2 = (T*p⁻¹)^2+1 by unfold Tilt.norm; field_simp; ring,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
  have ht : V.valuation (T*p⁻¹) ≤ 1 := by
    have hb := (he.sub (Near.refl (show V.valuation 1 ≤ 1 by simp))).le
    rw [add_sub_cancel_right,map_pow] at hb
    exact le_of_not_gt (fun h => hb.not_gt (one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0)))
  have hu := he.diff
  obtain ⟨a,ha,hb⟩ := signs
  rw [sub_zero,show (T*p⁻¹)^2+1 = (T*p⁻¹- -a)*(T*p⁻¹-a) by linear_combination ha.sq,
    map_mul] at hu
  rcases lt_or_ge (V.valuation (T*p⁻¹- -a)) 1 with h | h
  · exact ⟨a,ha,ht,h⟩
  refine ⟨-a,hb,ht,?_⟩
  rw [neg_neg]
  exact lt_of_le_of_lt (le_mul_of_one_le_left zero_le h) hu

end

end QS.ParticularAlg.Signed
