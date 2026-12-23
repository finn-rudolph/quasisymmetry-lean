module

public import QS.Lib.ClockMixedJetMatch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The current I = n I₄ occurs at order two only in M and
there with coefficient -48. Thus M/12 has pivot -4. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

open RowLift

namespace Current

def loss : List ℕ → ℕ
  | [] => 0
  | i :: l => if i = 5 ∨ i = 39 then loss l + 1 else loss l

def low (a : Term) := a.2.contains 36 && Nat.blt (loss a.2) 3

theorem q : (codes 2 jet_Q2_0).filter low = [] := by decide +kernel
theorem c : (codes 3 jet_C_0).filter low = [] := by decide +kernel
theorem m : (codes 2 jet_M_0).filter low = [(-48,[2,36,39,39])] := by decide +kernel

variable {e : Input} {r : State} (st : Start e r)

include st in
theorem bound (I : ℂ) (l : List ℕ) :
    X^(loss l) ∣ (l.map (r.slot e I)).prod := by
  induction l with
  | nil => simp [loss]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,loss]
    split
    next hi =>
      rw [pow_succ']
      refine mul_dvd_mul ?_ ih
      rcases hi with rfl|rfl
      · change X ∣ r.P-r.x
        apply Polynomial.X_dvd_iff.mpr
        rw [Polynomial.coeff_sub,st.P.1,st.x.1,sub_self]
      exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right ih _

include st in
theorem isolate (I : ℂ) (l : List Term) :
    Agree 3 (readRow (r.slot e I) l)
      (readRow (r.slot e 0) l + readRow (r.slot e I) (l.filter low)) := by
  induction l with
  | nil => simp [readRow,Agree]
  | cons a l ih =>
    let val (J : ℂ) := (a.1 : Polynomial ℂ)*(a.2.map (r.slot e J)).prod
    change Agree 3 (val I + readRow _ l)
      ((val 0 + readRow _ l) + readRow _ ((a::l).filter low))
    by_cases h : 36 ∈ a.2
    · have h0 : val 0 = 0 := by
        have hv : r.slot e 0 36 = 0 := by change C (0:ℂ) = 0; exact map_zero _
        exact mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨36,h,hv⟩))
      rw [h0,zero_add,List.filter_cons]
      by_cases hl : loss a.2 < 3
      · rw [ite_eq_left (show low a = true by simp [low,h,hl])]
        change Agree 3 _ (_ + (val I+readRow _ _))
        rw [add_left_comm (readRow _ l)]
        exact (Agree.refl _ _).add ih
      · rw [ite_eq_right (show ¬ low a = true by simp [low,hl])]
        have hd : X^3 ∣ val I := dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow _ (le_of_not_gt hl)) (bound st I a.2)) _
        simpa only [zero_add] using (Agree.zero hd).add ih
    · have hv : val I = val 0 := by
        unfold val
        congr 2
        apply List.map_congr_left
        intro i hi
        have hn : i ≠ 36 := fun h' => h (h' ▸ hi)
        simp only [State.slot,hn,↓reduceIte]
      rw [List.filter_cons,ite_eq_right (show ¬ low a = true by simp [low,h]),hv,add_assoc]
      exact (Agree.refl _ _).add ih

include st in
theorem second (I : ℂ) :
    Agree 3 (r.quad e I) (r.quad e 0) ∧ Agree 3 (r.cub e I) (r.cub e 0) ∧
    (r.mix e I).coeff 2 = (r.mix e 0).coeff 2 - 48*I := by
  have hq := isolate st I (codes 2 jet_Q2_0)
  have hc := isolate st I (codes 3 jet_C_0)
  have hm := isolate st I (codes 2 jet_M_0)
  have hn : readRow (r.slot e I) [] = 0 := rfl
  rw [q,hn,add_zero] at hq
  rw [c,hn,add_zero] at hc
  refine ⟨hq,hc,?_⟩
  rw [m] at hm
  have he : readRow (r.slot e I) [(-48,[2,36,39,39])] =
      C (-48*I)*r.z^2*X^2 := by
    change ((↑(-48:ℤ) : Polynomial ℂ)*(1*(C I*(r.h*(r.h*1))))+0) = _
    simp only [State.h,map_mul,map_neg,map_ofNat,Int.cast_neg,Int.cast_ofNat]
    ring
  rw [he] at hm
  rw [State.mix,State.mix,hm.at_lt (by decide : 2 < 3),Polynomial.coeff_add,
    Polynomial.coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,Polynomial.coeff_C_mul]
  have hz : (r.z^2).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,← Polynomial.coeff_zero_eq_eval_zero,st.z.1,one_pow]
  rw [hz]
  ring

end Current

end
end QS.ClockCurve.Curve.Mixed.Jet
