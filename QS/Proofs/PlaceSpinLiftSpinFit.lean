module

public import QS.Proofs.PlaceSpinLiftSpinIdentity
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Extend the parameters by the slots of `PlaceProjection`. All four equations then
use one and the same jet, also after linear projection. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case}

private theorem agree {c : ℕ → ℂ} (i : ℕ) (he : c i = e i) :
    jet h x p Y c i = jet h x p Y e i := by
  match i with
  | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | 2 | 3 | _+25 => exact congrArg (algebraMap ℂ F) he

private theorem equal_mono {K : Type} [CommRing K] {a b : ℕ → K} {N m : ℕ}
    (he : ∀ i, i < N → a i = b i) (hm : m < 256^N) : mono a m = mono b m := by
  unfold mono
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i < N
  · rw [he i hi]
  have h2 := hm.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
  rw [digit, Nat.div_eq_of_lt h2, Nat.zero_mod, pow_zero,pow_zero]

private theorem equal_eval {K : Type} [CommRing K] {a b : ℕ → K} {N : ℕ}
    (he : ∀ i, i < N → a i = b i)
    {A : CPoly} (hb : A.all (fun r => decide (r.2 < 256^N)) = true) :
    eval a A = eval b A := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
    rw [eval_cons,eval_cons,ih hb.2,equal_mono he hb.1]

theorem change_slots {c : ℕ → ℂ} (he : ∀ i, i < 39 → c i = e i)
    {A : CPoly} (hb : A.all (fun r => decide (r.2 < 256^39)) = true) :
    eval (jet h x p Y c) A = eval (jet h x p Y e) A :=
  equal_eval (fun i hi => agree i (he i hi)) hb

theorem extend (l : Local h v x p Y e) :
    ∃ c, Local h v x p Y c ∧ eval (jet h x p Y c) exactN = 0 ∧
      ∀ i, i < 39 → e i = c i := by
  obtain ⟨c,hn,he⟩ := l.n
  rw [change_slots he (by decide +kernel)] at hn
  refine ⟨c,⟨l.place,l.pole,?_,?_,?_,?_,?_,?_,c,hn,fun _ _ => rfl⟩,?_,he⟩
  · rw [← he 2 (by decide)]; exact l.motion
  · rw [← he 2 (by decide),← he 3 (by decide)]; exact l.inv
  · rw [← he 34 (by decide),← he 32 (by decide),← he 3 (by decide)]; exact l.slot
  · rw [← change_slots he (by decide +kernel)]; exact l.q
  · rw [← change_slots he (by decide +kernel)]; exact l.C
  · rw [← change_slots he (by decide +kernel)]; exact l.m
  · rw [exactN,eval_append,eval_negP,hn,add_neg_cancel]

theorem Coeff.fitAt {R : ℂ} {A B C : Formula} (m : Coeff h v x p Y e j t b X P U)
    (hX : A.val (args e j t R P U) = X)
    (hP : B.val (args e j t R P U) = P)
    (hU : C.val (args e j t R P U) = U) :
    Model.Fit h x p Y (side Proj.first b.r (scale A) (scale B) (scale C) (params b.r))
      (args e j t R P U) e (Proj h v k⁻¹) := by
  have l := m.data
  have hn := l.rows.motion.nn
  have hi : e 3 = (e 2)⁻¹ := eq_inv_of_mul_eq_one_right l.rows.inv
  refine ⟨l.rows.motion,Proj.action l.zero _,Proj.short l.zero,l.parameters R P U,?_,?_,?_⟩
  all_goals
    simp only [side,pow_zero,one_mul,J.atC,J.val_prod,J.val_sum,scale,
      (l.legal R P U).speed,jn,val,hX,hP,hU,Int.cast_zero,Int.cast_neg,Int.cast_one,
      neg_one_mul,← sub_eq_add_neg]
    norm_num [args,hi]
  · convert m.tilt using 2; field_simp
  · convert m.speed using 2; field_simp
  · convert m.spin using 2; field_simp

theorem Coeff.fit {A B C : Formula} (m : Coeff h v x p Y e j t b X P U)
    (hX : A.val (args e j t 1 P U) = X)
    (hP : B.val (args e j t 1 P U) = P)
    (hU : C.val (args e j t 1 P U) = U) :
    Model.Fit h x p Y (side Proj.first b.r (scale A) (scale B) (scale C) (params b.r))
      (args e j t 1 P U) e (Proj h v k⁻¹) :=
  m.fitAt hX hP hU

theorem extracted {B : Model} {a : ℕ → ℂ} (l : Local h v x p Y e)
    (hn : eval (jet h x p Y e) exactN = 0)
    (hf : Model.Fit h x p Y B a e (Proj h v k⁻¹)) (hδ : B.δ = 0) :
    (Q₁ B).val a = 0 ∧ (C₁ B).val a = 0 ∧ (M₁ B).val a = 0 ∧
    (N₁ B).val a = 0 ∧ (M₀ B).val a = 0 := by
  have hw : B.W = weight 1 0 1 := by simp [Model.W,hδ]
  simp only [Q₁,C₁,M₁,N₁,M₀,val,val_sc,
    hf.vanish (hw.symm ▸ q_bound) l.q,hf.vanish (hw.symm ▸ c_bound) l.C,
    hf.vanish (hw.symm ▸ m_bound) l.m,hf.vanish (hw.symm ▸ n_bound) hn,
    hf.vanish (hw.symm ▸ m_zero_bound) l.m,mul_zero,and_self]

end
end QS.PressurePlace.LiftJet.Spin
