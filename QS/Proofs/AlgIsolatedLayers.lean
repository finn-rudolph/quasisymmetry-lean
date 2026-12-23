module

public import QS.Lib.AlgIsolatedOrbit
public import QS.Proofs.AlgIsolatedChecks
import Mathlib.Tactic.Ring

/-! Read the two ordinary layers in the spin filtration. A factor
in slot 43 (the reciprocal norm, divided by 24) already contains c².
The remaining terms are controlled by their ordinary weight. -/

@[expose] public section

namespace QS.Spin.Particular

open ActiveClock IndependentClock IndependentClock.Shell
  IndependentClock.Pole.Formula Cert Packed ActiveClock.Polar RowLift

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] {w : Chart F}
  {x y : ℕ → F} {i d k m : ℕ} {e : F} {q : Packed} {is : List ℕ} {f : Term}

private theorem monomial {p : ℕ → ℕ} (v : ∀ i, Form w (p i) (y i)) (s : Finset ℕ) :
    Form w (∑ i ∈ s, p i*digit m i) (∏ i ∈ s, y i ^ digit m i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact .one
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj]
    exact ((v j).pow _).mul ih

private theorem mono0 (v : ∀ i, Form w 0 (y i)) (m : ℕ) : Form w 0 (mono y m) := by
  rw [mono_eq_prod y (le_refl m)]
  simpa only [zero_mul,Finset.sum_const_zero] using
    monomial (m := m) (p := fun _ => 0) v (Finset.range m)

private theorem coeff (w : Chart F) (a : ℤ) : Form w 0 (a:F) := by
  simpa only [map_intCast] using Form.real (w := w) (a:ℝ)

theorem val0 (v : ∀ i, Form w 0 (y i)) (q : Packed) : Form w 0 (val y q) := by
  unfold val
  induction q.terms with
  | nil => rw [eval_nil]; exact .zero
  | cons s l ih => rw [eval_cons]; exact ((coeff _ _).mul (mono0 v _)).add ih

omit [Algebra ℝ F] in
private theorem scaled (h : ∀ j ∈ is, y j = point e x j)
    (u : uses q is = true) {s} (hs : s ∈ q.terms) :
    e^(wt s.2)*mono x s.2 = mono y s.2 := by
  rw [mono_eq_prod _ (le_max_right 49 s.2), mono_eq_prod _ (le_max_right 49 s.2),
    ← sum_order s.2 (le_max_left 49 s.2)]
  simp only [← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_mul_distrib,← mul_pow]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : digit s.2 i = 0
  · rw [hi,pow_zero,pow_zero]
  exact congrArg (· ^ digit s.2 i) (h i (suppOk_spec u i (term_support hs hi))).symm

structure Regular (w : Chart F) (e : F) (y : ℕ → F) : Prop where
  ec : Form w 0 e
  mem : ∀ j, Form w 0 (y j)
  guard : ∃ t, Form w 0 t ∧ y 43 = e^2*t

namespace Regular

variable (b : Regular w e y)
include b

private theorem term (s : ℤ × ℕ) (h : wt s.2 ≤ d+1)
    (r : e^(wt s.2)*mono x s.2 = mono y s.2) :
    ∃ t, Form w 0 t ∧ e^(d+1)*((s.1:F)*mono x s.2) =
      (if Nat.beq (wt s.2) (d+1) && Nat.beq (digit s.2 43) 0 then (s.1:F)*mono y s.2 else 0)
      + e*(if Nat.beq (wt s.2) d && Nat.beq (digit s.2 43) 0 then (s.1:F)*mono y s.2 else 0)
      + e^2*t := by
  have ee : e^(d+1)*((s.1:F)*mono x s.2) =
      (s.1:F)*e^(d+1-wt s.2)*mono y s.2 := by
    rw [← r,mul_assoc,← mul_assoc (e^_) (e^_),← pow_add,Nat.sub_add_cancel h,mul_left_comm]
  rw [ee]
  by_cases hz : digit s.2 43 = 0
  · simp only [hz,Nat.beq_refl,Bool.and_true,Nat.beq_eq]
    rcases h.eq_or_lt with hl|hl
    · exact ⟨0,.zero,by simp [hl]⟩
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with ht|ht
    · exact ⟨0,.zero,by simp [ht]; ring⟩
    refine ⟨(s.1:F)*e^(d+1-wt s.2-2)*mono y s.2,
      (((coeff _ _).mul (b.ec.pow _)).mul (mono0 b.mem _)).mono (Nat.zero_le _),?_⟩
    rw [ite_eq_right hl.ne,ite_eq_right ht.ne,show d+1-wt s.2 = 2+(d+1-wt s.2-2) by omega,pow_add,show 2+(d+1-wt s.2-2)-2 = d+1-wt s.2-2 by omega]
    ring
  simp only [Bool.and_eq_true,Nat.beq_eq,hz,and_false,↓reduceIte]
  obtain ⟨u,hu,gu⟩ := b.guard
  refine ⟨(s.1:F)*e^(d+1-wt s.2)*u*mono y (s.2-256^43),
    ((((coeff _ _).mul (b.ec.pow _)).mul hu).mul (mono0 b.mem _)).mono (Nat.zero_le _),?_⟩
  rw [mono_sub_unit y hz,gu]; ring

theorem layers (h : ∀ j ∈ is, y j = point e x j)
    (g : 24*x 43*(x 5^2+x 12^2) = 1) (a : Verified q k (d+1) is f) :
    ∃ t, Form w 0 t ∧ 24^k*(e^(d+1)*val x q) =
      val y (leading (lower q k) (d+1))+e*val y (leading (lower q k) d)+e^2*t := by
  obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp a.test
  have z (s) (hs : s ∈ (lower q k).terms) :=
    b.term s (Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp l s hs)).1)
      (scaled h u hs)
  rw [mul_left_comm,← lower_val g q k a.ok]
  unfold leading raw val
  clear l u
  generalize (lower q k).terms = p at *
  induction p with
  | nil => exact ⟨0,.zero,by simp⟩
  | cons s p ih =>
    obtain ⟨t,ht,et⟩ := z s List.mem_cons_self
    obtain ⟨v,hv,ev⟩ := ih (fun a ha => z a (List.mem_cons_of_mem _ ha))
    refine ⟨t+v,ht.add hv,?_⟩
    rw [eval_cons,mul_add,et,ev,List.filter_cons,List.filter_cons]
    split_ifs <;> simp only [eval_cons] <;> ring

end Regular

omit [Algebra ℝ F] in
theorem top (a : Verified q k d is f) (y : ℕ → F) :
    val y (leading (lower q k) d) = value y f :=
  (check_eq y a.check).trans (sound y f (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp a.check).1).2)

def degree (i j : ℕ) :=
  (if j = 4 then 1 else 0) + (if j = 5 then 1 else 0) + (if j = 40 then 1 else 0) +
  i*((if j = 41 then 1 else 0)+(if j = 42 then 1 else 0)+(if j = 44 then 1 else 0)+
    (if j = 45 then 1 else 0)+(if j = 46 then 1 else 0))

private theorem sum_degree (i m n : ℕ) (h : 49 ≤ n) :
    (∑ j ∈ Finset.range n, degree i j * digit m j) = linearDegree m + i*otherDegree m := by
  simp only [degree,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_range]
  simp (disch := omega) only [ite_eq_left,linearDegree,otherDegree]

theorem keep (v : ∀ j, Form w (degree i j) (y j)) (ht : y 12 = 1)
    (h : checks (cut q d) f = true)
    (p : ∀ l b : ℕ, d ≤ l+2*b → k ≤ l+i*b) :
    Form w k (val y q - value y f) := by
  have h₁ : Gives y (const 1) (y 12) := by rw [ht]; simpa using num y 1
  have e := check_eq y (show check ((cut q d).subst 12 (const 1)) (pack f) = true from h)
  simp only [checks,check,Bool.and_eq_true] at h
  rw [subst_val (cut q d) h₁ h.1.1,sound y f h.1.2] at e
  rw [← e]
  unfold cut raw val
  induction q.terms with
  | nil => simp only [List.filter_nil,eval_nil,sub_self]; exact Form.zero
  | cons s l ih =>
    rw [eval_cons,List.filter_cons]
    split
    · rw [eval_cons,add_sub_add_left_eq_sub]; exact ih
    next ht =>
      rw [add_sub_assoc]
      apply Form.add _ ih
      have m := monomial (m := s.2) v (Finset.range (max 49 s.2))
      rw [sum_degree _ _ _ (le_max_left _ _),← mono_eq_prod _ (le_max_right 49 s.2)] at m
      have l : d ≤ linearDegree s.2 + 2*otherDegree s.2 :=
        le_of_not_gt (fun e => ht (Nat.blt_eq.mpr e))
      exact ((coeff _ _).mul m).mono (by rw [Nat.zero_add]; exact p _ _ l)

end
end QS.Spin.Particular
