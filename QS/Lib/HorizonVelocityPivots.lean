module

public import QS.Lib.HorizonVelocityScale
import Mathlib.Tactic.Ring

/-! Compare the two scaled pivots with their homogeneous expressions,
in the original field modulo the normal ideal. -/

public section

namespace QS.IndependentClock.Horizon.Velocity.Chart

open ActiveClock Cert Shell

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K} {x : ℕ → K}
  {R : Subring K} (h : Chart D x R)

include h

/-- A term omitted by `leading` has either a positive guard exponent
or a spare power of c. Both cases leave a factor in the ideal. -/
private theorem difference {p : Packed} {d : ℕ}
    (hp : Shell.test p d Polar.ratesState = true) (hb : budget p d = true) :
    Vanish R x (c x^d*Packed.val x p - Packed.val (point (c x) x) (leading p d)) := by
  obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp hp
  have ht (s : ℤ × ℕ) (hm : s ∈ p.terms)
      (hn : ¬ (wt s.2 = d ∧ digit s.2 43 = 0)) :
      Vanish R x (c x^d*((s.1:K)*mono x s.2)) :=
    h.tail_term hs hb hm
      (Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd _ hm)).1) hn
  unfold Packed.val leading Packed.raw
  generalize p.terms = ts at ht ⊢
  induction ts with
  | nil => simp only [List.filter_nil,eval_nil,mul_zero,sub_self]; exact .zero
  | cons s ts ih =>
    specialize ih fun t hm => ht t (List.mem_cons_of_mem _ hm)
    rw [eval_cons,mul_add,List.filter_cons]
    by_cases hn : wt s.2 = d ∧ digit s.2 43 = 0
    · rw [ite_eq_left (by simp only [Bool.and_eq_true,Nat.beq_eq]; exact hn),eval_cons,
        mul_left_comm,← scale_mono,hn.1,add_sub_add_left_eq_sub]
      exact ih
    rw [ite_eq_right (by simp only [Bool.and_eq_true,Nat.beq_eq]; exact hn),add_sub_assoc]
    exact (ht s List.mem_cons_self hn).add ih

private theorem compare_row {p : Packed} {n d : ℕ} {f : Pole.Formula.Term}
    (hv : Verified p n d Polar.ratesState f) (hb : budget (lower p n) d = true) :
    Vanish R x (c x^d*(24^n*Packed.val x p) - Pole.Formula.value (point (c x) x) f) := by
  have ht := h.difference hv.test hb
  rw [lower_val h.orbit.guard _ _ hv.ok,Packed.check_eq _ hv.check,
    Pole.Formula.sound _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv.check).1).2] at ht
  exact ht

theorem radial_error : Vanish R x (2*l x - Velocity.radial (u x) (a x)) := by
  have hv := h.compare_row radial_ok radial_budget
  rw [h.orbit.L_val Polar.L_ok] at hv
  apply Vanish.cancel (z := 12) _ (by norm_num) (h.inv_nat 12)
  convert hv using 1
  simp [Shell.radial,Shell.p,Pole.Formula.add,Pole.Formula.mul,Pole.Formula.x,
    Pole.Formula.a,Pole.Formula.value,point,order,Pole.up,Polar.grade,h.cx,Velocity.radial,
    l,show u x = c x*x 5 from rfl,show a x = c x*x 40 from rfl]
  ring

theorem angular_error : Vanish R x
    (2*q x - Velocity.angular (u x) (v x) (a x) (Slice.ratio x 4 41) (Slice.second x 4)) := by
  have hv := h.compare_row angular_ok angular_budget
  rw [h.orbit.B_val Polar.B_ok] at hv
  apply Vanish.cancel (z := 288) _ (by norm_num) (h.inv_nat 288)
  convert hv using 1
  simp [Shell.angular,Shell.p,Pole.Formula.add,Pole.Formula.mul,Pole.Formula.x,
    Pole.Formula.t,Pole.Formula.a,Pole.Formula.b,Pole.Formula.s,Pole.Formula.value,point,order,
    Pole.up,Polar.grade,h.cx,Velocity.angular,q,show u x = c x*x 5 from rfl,
    show v x = c x*x 12 from rfl,show a x = c x*x 40 from rfl,
    show Slice.ratio x 4 41 = c x*x 41 from rfl,
    show Slice.second x 4 = c x^2*x 42 from rfl]
  ring

theorem l_mem : l x ∈ R := by
  have hr : Velocity.radial (u x) (a x) ∈ R :=
    R.add_mem (R.add_mem h.U h.alpha) (R.mul_mem (R.mul_mem (ofNat_mem R 4) h.U) h.alpha)
  have ht := R.add_mem h.radial_error.mem hr
  rw [sub_add_cancel] at ht
  simpa only [inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0)] using
    R.mul_mem (show (2:K)⁻¹ ∈ R from h.inv_nat 2) ht

theorem q_mem : q x ∈ R := by
  have hr : Velocity.angular (u x) (v x) (a x) (Slice.ratio x 4 41) (Slice.second x 4) ∈ R := by
    unfold Velocity.angular
    repeat' first | exact h.U | exact h.V | exact h.alpha | exact h.beta | exact h.jet |
      apply R.add_mem | apply R.sub_mem | apply R.mul_mem | apply R.neg_mem |
      apply ofNat_mem | apply pow_mem
  have ht := R.add_mem h.angular_error.mem hr
  rw [sub_add_cancel] at ht
  simpa only [inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0)] using
    R.mul_mem (show (2:K)⁻¹ ∈ R from h.inv_nat 2) ht

end QS.IndependentClock.Horizon.Velocity.Chart
