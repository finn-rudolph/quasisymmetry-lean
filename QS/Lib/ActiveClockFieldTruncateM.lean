module

public import QS.Lib.ActiveClockFieldCorrections
import Mathlib.Tactic.Linarith

/-! In the M calculation discard all terms which are already negligible
before changing from x,Y,DY to the scaled variables. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open MomentField Cert RowLift Packed

noncomputable section

def partly := (prod [const 64, sq (Frame.cube (v 44)),
  (raw jet_M_0).rewriteAll Frame.inputRules]).rewriteAll [Frame.ry3,Frame.ry2,Frame.ry2]

def oldVars := fixedSlots ++ [4,12,13,44]

def before (i : ℕ) : ℚ :=
  (if i = 44 then (1 : ℚ) else 0) - (if i = 4 then 1 else 0) -
  (if i = 12 then 1 else 0) - (if i = 13 then 2 else 0)
def beforeDeg (m : ℕ) := digit m 4 + digit m 12 + 2*digit m 13
def retain (s : ℤ × ℕ) := Nat.ble (digit s.2 44) (beforeDeg s.2 + 2)
def trunc (p : Packed) := raw (p.terms.filter retain)
def reducedM := (trunc partly).rewriteAll Frame.scaleRules
def legal (p : Packed) := p.ok && suppOk oldVars 49 (orAll p.terms)

theorem before_sum (m : ℕ) {n : ℕ} (hn : 45 ≤ n) :
    (∑ i ∈ Finset.range n, (digit m i : ℚ) * before i) =
      digit m 44 - (beforeDeg m : ℚ) := by
  simp only [before, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  simp (disch := omega) only [ite_eq_left, mul_one]
  unfold beforeDeg
  push_cast
  ring

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}

theorem before_mono (ho : IsOrder o) {m : ℕ}
    (h : ∀ i, digit m i ≠ 0 → OrdGe o (x i) (before i)) :
    OrdGe o (mono x m) (digit m 44 - (beforeDeg m : ℚ)) := by
  have hh (n : ℕ) : OrdGe o (∏ i ∈ Finset.range n, x i ^ digit m i)
      (∑ i ∈ Finset.range n, (digit m i : ℚ) * before i) := by
    induction n with
    | zero => simpa using (OrdGe.of_eq ho.one)
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      apply ho.ge_mul ih
      by_cases hn : digit m n = 0
      · rw [hn, pow_zero, Nat.cast_zero, zero_mul]
        exact OrdGe.of_eq ho.one
      exact ho.ge_pow (h n hn) _
  rw [mono_eq_prod _ (le_max_right 45 m), ← before_sum m (le_max_left 45 m)]
  exact hh _

namespace Signed

variable (s : Signed x δ o)
include s

theorem old_bound : ∀ i ∈ oldVars, OrdGe o (x i) (before i) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · have hz : ∀ i ∈ fixedSlots, i ≠ 4 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 44 := by decide +kernel
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz _ h
    simpa [before,h₁,h₂,h₃,h₄] using s.fixed i h
  have hy : OrdGe o (x 12) (-1) := by
    have he : x 12 = (x 44)⁻¹ := by rw [s.h,H,inv_inv]
    have hn := left_ne_zero_of_mul (s.guard ▸ (one_ne_zero : (1 : K) ≠ 0) : x 44 * x 12 ≠ 0)
    exact OrdGe.of_eq (by rw [he,s.order.inv hn,s.oh])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · have h : x 45*x 12 = x 4 := by rw [s.u,U,← s.h,mul_right_comm,s.guard,one_mul]
    simpa [before,h] using s.order.ge_mul s.gu hy
  · simpa [before] using hy
  · have h : x 46*x 12^2 = x 13 := by
      rw [s.vel,V,← s.h,mul_right_comm,← mul_pow,s.guard,one_pow,one_mul]
    simpa [before,h] using s.order.ge_mul s.gv (s.order.ge_pow hy 2)
  · simpa [before] using OrdGe.of_eq s.oh

theorem truncated {p : Packed} (hp : legal p = true) : Higher o (val x p - val x (trunc p)) 2 := by
  have h : ∀ a ∈ p.terms, retain a = false → Higher o ((a.1 : K) * mono x a.2) 2 := by
    intro a ha hf
    have hm := before_mono (m := a.2) s.order (fun i hi => s.old_bound i
      (suppOk_spec (Bool.and_eq_true_iff.mp hp).2 i (Polar.term_support (p := p) ha hi)))
    have hl : beforeDeg a.2 + 2 < digit a.2 44 :=
      lt_of_not_ge fun h => by rw [retain,Nat.ble_eq.mpr h] at hf; contradiction
    have hl' : (beforeDeg a.2 : ℚ) + 2 < digit a.2 44 := by exact_mod_cast hl
    exact Higher.of_ge (s.order.ge_mul (s.ints a.1) hm) (by linarith)
  change Higher o (eval x p.terms - eval x (p.terms.filter retain)) 2
  clear hp
  generalize p.terms = l at *
  induction l with
  | nil => rw [List.filter_nil, eval_nil, sub_self]; exact .zero _ _
  | cons a l ih =>
    have h₁ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [eval_cons,List.filter_cons]
    cases he : retain a with
    | true => rw [ite_eq_left rfl,eval_cons,add_sub_add_left_eq_sub]; exact h₁
    | false =>
      rw [ite_eq_right (by decide),add_sub_assoc]
      exact (h a List.mem_cons_self he).add s.order h₁

theorem partly_val : Gives x partly 0 := by
  have hp : Gives x (raw jet_M_0) 0 := fun _ => s.rows.m
  have h := (num x 64).mul ((Frame.cube_val x 44).square.mul (hp.rewriteAll s.input_val))
  rw [mul_zero,mul_zero] at h
  refine h.rewriteAll ?_
  intro r hr
  apply s.args_val
  simp only [Frame.args,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
  tauto

theorem reduced_val : Gives x reducedM (val x (trunc partly)) :=
  (show Gives x (trunc partly) (val x (trunc partly)) from fun _ => rfl).rewriteAll s.scale_val

end Signed

end

end QS.ActiveClock.Torsion
