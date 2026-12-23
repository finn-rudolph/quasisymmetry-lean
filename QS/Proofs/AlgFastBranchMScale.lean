module

public import QS.Proofs.AlgFastBranchMBands
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Interpreting the two polar bands at the actual Laurent germs. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Cert RowLift Symbols PressurePlace

noncomputable section

namespace MTest

def homogeneous (n : ℕ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun t _ r => Nat.beq (Weight.total Tests.weight t.2 39) n && r) p

theorem hom5 : homogeneous 5 (band 5) = true := by decide +kernel
theorem hom6 : homogeneous 6 (band 6) = true := by decide +kernel
theorem supp5 : suppOk Symbols.slots 39 (orAll (band 5)) = true := by decide +kernel
theorem supp6 : suppOk Symbols.slots 39 (orAll (band 6)) = true := by decide +kernel

theorem scaled (z : ℕ → Germ) (c : Germ) {n : ℕ} {p : CPoly}
    (h : homogeneous n p = true) (hb : p.all (fun e => decide (e.2 < 256^39)) = true) :
    c^n*Cert.eval z p = Cert.eval (fun i => c^Tests.weight i*z i) p := by
  induction p with
  | nil => simp
  | cons t p ih =>
    change (Nat.beq (Weight.total Tests.weight t.2 39) n && homogeneous n p) = true at h
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
    have he (j : ℕ) : c^Weight.total Tests.weight t.2 j *
        (∏ i ∈ Finset.range j, z i ^ digit t.2 i) =
        ∏ i ∈ Finset.range j, (c^Tests.weight i*z i)^digit t.2 i := by
      induction j with
      | zero => simp [Weight.total]
      | succ j ih =>
        rw [Finset.prod_range_succ,Finset.prod_range_succ,← ih]
        change c^(Weight.total Tests.weight t.2 j + Tests.weight j * digit t.2 j) * _ = _
        rw [pow_add,pow_mul,mul_mul_mul_comm,← mul_pow]
    rw [eval_cons,eval_cons,mul_add,ih h.2 (by simpa using hb.2),
      mul_left_comm,mono_eq_prod_lt _ hb.1,mono_eq_prod_lt _ hb.1,← h.1,he]

private theorem eval_depends {p : CPoly} {x y : ℕ → Germ}
    (h : ∀ t ∈ p, ∀ i, digit t.2 i ≠ 0 → x i = y i) : eval x p = eval y p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [eval_cons, eval_cons, ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))]
    have hm : mono x a.2 = mono y a.2 := by
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hd : digit a.2 i = 0
      · simp [hd]
      rw [h a List.mem_cons_self i hd]
    rw [hm]

theorem check {n : ℕ} {q : Formula} (h : bandOK n q = true)
    (hn : homogeneous n (band n) = true)
    (hl : suppOk Symbols.slots 39 (orAll (band n)) = true)
    (z x : ℕ → Germ) (c : Germ)
    (he : ∀ i ∈ Symbols.slots, c^Tests.weight i*z i = Formula.val x (polarMap i)) :
    c^n*Cert.eval z (band n) = (1+x 12^2)*Formula.val x q := by
  simp only [bandOK,Face.check,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [scaled z c hn h.1.1.1]
  have e := eval_depends (p := band n) (x := fun i => c^Tests.weight i*z i)
    (y := fun i => Formula.val x (polarMap i)) fun _ ht i hi =>
      he i (suppOk_spec hl i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))
  rw [e,← Face.val_substitute x polarMap h.1.1.1,← Formula.eval_poly x h.1.1.2,h.2,
    Formula.eval_poly x h.1.2]
  simp only [withNorm,sq,Formula.val,Int.cast_one,pow_two]

end MTest

namespace Polar

variable (w : Polar)

def R₃ := w.D w.H+(3*w.L+w.v*w.B)*w.H-w.B*w.N
def O₃ := w.D w.N+(3*w.L+w.v*w.B)*w.N+w.B*w.H

theorem thirdComponents (hp : w.p ≠ 0) :
    w.L₃ = w.R₃-w.O₃*w.v ∧ w.M₃ = w.R₃*w.v+w.O₃ := by
  simp only [L₃,M₃,R₃,O₃,P,U,map_add,map_sub,w.D.leibniz,smul_eq_mul,w.dv hp]
  constructor <;> ring

def params (d : ℕ → ℂ) : ℕ → Germ
  | 0 => w.c*w.k
  | 4 => w.x
  | 5 => w.a
  | 6 => w.B
  | 7 => w.H
  | 8 => w.N
  | 12 => w.v
  | 13 => w.R₃
  | 14 => w.O₃
  | i => w.input d i

theorem params_eval (hp : w.p ≠ 0) (d : ℕ → ℂ) (i : ℕ) (hi : i ∈ Symbols.slots) :
    w.c^Tests.weight i*w.input d i = Formula.val (w.params d) (MTest.polarMap i) := by
  simp only [Symbols.slots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rest
  · subst i
    change w.c^1*w.k = w.c*w.k
    rw [pow_one]
  · simp [Tests.weight,MTest.polarMap,Formula.val,params]
  · simp [Tests.weight,MTest.polarMap,Formula.val,params]
  · simp [Tests.weight,MTest.polarMap,Formula.val,params]
  · simp only [Tests.weight,MTest.polarMap,Formula.val,params,pow_one,input,Tilt.initial,Tilt.input,x]
    exact mul_comm _ _
  · simp only [Tests.weight,MTest.polarMap,Formula.val,Int.cast_one,pow_one,input,Tilt.initial,
      Tilt.input,w.cp hp]
  · simp only [Tests.weight,MTest.polarMap,MTest.sub,Formula.val,params,input,Tilt.initial,
      Tilt.input,w.p1 hp,L,Int.cast_neg,Int.cast_one,sub_eq_add_neg]
    ring
  · simp only [Tests.weight,MTest.polarMap,MTest.sub,Formula.val,params,input,Tilt.initial,
      Tilt.input,w.p2 hp,P,Int.cast_neg,Int.cast_one,sub_eq_add_neg]
    ring
  · simp only [Tests.weight,MTest.polarMap,MTest.sub,Formula.val,params,input,Tilt.initial,
      Tilt.input,w.p3 hp,(w.thirdComponents hp).1,Int.cast_neg,Int.cast_one,sub_eq_add_neg]
    ring
  · change w.c^1*w.T = w.v
    rw [pow_one,v,mul_comm]
  · exact w.t1 hp
  · exact w.t2 hp
  · exact (w.t3 hp).trans (w.thirdComponents hp).2
  rcases rest with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    <;> simp only [Tests.weight,pow_zero,one_mul,Formula.val,MTest.polarMap,params]

end Polar

end

end QS.ParticularAlg.Fast.Branch
