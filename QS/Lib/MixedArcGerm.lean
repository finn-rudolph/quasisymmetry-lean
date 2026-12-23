module

public import QS.Lib.MixedArcOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A differential field with an order preserved by the derivation. We use
actual elements in the field as representatives for leading coefficients. -/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]


structure Germ (K : Type*) [Field K] [Algebra ℝ K] where
  v : Place K
  F : IntermediateField ℝ K
  D : K → K
  hd : IsRealDeriv D
  closed : ∀ a ∈ F, D a ∈ F
  preserve : ∀ {a : K} {q : ℚ}, a ∈ F → v.Bound a q → v.Bound (D a) q

namespace Germ

variable {p : Germ K} {a b c d : K} {n m : ℚ}

structure Term (p : Germ K) (n : ℚ) (a : K) : Prop where
  mem : a ∈ p.F
  bd : p.v.Bound a n

structure Err (p : Germ K) (n : ℚ) (a : K) : Prop where
  mem : a ∈ p.F
  sm : p.v.Small a n

abbrev Reg (p : Germ K) (a : K) := p.Term 0 a
abbrev Van (p : Germ K) (a : K) := p.Err 0 a

theorem Term.mono (ha : p.Term n a) (hn : m ≤ n) : p.Term m a := ⟨ha.mem,ha.bd.mono hn⟩
theorem Term.small (ha : p.Term n a) (hn : m < n) : p.Err m a := ⟨ha.mem,ha.bd.small hn⟩
theorem Err.mono (ha : p.Err n a) (hn : m ≤ n) : p.Err m a := ⟨ha.mem,ha.sm.mono hn⟩
theorem Err.term (ha : p.Err n a) : p.Term n a := ⟨ha.mem,ha.sm.bound⟩
theorem Term.deriv (ha : p.Term n a) : p.Term n (p.D a) :=
  ⟨p.closed _ ha.mem,p.preserve ha.mem ha.bd⟩
theorem Err.deriv (ha : p.Err n a) : p.Err n (p.D a) := by
  obtain ⟨m,hm,h⟩ := ha.sm.strong
  exact ⟨p.closed _ ha.mem,(p.preserve ha.mem h).small hm⟩

theorem Term.cases (ha : p.Term n a) : p.Err n a ∨ p.v.Exact a n :=
  ha.bd.cases.imp_left fun h => ⟨ha.mem,h⟩

theorem Term.add (ha : p.Term n a) (hb : p.Term n b) : p.Term n (a+b) :=
  ⟨add_mem ha.mem hb.mem,ha.bd.add hb.bd⟩
theorem Term.sub (ha : p.Term n a) (hb : p.Term n b) : p.Term n (a-b) :=
  ⟨sub_mem ha.mem hb.mem,ha.bd.sub hb.bd⟩
theorem Term.neg (ha : p.Term n a) : p.Term n (-a) := ⟨neg_mem ha.mem,ha.bd.neg⟩
theorem Term.mul (ha : p.Term n a) (hb : p.Term m b) : p.Term (n+m) (a*b) :=
  ⟨mul_mem ha.mem hb.mem,ha.bd.mul hb.bd⟩
theorem Term.pow (ha : p.Term n a) (i : ℕ) : p.Term (i*n) (a^i) :=
  ⟨pow_mem ha.mem i,ha.bd.pow i⟩

theorem Err.add (ha : p.Err n a) (hb : p.Err n b) : p.Err n (a+b) :=
  ⟨add_mem ha.mem hb.mem,ha.sm.add hb.sm⟩
theorem Err.sub (ha : p.Err n a) (hb : p.Err n b) : p.Err n (a-b) :=
  ⟨sub_mem ha.mem hb.mem,ha.sm.sub hb.sm⟩
theorem Err.neg (ha : p.Err n a) : p.Err n (-a) := ⟨neg_mem ha.mem,ha.sm.neg⟩
theorem Err.mul (ha : p.Err n a) (hb : p.Term m b) : p.Err (n+m) (a*b) :=
  ⟨mul_mem ha.mem hb.mem,ha.sm.mul hb.bd⟩

theorem Term.prod (ha : p.Reg a) (hb : p.Reg b) : p.Reg (a*b) := by
  simpa only [zero_add] using ha.mul hb
theorem Term.power (ha : p.Reg a) (i : ℕ) : p.Reg (a^i) := by
  simpa only [mul_zero] using ha.pow i
theorem Term.smul (ha : p.Reg a) (hb : p.Term m b) : p.Term m (a*b) := by
  simpa only [zero_add] using ha.mul hb

theorem Err.prod (ha : p.Err n a) (hb : p.Reg b) : p.Err n (a*b) := by
  simpa only [add_zero] using ha.mul hb
theorem Err.smul (ha : p.Err n a) (hb : p.Reg b) : p.Err n (b*a) := by
  rw [mul_comm]; exact ha.prod hb

theorem zero (p : Germ K) (n : ℚ) : p.Err n 0 := ⟨zero_mem _,p.v.tiny n⟩
theorem one (p : Germ K) : p.Reg 1 := ⟨one_mem _,p.v.one.bound⟩
theorem real (p : Germ K) (r : ℝ) : p.Reg (algebraMap ℝ K r) :=
  ⟨p.F.algebraMap_mem _,p.v.real _⟩

theorem num [CharZero K] (p : Germ K) (i : ℕ) [i.AtLeastTwo] :
    p.Reg (OfNat.ofNat i : K) := ⟨ofNat_mem p.F i,(p.v.num i).bound⟩

theorem rat (p : Germ K) (r : ℚ) : p.Reg (r:K) := by
  simpa only [map_ratCast] using p.real (r:ℝ)

theorem prod_eq (ha : p.Err n (a*b)) (hu : p.v.Exact a 0) (hb : b ∈ p.F) :
    p.Err n b := ⟨hb,(ha.sm.cancel hu).mono (by simp)⟩

theorem Err.undo (ha : p.Err n a) (hb : p.Err n (a-b)) : p.Err n b := by
  simpa only [sub_sub_cancel] using ha.sub hb

theorem Err.sum {ι : Type*} {u : Finset ι} {f : ι → K} (h : ∀ i ∈ u, p.Err n (f i)) :
    p.Err n (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact p.zero _
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Germ

end
end QS.MixedArc
