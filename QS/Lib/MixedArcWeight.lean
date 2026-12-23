module

public import QS.Lib.MixedArcOrder
public import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Two weights for the simultaneous pole. A term of bidegree (n,j) has order
at least -n-jδ. Each differentiation increments both weights. To differentiate
congruences, the bounds include all derivatives, first to depth k and then
to arbitrary depth by induction using the flow equations.
-/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

noncomputable section

/-- An arbitrary order trivial on the constants gives a place on the
constant subfield. No power rule outside that subfield is inferred. -/
def constantsPlace {D : K → K} {I : K} (hD : IsRealDeriv D) (hi : D I = 0)
    (o : K → ℚ) (ho : IsOrder o)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → o c = 0) : Place K := by
  let L := IntermediateField.adjoin ℝ ({I} : Set K)
  have hc : ∀ c ∈ L, D c = 0 := by
    intro c h
    exact hD.eq_zero_of_mem_adjoin (fun a ha => by
      rw [Set.mem_singleton_iff.mp ha]
      exact hi) h
  refine ⟨D,hD,L,I,o,ho,hk,1,0,1,?_,by norm_num,one_ne_zero,by rw [ho.one,neg_zero],?_⟩
  · intro a ha
    rw [hc a ha]
    exact zero_mem _
  · intro a ha ha0
    rw [hc a ha,hk a ha ha0,Rat.cast_zero,zero_mul,zero_mul,sub_zero]
    exact OrdGe.zero _

structure Scale (K : Type*) [Field K] [Algebra ℝ K] where
  v : Place K
  δ : ℚ
  nn : 0 ≤ δ

namespace Scale

variable {s : Scale K} {a b c d : K} {n m i j : ℤ} {k : ℕ}

def wt (s : Scale K) (n i : ℤ) : ℚ := -(n : ℚ) - i*s.δ

theorem wt_add (s : Scale K) (n m i j : ℤ) : s.wt (n+m) (i+j) = s.wt n i + s.wt m j := by
  simp only [wt, Int.cast_add]
  ring

theorem wt_le (s : Scale K) (hn : n ≤ m) (hi : i ≤ j) : s.wt m j ≤ s.wt n i := by
  unfold wt
  exact sub_le_sub (neg_le_neg (by exact_mod_cast hn)) (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hi) s.nn)

def Chain (s : Scale K) : ℕ → ℤ → ℤ → K → Prop
  | 0, n, i, a => s.v.Bound a (s.wt n i)
  | k+1, n, i, a => s.v.Bound a (s.wt n i) ∧ s.Chain k (n+1) (i+1) (s.v.D a)

theorem Chain.bound (h : s.Chain k n i a) : s.v.Bound a (s.wt n i) := by
  cases k with
  | zero => exact h
  | succ => exact h.1

theorem Chain.deriv (h : s.Chain (k+1) n i a) :
    s.Chain k (n+1) (i+1) (s.v.D a) := h.2

theorem Chain.prev (h : s.Chain (k+1) n i a) : s.Chain k n i a := by
  induction k generalizing n i a with
  | zero => exact h.bound
  | succ k ih => exact ⟨h.bound, ih h.deriv⟩

theorem Chain.mono (h : s.Chain k n i a) (m j : ℤ) (hn : n ≤ m) (hi : i ≤ j) :
    s.Chain k m j a := by
  induction k generalizing n i a m j with
  | zero => exact h.bound.mono (s.wt_le hn hi)
  | succ k ih =>
    exact ⟨h.bound.mono (s.wt_le hn hi), ih h.deriv _ _ (by omega) (by omega)⟩

theorem Chain.add (h : s.Chain k n i a) (g : s.Chain k n i b) : s.Chain k n i (a+b) := by
  induction k generalizing n i a b with
  | zero => exact h.bound.add g.bound
  | succ k ih =>
    refine ⟨h.bound.add g.bound, ?_⟩
    rw [s.v.hd.add]
    exact ih h.deriv g.deriv

theorem Chain.neg (h : s.Chain k n i a) : s.Chain k n i (-a) := by
  induction k generalizing n i a with
  | zero => exact h.bound.neg
  | succ k ih =>
    refine ⟨h.bound.neg, ?_⟩
    rw [s.v.hd.neg]
    exact ih h.deriv

theorem Chain.sub (h : s.Chain k n i a) (g : s.Chain k n i b) : s.Chain k n i (a-b) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Chain.mul (h : s.Chain k n i a) (g : s.Chain k m j b) :
    s.Chain k (n+m) (i+j) (a*b) := by
  induction k generalizing n i a m j b with
  | zero => rw [Chain, wt_add]; exact h.bound.mul g.bound
  | succ k ih =>
    refine ⟨by rw [wt_add]; exact h.bound.mul g.bound, ?_⟩
    rw [s.v.hd.mul]
    have h1 := ih h.deriv g.prev
    have h2 := ih h.prev g.deriv
    rw [add_right_comm n 1 m,add_right_comm i 1 j] at h1
    rw [← add_assoc, ← add_assoc] at h2
    exact h1.add h2

theorem chain_zero (s : Scale K) (k : ℕ) (n i : ℤ) : s.Chain k n i 0 := by
  induction k generalizing n i with
  | zero => exact s.v.zero _
  | succ k ih =>
    refine ⟨s.v.zero _, ?_⟩
    rw [s.v.hd.zero]; exact ih _ _

theorem chain_const (s : Scale K) (k : ℕ) (h : s.v.Bound a 0) (hd : s.v.D a = 0) :
    s.Chain k 0 0 a := by
  have hb : s.v.Bound a (s.wt 0 0) := by simpa [wt] using h
  cases k with
  | zero => exact hb
  | succ k =>
    refine ⟨hb, ?_⟩
    rw [hd]; exact s.chain_zero _ _ _

def Growth (s : Scale K) (n i : ℤ) (a : K) : Prop := ∀ k, s.Chain k n i a

theorem Growth.bound (h : s.Growth n i a) : s.v.Bound a (s.wt n i) := h 0

theorem Growth.deriv (h : s.Growth n i a) : s.Growth (n+1) (i+1) (s.v.D a) :=
  fun k => (h (k+1)).deriv

theorem Growth.mono (h : s.Growth n i a) (m j : ℤ) (hn : n ≤ m) (hi : i ≤ j) :
    s.Growth m j a := fun k => (h k).mono m j hn hi

theorem Growth.add (h : s.Growth n i a) (g : s.Growth n i b) : s.Growth n i (a+b) :=
  fun k => (h k).add (g k)

theorem Growth.neg (h : s.Growth n i a) : s.Growth n i (-a) := fun k => (h k).neg

theorem Growth.sub (h : s.Growth n i a) (g : s.Growth n i b) : s.Growth n i (a-b) :=
  fun k => (h k).sub (g k)

theorem Growth.mul (h : s.Growth n i a) (g : s.Growth m j b) :
    s.Growth (n+m) (i+j) (a*b) := fun k => (h k).mul (g k)

theorem real (s : Scale K) (r : ℝ) : s.Growth 0 0 (algebraMap ℝ K r) :=
  fun k => s.chain_const k (s.v.real r) (s.v.hd.const r)

theorem one (s : Scale K) : s.Growth 0 0 1 := fun k => s.chain_const k s.v.one.bound s.v.hd.one

theorem zero (s : Scale K) (n i : ℤ) : s.Growth n i 0 := fun k => s.chain_zero k n i

theorem num [CharZero K] (s : Scale K) (l : ℕ) [l.AtLeastTwo] :
    s.Growth 0 0 (OfNat.ofNat l : K) :=
  fun k => s.chain_const k (s.v.num l).bound (s.v.hd.ofNat l)

theorem Growth.pow (h : s.Growth n i a) (l : ℕ) : s.Growth (n*l) (i*l) (a^l) := by
  induction l with
  | zero => simpa using s.one
  | succ l ih => rw [pow_succ, Nat.cast_succ, mul_add, mul_add, mul_one, mul_one]; exact ih.mul h

end Scale

end
end QS.MixedArc
