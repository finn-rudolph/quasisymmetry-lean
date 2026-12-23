module

public import QS.Lib.MixedArcOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Degree estimates with rational growth per derivative. These estimates include the whole derivative sequence. -/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]

structure Rise (K : Type*) [Field K] [Algebra ℝ K] where
  v : Place K
  r : ℚ

namespace Rise
variable {s : Rise K} {a b : K} {q p : ℚ} {n : ℕ}

def Seq (s : Rise K) : ℕ → ℚ → K → Prop
  | 0, q, a => s.v.Bound a (-q)
  | k+1, q, a => s.v.Bound a (-q) ∧ s.Seq k (q+s.r) (s.v.D a)

theorem Seq.bd (h : s.Seq n q a) : s.v.Bound a (-q) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Seq.next (h : s.Seq (n+1) q a) : s.Seq n (q+s.r) (s.v.D a) := h.2

theorem Seq.prev (h : s.Seq (n+1) q a) : s.Seq n q a := by
  induction n generalizing q a with
  | zero => exact h.bd
  | succ n ih => exact ⟨h.bd,ih h.next⟩

theorem Seq.up (h : s.Seq n q a) (he : q ≤ p) : s.Seq n p a := by
  induction n generalizing a p q with
  | zero => exact h.bd.mono (neg_le_neg he)
  | succ n ih => exact ⟨h.bd.mono (neg_le_neg he),ih h.next (by linarith)⟩

theorem Seq.add (h : s.Seq n q a) (g : s.Seq n q b) : s.Seq n q (a+b) := by
  induction n generalizing q a b with
  | zero => exact h.bd.add g.bd
  | succ n ih =>
    refine ⟨h.bd.add g.bd,?_⟩
    rw [s.v.hd.add]
    exact ih h.next g.next

theorem Seq.neg (h : s.Seq n q a) : s.Seq n q (-a) := by
  induction n generalizing q a with
  | zero => exact h.bd.neg
  | succ n ih =>
    refine ⟨h.bd.neg,?_⟩
    rw [s.v.hd.neg]
    exact ih h.next

theorem Seq.sub (h : s.Seq n q a) (g : s.Seq n q b) : s.Seq n q (a-b) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Seq.mul (h : s.Seq n q a) (g : s.Seq n p b) : s.Seq n (q+p) (a*b) := by
  induction n generalizing q p a b with
  | zero => exact (h.bd.mul g.bd).mono (by linarith)
  | succ n ih =>
    refine ⟨(h.bd.mul g.bd).mono (by linarith),?_⟩
    rw [s.v.hd.mul]
    exact ((ih h.next g.prev).up (by linarith)).add ((ih h.prev g.next).up (by linarith))

theorem Seq.pow (h : s.Seq n q a) (j : ℕ) (hj : 0 < j) : s.Seq n (j*q) (a^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simpa using h
    | succ j =>
      rw [pow_succ]
      exact ((ih (by omega)).mul h).up (by push_cast;linarith)

theorem Seq.inv (h : s.Seq n q a) (he : s.v.Exact a (-q)) : s.Seq n (-q) a⁻¹ := by
  induction n with
  | zero => exact he.inv.bound
  | succ n ih =>
    refine ⟨he.inv.bound,?_⟩
    rw [s.v.hd.inv he.ne]
    exact (h.next.neg.mul ((ih h.prev).pow 2 (by decide))).up (by norm_num;linarith)

theorem zero (s : Rise K) (n : ℕ) (q : ℚ) : s.Seq n q 0 := by
  induction n generalizing q with
  | zero => exact s.v.zero _
  | succ n ih =>
    refine ⟨s.v.zero _,?_⟩
    rw [s.v.hd.zero]
    exact ih _

def O (s : Rise K) (q : ℚ) (a : K) : Prop := ∀ n, s.Seq n q a
def Low (s : Rise K) (q : ℚ) (a : K) : Prop := ∃ p < q, s.O p a

theorem O.bd (h : s.O q a) : s.v.Bound a (-q) := h 0
theorem O.up (h : s.O q a) (he : q ≤ p) : s.O p a := fun n => (h n).up he
theorem O.low (h : s.O q a) (he : q < p) : s.Low p a := ⟨q,he,h⟩
theorem O.add (h : s.O q a) (g : s.O q b) : s.O q (a+b) := fun n => (h n).add (g n)
theorem O.neg (h : s.O q a) : s.O q (-a) := fun n => (h n).neg
theorem O.sub (h : s.O q a) (g : s.O q b) : s.O q (a-b) := fun n => (h n).sub (g n)
theorem O.mul (h : s.O q a) (g : s.O p b) : s.O (q+p) (a*b) := fun n => (h n).mul (g n)
theorem O.inv (h : s.O q a) (he : s.v.Exact a (-q)) : s.O (-q) a⁻¹ := fun n => (h n).inv he
theorem O.div (h : s.O q a) (g : s.O p b) (he : s.v.Exact b (-p)) : s.O (q-p) (a/b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul (g.inv he)
theorem O.next (h : s.O q a) : s.O (q+s.r) (s.v.D a) := fun n => (h (n+1)).next
theorem O.pow (h : s.O q a) (j : ℕ) (hj : 0 < j := by decide) : s.O (j*q) (a^j) :=
  fun n => (h n).pow j hj

theorem constant (s : Rise K) (h : s.v.Bound a 0) (hd : s.v.D a = 0) : s.O 0 a := by
  have hb : s.v.Bound a (-0) := by simpa using h
  intro n
  cases n with
  | zero => exact hb
  | succ n =>
    refine ⟨hb,?_⟩
    rw [hd]; exact s.zero _ _

theorem real (s : Rise K) (c : ℝ) : s.O 0 (algebraMap ℝ K c) :=
  s.constant (s.v.real c) (s.v.hd.const _)
theorem one (s : Rise K) : s.O 0 1 := s.constant s.v.one.bound s.v.hd.one
theorem num [CharZero K] (s : Rise K) (j : ℕ) [j.AtLeastTwo] :
    s.O 0 (OfNat.ofNat j : K) := s.constant (s.v.num j).bound (s.v.hd.ofNat _)

theorem Low.sm (h : s.Low q a) : s.v.Small a (-q) := by
  obtain ⟨p,hp,h⟩ := h
  exact h.bd.small (by linarith)
theorem Low.weak (h : s.Low q a) : s.O q a := by
  obtain ⟨p,hp,h⟩ := h
  exact h.up hp.le
theorem Low.up (h : s.Low q a) (he : q ≤ p) : s.Low p a := by
  obtain ⟨t,ht,h⟩ := h
  exact h.low (ht.trans_le he)
theorem Low.next (h : s.Low q a) : s.Low (q+s.r) (s.v.D a) := by
  obtain ⟨t,ht,h⟩ := h
  exact h.next.low (by linarith)
theorem Low.add (h : s.Low q a) (g : s.Low q b) : s.Low q (a+b) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨max t u,max_lt ht hu,(h.up (le_max_left _ _)).add (g.up (le_max_right _ _))⟩
theorem Low.neg (h : s.Low q a) : s.Low q (-a) := by
  obtain ⟨t,ht,h⟩ := h
  exact h.neg.low ht
theorem Low.sub (h : s.Low q a) (g : s.Low q b) : s.Low q (a-b) := by
  rw [sub_eq_add_neg]; exact h.add g.neg
theorem Low.mul (h : s.Low q a) (g : s.O p b) : s.Low (q+p) (a*b) := by
  obtain ⟨t,ht,h⟩ := h
  exact (h.mul g).low (by linarith)
end Rise
end
end QS.MixedArc
