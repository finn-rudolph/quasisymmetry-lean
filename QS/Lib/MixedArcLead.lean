module

public import QS.Lib.MixedArcWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Leading parts compatible with differentiation at a simultaneous pole. -/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

namespace Scale

variable {s : Scale K} {a b c d : K} {n m i j : ℤ} {k : ℕ}

def ThinAt (s : Scale K) : ℕ → ℤ → ℤ → K → Prop
  | 0, n, i, a => s.v.Small a (s.wt n i)
  | k+1, n, i, a => s.ThinAt k (n+1) (i+1) (s.v.D a)

def Thin (s : Scale K) (n i : ℤ) (a : K) : Prop := ∀ k, s.ThinAt k n i a

theorem Thin.small (h : s.Thin n i a) : s.v.Small a (s.wt n i) := h 0

theorem Thin.deriv (h : s.Thin n i a) : s.Thin (n+1) (i+1) (s.v.D a) := fun k => h (k+1)

theorem Thin.growth (h : s.Thin n i a) : s.Growth n i a := by
  intro k
  induction k generalizing n i a with
  | zero => exact h.small.bound
  | succ k ih => exact ⟨h.small.bound, ih h.deriv⟩

theorem thin_of (h : s.v.Small a (s.wt n i)) (g : s.Thin (n+1) (i+1) (s.v.D a)) :
    s.Thin n i a := by
  rintro (_|k)
  · exact h
  · exact g k

theorem Growth.thin_of_lt (h : s.Growth n i a) (hlt : s.wt m j < s.wt n i) :
    s.Thin m j a := by
  intro k
  induction k generalizing n i m j a with
  | zero => exact h.bound.small hlt
  | succ k ih =>
    rw [ThinAt]
    exact ih h.deriv (by rw [wt_add,wt_add]; exact add_lt_add_left hlt _)

theorem Growth.drop (h : s.Growth n i a) (hp : 0 < s.δ) (m j : ℤ)
    (hn : n ≤ m) (hi : i ≤ j) (hlt : n < m ∨ i < j) : s.Thin m j a := by
  apply h.thin_of_lt
  unfold wt
  rcases hlt with hn'|hi'
  · have h1 : (n:ℚ) < m := by exact_mod_cast hn'
    have h2 := mul_le_mul_of_nonneg_right (show (i:ℚ) ≤ j by exact_mod_cast hi) hp.le
    linarith
  · have h1 : (n:ℚ) ≤ m := by exact_mod_cast hn
    have h2 := mul_lt_mul_of_pos_right (show (i:ℚ) < j by exact_mod_cast hi') hp
    linarith

theorem ThinAt.add (h : s.ThinAt k n i a) (g : s.ThinAt k n i b) :
    s.ThinAt k n i (a+b) := by
  induction k generalizing n i a b with
  | zero => rw [ThinAt] at *; exact h.add g
  | succ k ih => rw [ThinAt,s.v.hd.add]; exact ih h g

theorem Thin.add (h : s.Thin n i a) (g : s.Thin n i b) : s.Thin n i (a+b) :=
  fun k => (h k).add (g k)

theorem Thin.neg (h : s.Thin n i a) : s.Thin n i (-a) := by
  intro k
  induction k generalizing n i a with
  | zero => exact h.small.neg
  | succ k ih => rw [ThinAt,s.v.hd.neg]; exact ih h.deriv

theorem Thin.sub (h : s.Thin n i a) (g : s.Thin n i b) : s.Thin n i (a-b) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Thin.mul (h : s.Thin n i a) (g : s.Growth m j b) :
    s.Thin (n+m) (i+j) (a*b) := by
  intro k
  induction k generalizing n i m j a b with
  | zero => rw [ThinAt,wt_add]; exact h.small.mul g.bound
  | succ k ih =>
    rw [ThinAt,s.v.hd.mul]
    have h1 := ih h.deriv g
    have h2 := ih h g.deriv
    rw [add_right_comm n 1 m,add_right_comm i 1 j] at h1
    rw [← add_assoc, ← add_assoc] at h2
    exact h1.add h2

theorem thin_zero (s : Scale K) (n i : ℤ) : s.Thin n i 0 := by
  intro k
  induction k generalizing n i with
  | zero => exact s.v.tiny _
  | succ k ih => rw [ThinAt,s.v.hd.zero]; exact ih _ _

structure Lead (s : Scale K) (n i : ℤ) (a b : K) : Prop where
  main : s.Growth n i b
  err : s.Thin n i (a-b)

theorem Growth.lead (h : s.Growth n i a) : s.Lead n i a a :=
  ⟨h,by rw [sub_self]; exact s.thin_zero _ _⟩

theorem Thin.lead (h : s.Thin n i a) : s.Lead n i a 0 :=
  ⟨s.zero _ _,by rw [sub_zero]; exact h⟩

theorem Lead.growth (h : s.Lead n i a b) : s.Growth n i a :=
  sub_add_cancel a b ▸ h.err.growth.add h.main

theorem Lead.deriv (h : s.Lead n i a b) : s.Lead (n+1) (i+1) (s.v.D a) (s.v.D b) :=
  ⟨h.main.deriv, by rw [← s.v.hd.sub]; exact h.err.deriv⟩

theorem Lead.add (h : s.Lead n i a b) (g : s.Lead n i c d) : s.Lead n i (a+c) (b+d) :=
  ⟨h.main.add g.main, by rw [show a+c-(b+d) = (a-b)+(c-d) by ring]; exact h.err.add g.err⟩

theorem Lead.neg (h : s.Lead n i a b) : s.Lead n i (-a) (-b) :=
  ⟨h.main.neg, by rw [show -a - -b = -(a-b) by ring]; exact h.err.neg⟩

theorem Lead.sub (h : s.Lead n i a b) (g : s.Lead n i c d) : s.Lead n i (a-c) (b-d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add g.neg

theorem Lead.mul (h : s.Lead n i a b) (g : s.Lead m j c d) :
    s.Lead (n+m) (i+j) (a*c) (b*d) := by
  refine ⟨h.main.mul g.main, ?_⟩
  rw [show a*c-b*d = (a-b)*c+(c-d)*b by ring]
  have h₂ := g.err.mul h.main
  rw [add_comm m n, add_comm j i] at h₂
  exact (h.err.mul g.growth).add h₂

theorem Lead.pow (h : s.Lead n i a b) (l : ℕ) : s.Lead (n*l) (i*l) (a^l) (b^l) := by
  induction l with
  | zero => simpa using s.one.lead
  | succ l ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_add,mul_one,mul_one]
    exact ih.mul h

theorem Lead.trans (h : s.Lead n i a b) (g : s.Lead n i b c) : s.Lead n i a c :=
  ⟨g.main, by rw [show a-c = (a-b)+(b-c) by ring]; exact h.err.add g.err⟩

theorem Lead.congr (h : s.Lead n i a b) (hb : b = c) : s.Lead n i a c := hb ▸ h

theorem Lead.vanish (h : s.Lead n i a b) (ha : a = 0) : s.Thin n i b := by
  simpa only [ha,zero_sub,neg_neg] using h.err.neg

theorem Lead.thin (h : s.Lead n i a 0) : s.Thin n i a := by simpa only [sub_zero] using h.err

end Scale
end QS.MixedArc
