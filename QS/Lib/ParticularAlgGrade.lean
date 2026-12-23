module

public import QS.Lib.ParticularAlgTerm
public import QS.Lib.ParticularAlgNear
import Mathlib.Tactic.Ring

/-! Bounds for the intermediate regime 1 < |X|, |X|² ≤ |p|.
In weight 2n+1 retain one factor of X, even when |X| is much
smaller than the square root of |p|. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

open Cert RowLift

noncomputable section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation Germ Γ}
  {x p a b : Germ} {m n : ℕ}

structure Size (v : Valuation Germ Γ) (p x : Germ) : Prop where
  large : 1 < v x
  square : v x^2 ≤ v p

namespace Size

variable (h : Size v p x)

include h

theorem pos : 0 < v x := zero_lt_one.trans h.large

theorem strict : v x < v p :=
  lt_of_lt_of_le (by simpa using pow_lt_pow_right₀ h.large (show 1 < 2 by decide)) h.square

theorem pole : 1 < v p := h.large.trans h.strict

theorem pn : p ≠ 0 := by have := h.pole; rintro rfl; simp at this

theorem xn : x ≠ 0 := by have := h.large; rintro rfl; simp at this

theorem pp : 0 < v p := zero_lt_one.trans h.pole

end Size

def limit (v : Valuation Germ Γ) (p x : Germ) (n : ℕ) :=
  v p ^ (n/2) * v x ^ (n%2)

theorem limit_add (h : Size v p x) (m n : ℕ) :
    limit v p x m * limit v p x n ≤ limit v p x (m+n) := by
  rw [limit, limit, limit, mul_mul_mul_comm, ← pow_add, ← pow_add]
  by_cases he : m%2 + n%2 < 2
  · rw [show (m+n)/2 = m/2+n/2 by omega, show (m+n)%2 = m%2+n%2 by omega]
  rw [show (m+n)/2 = m/2+n/2+1 by omega, show (m+n)%2 = 0 by omega,
    show m%2 + n%2 = 2 by omega, pow_succ (v p), pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left h.square zero_le

theorem limit_mono (h : Size v p x) : Monotone (limit v p x) := by
  apply monotone_nat_of_le_succ
  intro n
  have h₁ : 1 ≤ limit v p x 1 := by simpa [limit] using h.large.le
  exact le_trans (le_mul_of_one_le_right zero_le h₁) (limit_add h n 1)

def Bound (v : Valuation Germ Γ) (p x : Germ) (n : ℕ) (a : Germ) :=
  v a ≤ limit v p x n

namespace Bound

theorem add (ha : Bound v p x n a) (hb : Bound v p x n b) : Bound v p x n (a+b) :=
  v.map_add_le ha hb

theorem mul (h : Size v p x) (ha : Bound v p x m a) (hb : Bound v p x n b) :
    Bound v p x (m+n) (a*b) := by
  rw [Bound, map_mul]
  exact (mul_le_mul' ha hb).trans (limit_add h m n)

theorem mono (h : Size v p x) (ha : Bound v p x m a) (hm : m ≤ n) :
    Bound v p x n a :=
  le_trans ha (limit_mono h hm)

theorem const (ha : v a ≤ 1) : Bound v p x 0 a := by simpa [Bound, limit] using ha

theorem even (ha : v a ≤ v p^n) : Bound v p x (2*n) a := by
  rw [Bound, limit, show 2*n / 2 = n by omega, show 2*n % 2 = 0 by omega, pow_zero, mul_one]
  exact ha

theorem pow (h : Size v p x) (ha : Bound v p x m a) (l : ℕ) : Bound v p x (m*l) (a^l) := by
  induction l with
  | zero => rw [mul_zero, pow_zero]; exact const (by simp)
  | succ l ih => rw [mul_add, mul_one, pow_succ]; exact mul h ih ha

variable {w : ℕ → ℕ} {f : ℕ → Germ}

private theorem mono_bound (h : Size v p x) {u : ℕ} (hu : u < 256^39)
    (hs : ∀ i, digit u i ≠ 0 → Bound v p x (w i) (f i)) :
    Bound v p x (Weight.total w u 39) (Cert.mono f u) := by
  rw [mono_eq_prod_lt _ hu]
  suffices ∀ j, Bound v p x (Weight.total w u j) (∏ i ∈ Finset.range j, f i ^ digit u i)
      from this 39
  intro j
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact const (by simp)
  | succ j ih =>
    rw [Finset.prod_range_succ]
    apply mul h ih
    change Bound v p x (w j * digit u j) _
    by_cases he : digit u j = 0
    · rw [he, mul_zero, pow_zero]; exact const (by simp)
    exact pow h (hs j he) _

private theorem eval_aux (h : Size v p x) {P : CPoly} (hp : Weight.fits w n P = true)
    (hv : ∀ a : ℤ, v (a : Germ) ≤ 1) (hs : ∀ t ∈ P, ∀ i, digit t.2 i ≠ 0 → Bound v p x (w i) (f i)) :
    Bound v p x n (Cert.eval f P) := by
  induction P with
  | nil => rw [eval_nil, Bound, map_zero]; exact zero_le
  | cons t P ih =>
    change (Nat.blt t.2 (Nat.pow 256 39) && Nat.ble (Weight.total w t.2 39) n &&
      Weight.fits w n P) = true at hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hp
    have hm := mono_bound (w := w) h hp.1.1 (hs t List.mem_cons_self)
    have ht := mul h (const (hv t.1)) hm
    rw [zero_add] at ht
    rw [eval_cons]
    exact add (mono h ht hp.1.2) (ih hp.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu)))

theorem eval (h : Size v p x) {P : CPoly} {l : List ℕ} (hp : Weight.fits w n P = true)
    (hl : suppOk l 39 (orAll P) = true)
    (hv : ∀ a : ℤ, v (a : Germ) ≤ 1) (hs : ∀ i ∈ l, Bound v p x (w i) (f i)) :
    Bound v p x n (Cert.eval f P) :=
  eval_aux h hp hv fun _ ht i hi => hs i
    (suppOk_spec hl i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))

end Bound

end

end QS.ParticularAlg.Joint
