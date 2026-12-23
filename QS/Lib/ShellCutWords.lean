module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! A row of residues modulo 31 in base 2^25. A pivot is reduced once
by summing its five 5-bit pieces in parallel. This preserves each
residue because 32 = 1 mod 31. The bound 155 is small enough for all
the scaled pivot additions without any further reductions or carries.
Slot zero is spare and included in every carry bound. -/

@[expose] public section

namespace QS.IndependentClock.Shell.CutTest

noncomputable section

def word (r i : ℕ) := (r >>> (25*i)) % 33554432

def Bounded (r l : ℕ) : Prop := ∀ i, word r i ≤ l

theorem word_zero (i : ℕ) : word 0 i = 0 := by simp [word]

theorem word_base (r : ℕ) : word r 0 = r % 33554432 := by simp [word]

theorem word_next (r i : ℕ) : word r (i+1) = word (r / 33554432) i := by
  unfold word
  rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow r 25]

theorem word_add {a b : ℕ} (h : ∀ i, word a i + word b i < 33554432)
    (i : ℕ) : word (a+b) i = word a i + word b i := by
  have h0 := h 0
  simp only [word_base] at h0
  induction i generalizing a b with
  | zero => simp only [word_base]; omega
  | succ i ih =>
    rw [word_next, word_next, word_next,
      show (a+b)/33554432 = a/33554432+b/33554432 by omega]
    exact ih (fun j => by simpa only [word_next] using h (j+1)) (by
      simpa only [word_next, word_base] using h 1)

theorem word_mul {a k : ℕ} (h : ∀ i, k * word a i < 33554432) (i : ℕ) :
    word (k*a) i = k * word a i := by
  induction k generalizing i with
  | zero => simp [word_zero]
  | succ k ih =>
    simp only [Nat.succ_mul] at h ⊢
    have he := ih (fun j => by specialize h j; omega)
    rw [word_add (fun j => by rw [he j]; exact h j), he]

/-- The first n slots each hold 31, every later slot holds zero. -/
def mask (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => Nat.add 31 (Nat.mul 33554432 a)) n

theorem word_mask (n i : ℕ) : word (mask n) i = if i < n then 31 else 0 := by
  induction n generalizing i with
  | zero => simp [mask, word_zero]
  | succ n ih =>
    change word (31 + 33554432 * mask n) i = _
    cases i with
    | zero => rw [word_base, ite_eq_left (by omega)]; omega
    | succ i =>
      rw [word_next, show (31 + 33554432 * mask n) / 33554432 = mask n by omega,
        ih]
      simp only [Nat.succ_lt_succ_iff]

def slice (n r k : ℕ) : ℕ := Nat.land (Nat.shiftRight r k) (mask n)

theorem word_slice (n r k i : ℕ) :
    word (slice n r k) i = if i < n then (r >>> (25*i)) / 2^k % 32 else 0 := by
  change ((r >>> k &&& mask n) >>> (25*i)) % 2^25 = _
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rw [show (mask n >>> (25*i)) % 2^25 = _ from word_mask n i]
  split
  · rw [← Nat.shiftRight_add, add_comm k, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ k]
    change _ &&& (2^5-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^5 ∣ 2^25)]
    rfl
  · simp

theorem slice_bound (n r k : ℕ) : Bounded (slice n r k) 31 := by
  intro i
  rw [word_slice]
  split <;> omega

def shrink (n r : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (slice n r 0) (slice n r 5)) (slice n r 10))
    (slice n r 15)) (slice n r 20)

private theorem add_bound {a b c d : ℕ} (ha : Bounded a c) (hb : Bounded b d)
    (h : c+d < 33554432) : Bounded (a+b) (c+d) ∧
      ∀ i, word (a+b) i = word a i + word b i := by
  have he := word_add (a := a) (b := b) (fun i => lt_of_le_of_lt (Nat.add_le_add (ha i) (hb i)) h)
  exact ⟨fun i => by rw [he]; exact Nat.add_le_add (ha i) (hb i), he⟩

theorem shrink_spec (n r : ℕ) : Bounded (shrink n r) 155 ∧
    ∀ i < n, word (shrink n r) i % 31 = word r i % 31 := by
  obtain ⟨h₁,e₁⟩ := add_bound (slice_bound n r 0) (slice_bound n r 5) (by decide)
  obtain ⟨h₂,e₂⟩ := add_bound h₁ (slice_bound n r 10) (by decide)
  obtain ⟨h₃,e₃⟩ := add_bound h₂ (slice_bound n r 15) (by decide)
  obtain ⟨h₄,e₄⟩ := add_bound h₃ (slice_bound n r 20) (by decide)
  refine ⟨h₄, fun i hi => ?_⟩
  unfold shrink
  simp only [Nat.add_eq, e₄, e₃, e₂, e₁, word_slice, ite_eq_left hi]
  unfold word
  generalize r >>> (25*i) = a
  suffices a / 2^0 % 32 + a / 2^5 % 32 + a / 2^10 % 32 + a / 2^15 % 32 +
      a / 2^20 % 32 + 31 * (a / 32 + a / 1024 + a / 32768 + a / 1048576) =
      a % 33554432 + 31 * (1082400 * (a / 33554432)) by
    rw [← Nat.add_mul_mod_self_left _ 31 (a / 32 + a / 1024 + a / 32768 + a / 1048576),
      this, Nat.add_mul_mod_self_left]
  simp only [Nat.mod_eq_sub_mul_div, Nat.div_div_eq_div_mul]
  omega

end
end QS.IndependentClock.Shell.CutTest
