module

public import QS.Lib.ShellCutColumns
import Mathlib.Tactic.Ring

/-! Translate multiplication by a monomial into a row equation.
The extra low digit of each unit row is ignored by `dot`. Varying this
digit avoids the kernel's low-bit hash collisions on big natural numbers. -/

@[expose] public section

namespace QS.IndependentClock.Shell.CutTest

open Cert

noncomputable section

def unitRow (i : ℕ) := Nat.add (Nat.mod i 256) (Nat.pow 33554432 (Nat.succ i))

def row (m : ℕ) (f : CPoly) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun t _ a => Nat.add (Nat.mul (t.1 % 31).toNat (unitRow (idx (Nat.add m t.2)))) a) f

theorem word_pow (i j : ℕ) : word (33554432 ^ i) j = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => rw [word_base, pow_succ, Nat.mul_mod_left]; simp
  | succ j ih =>
    rw [word_next]
    cases i with
    | zero => rw [pow_zero, show 1 / 33554432 = 0 by decide, word_zero]; simp
    | succ i =>
      rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 33554432), ih]
      simp

theorem unit_spec (i j : ℕ) : word (unitRow i) (j+1) = if i = j then 1 else 0 := by
  change word (i % 256 + 33554432^(i+1)) (j+1) = _
  rw [word_next, pow_succ, Nat.mul_comm _ 33554432,
    Nat.add_mul_div_left _ _ (by decide : 0 < 33554432), show i%256/33554432 = 0 by omega,
    zero_add, word_pow]

theorem unit_bound (i : ℕ) : Bounded (unitRow i) 255 := by
  intro j
  cases j with
  | zero =>
    change word (i % 256 + 33554432^(i+1)) 0 ≤ 255
    rw [word_base, pow_succ, Nat.add_mul_mod_self_right]
    omega
  | succ j => rw [unit_spec]; split <;> omega

variable {V R : Type*} [AddCommGroup V] [CommRing R]

theorem dot_unit (x : ℕ → V) (i : ℕ) (hi : i < 2160) :
    dot x 2160 (unitRow i) = x i := by
  unfold dot
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [unit_spec, ite_eq_left rfl, one_smul]
  · intro j _ hj
    rw [unit_spec, ite_eq_right (Ne.symm hj), zero_smul]

theorem dot_cons (x : ℕ → V) {a i l : ℕ} (ha : Bounded a (l*7650))
    (hl : l+1 ≤ 1200) (hi : i < 2160) {c : ℕ} (hc : c ≤ 30) :
    Bounded (c*unitRow i+a) ((l+1)*7650) ∧
    dot x 2160 (c*unitRow i+a) = c • x i + dot x 2160 a := by
  have hb (j) : c * word (unitRow i) j ≤ 7650 := Nat.mul_le_mul hc (unit_bound i j)
  have hm := word_mul (a := unitRow i) (k := c) (fun j => by specialize hb j; omega)
  have hw := word_add (a := c*unitRow i) (b := a) (fun j => by
    rw [hm]; specialize hb j; specialize ha j; omega)
  constructor
  · intro j; rw [hw, hm]; specialize hb j; specialize ha j; omega
  · rw [← dot_unit x i hi]
    simp only [dot, hw, hm, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem int_smul {v : V} (h : (31 : ℕ) • v = 0) (z : ℤ) :
    (z % 31).toNat • v = z • v := by
  have hz : (31 : ℤ) • v = 0 := by exact_mod_cast h
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  conv_rhs => rw [← Int.emod_add_mul_ediv z 31, add_smul, mul_comm, mul_smul, hz, smul_zero, add_zero]

def vector (y : ℕ → R) (π : R →+ V) (i : ℕ) := π (mono y (atCol i))

/-- Multiply a jet by a complementary monomial. Every term lands
in the degree-15 table and every coefficient acts via its residue. -/
theorem row_spec (y : ℕ → R) (π : R →+ V)
    (hx : ∀ j < 2160, (31 : ℕ) • vector y π j = 0) {d e m : ℕ} {f : CPoly}
    (hde : d+e = 15) (hm : good d m = true)
    (hf : ∀ t ∈ f, good e t.2 = true) (hl : f.length ≤ 1200) :
    Bounded (row m f) (f.length*7650) ∧
    dot (vector y π) 2160 (row m f) = π (mono y m * eval y f) := by
  induction f with
  | nil =>
    change Bounded 0 _ ∧ dot _ _ 0 = _
    simp [Bounded, dot, word_zero]
  | cons t f ih =>
    rw [List.length_cons] at hl
    obtain ⟨hb, hv⟩ := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) (by omega)
    obtain ⟨hg, hc⟩ := add_good hde hm (hf t List.mem_cons_self)
    obtain ⟨hi, he⟩ := idx_spec hg
    obtain ⟨hb', hv'⟩ := dot_cons (vector y π) hb hl hi
      (c := (t.1 % 31).toNat) (by omega)
    refine ⟨hb', hv'.trans ?_⟩
    rw [int_smul (hx _ hi), hv, vector, he, mono_add y _ _ hc, ← map_zsmul,
      ← map_add, eval_cons, zsmul_eq_mul]
    rw [mul_add, mul_left_comm]

end
end QS.IndependentClock.Shell.CutTest
