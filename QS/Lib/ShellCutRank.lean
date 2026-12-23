module

public import QS.Lib.ShellCutWords
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring

/-! Direct elimination for the weighted section. At width n the live
columns are slots 1 through n. A pivot only needs to be invertible
modulo 31. The test verifies an inverse, then adds to each remaining
row a multiple of the reduced pivot, clearing slot n. The argument
works in any additive group killed by 31. -/

@[expose] public section

namespace QS.IndependentClock.Shell.CutTest

noncomputable section

def resid (r i : ℕ) := Nat.mod (word r i) 31

/-- Take the first candidate pivot. A missing pivot returns zero,
which necessarily fails the inverse test. -/
def pick (i : ℕ) (rs : List ℕ) : ℕ × List ℕ :=
  List.rec (motive := fun _ => ℕ × List ℕ) (0, [])
    (fun r tail a => bif Nat.beq (resid r i) 0 then (a.1, r :: a.2) else (r, tail)) rs

def cancel (i p u r : ℕ) :=
  let c := Nat.mod (Nat.mul (Nat.mul 30 u) (resid r i)) 31
  bif Nat.beq c 0 then r else Nat.add r (Nat.mul c p)

def eliminate (i p u : ℕ) (rs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun r _ tail => cancel i p u r :: tail) rs

def inverse (p i : ℕ) := Nat.mod (Nat.pow (resid p i) 29) 31

def step (i : ℕ) (proceed : List ℕ → Bool) (rs : List ℕ) : Bool :=
  let a := pick i rs
  let p := shrink (i+1) a.1
  let u := inverse p i
  Nat.beq (Nat.mod (Nat.mul u (word p i)) 31) 1 && proceed (eliminate i p u a.2)

def fullRank (n : ℕ) : List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => true) (fun k f => step (k+1) f) n

theorem pick_mem (i : ℕ) (rs : List ℕ) :
    ((pick i rs).1 = 0 ∨ (pick i rs).1 ∈ rs) ∧
    ∀ r ∈ (pick i rs).2, r ∈ rs := by
  induction rs with
  | nil => simp [pick]
  | cons r rs ih =>
    rw [show pick i (r :: rs) =
      (bif Nat.beq (resid r i) 0 then ((pick i rs).1, r :: (pick i rs).2) else (r, rs)) from rfl]
    cases Nat.beq (resid r i) 0 <;> simp only [Bool.cond_true, Bool.cond_false, List.mem_cons]
    · exact ⟨.inr (.inl trivial), fun _ h => .inr h⟩
    · exact ⟨ih.1.imp_right .inr, fun _ h => h.imp_right (ih.2 _)⟩

theorem eliminate_eq (i p u : ℕ) (rs : List ℕ) :
    eliminate i p u rs = rs.map (cancel i p u) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change cancel i p u r :: eliminate i p u rs = _
    rw [ih, List.map_cons]

variable {V : Type*} [AddCommGroup V]

theorem mod_smul {v : V} (h : (31 : ℕ) • v = 0) (k : ℕ) :
    (k % 31) • v = k • v := by
  conv_rhs => rw [← Nat.mod_add_div k 31, add_smul, Nat.mul_comm, mul_smul, h, smul_zero, add_zero]

theorem inv_smul {v : V} (h : (31 : ℕ) • v = 0) {u a : ℕ} (hu : u * a % 31 = 1) :
    u • a • v = v := by
  rw [← mul_smul, ← mod_smul h, hu, one_smul]

theorem cancel_eq (i p u r : ℕ) :
    cancel i p u r = r + (30*u*(word r i % 31) % 31)*p := by
  unfold cancel resid
  let c := 30*u*(word r i % 31) % 31
  change (bif Nat.beq c 0 then r else r + c*p) = r + c*p
  cases hc : Nat.beq c 0
  · rfl
  · simp [Nat.eq_of_beq_eq_true hc]

theorem cancel_spec {i p u r : ℕ} (hp : Bounded p 155)
    (hr : ∀ j, word r j + i * 4650 < 33554432) (hi : 0 < i) :
    (∀ j, word (cancel i p u r) j + (i-1) * 4650 < 33554432) ∧
    ∀ j, word (cancel i p u r) j =
      word r j + (30*u*(word r i % 31) % 31)*word p j := by
  rw [cancel_eq]
  let c := 30*u*(word r i % 31) % 31
  have hb (j) : c * word p j ≤ 4650 :=
    Nat.mul_le_mul (show c ≤ 30 from Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (hp j)
  have hm := word_mul (a := p) (k := c) (fun j => by specialize hb j; omega)
  have ha := word_add (a := r) (b := c*p) (fun j => by
    rw [hm]; specialize hr j; specialize hb j; omega)
  exact ⟨fun j => by rw [ha, hm]; specialize hr j; specialize hb j; omega,
    fun j => by rw [ha, hm]⟩

def dot (x : ℕ → V) (n r : ℕ) :=
  ∑ j ∈ Finset.range n, word r (j+1) • x j

def Valid (x : ℕ → V) (n r : ℕ) : Prop :=
  (∀ j, word r j + n * 4650 < 33554432) ∧ dot x n r = 0

variable {x : ℕ → V} {n r p u : ℕ}

theorem dot_shrink (hx : ∀ j < n, (31 : ℕ) • x j = 0) (a : ℕ) :
    dot x n (shrink (n+1) a) = dot x n a := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := hx j (Finset.mem_range.mp hj)
  rw [← mod_smul h, (shrink_spec _ _).2 _ (Nat.succ_lt_succ (Finset.mem_range.mp hj)),
    mod_smul h]

theorem dot_step (hx : ∀ j < n+1, (31 : ℕ) • x j = 0)
    (hu : u * word p (n+1) % 31 = 1)
    (hp : Bounded p 155) (hp₀ : dot x (n+1) p = 0) (hr : Valid x (n+1) r) :
    Valid x n (cancel (n+1) p u r) := by
  obtain ⟨hb, he⟩ := cancel_spec (u := u) hp hr.1 (Nat.succ_pos _)
  let c := 30*u*(word r (n+1) % 31) % 31
  have eq : dot x (n+1) (cancel (n+1) p u r) = dot x (n+1) r + c • dot x (n+1) p := by
    unfold dot
    simp only [he, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum, c]
  rw [hr.2, hp₀, smul_zero, add_zero] at eq
  refine ⟨hb, ?_⟩
  have h := hx n (Nat.lt_succ_self _)
  have top : word (cancel (n+1) p u r) (n+1) • x n = 0 := by
    rw [he, add_smul, mul_smul, mod_smul (show (31 : ℕ) • word p (n+1) • x n = 0 by
      rw [smul_comm, h, smul_zero]), mul_smul, smul_comm (30*u), mul_smul,
      inv_smul h hu, smul_comm _ 30, mod_smul h, ← succ_nsmul', smul_comm, h, smul_zero]
  unfold dot at *
  rwa [Finset.sum_range_succ, top, add_zero] at eq

/-- Every solution of the tested homogeneous system in a group of
exponent 31 is zero. This includes the quotient by W + 31 M. -/
theorem fullRank_sound (n : ℕ) (rs : List ℕ)
    (hr : fullRank n rs = true)
    (hx : ∀ j < n, (31 : ℕ) • x j = 0)
    (hv : ∀ r ∈ rs, Valid x n r) : ∀ j < n, x j = 0 := by
  induction n generalizing rs with
  | zero => simp
  | succ n ih =>
    let a := pick (n+1) rs
    let p := shrink (n+2) a.1
    let u := inverse p (n+1)
    change (Nat.beq (u * word p (n+1) % 31) 1 &&
      fullRank n (eliminate (n+1) p u a.2)) = true at hr
    rw [Bool.and_eq_true, Nat.beq_eq] at hr
    obtain ⟨hf, ht⟩ := pick_mem (n+1) rs
    have hp₀ : dot x (n+1) p = 0 := by
      rw [dot_shrink hx]
      rcases hf with h|h
      · change a.1 = 0 at h
        rw [h]
        simp [dot, word_zero]
      exact (hv _ h).2
    have hs := ih _ hr.2 (fun j hj => hx j (by omega)) (by
      rw [eliminate_eq]
      intro s hs
      obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hs
      exact dot_step hx hr.1 (shrink_spec _ _).1 hp₀ (hv r (ht _ hmem)))
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|e
    · exact hs j h
    subst j
    have h := hx n (Nat.lt_succ_self _)
    have hd : dot x n p = 0 := Finset.sum_eq_zero fun i hi => by
      rw [hs i (Finset.mem_range.mp hi), smul_zero]
    unfold dot at hp₀ hd
    rw [Finset.sum_range_succ, hd, zero_add] at hp₀
    exact (inv_smul h hr.1).symm.trans (by rw [hp₀, smul_zero])

end
end QS.IndependentClock.Shell.CutTest
