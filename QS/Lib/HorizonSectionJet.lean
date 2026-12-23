module

public import QS.Lib.HorizonSectionCut
public import Mathlib.RingTheory.Derivation.Basic

/-! Jets of a derivation evaluated via a ring homomorphism π.
Only the values of derivatives are projected. There is no derivation
on the section. Products use the iterated Leibniz rule, with no division
by factorials. Padding by an invalid entry lets us build the triangular
system one row at a time. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber.Jet

open ActiveClock Packed Cert

noncomputable section

abbrev Series := ℕ → Packed

def pad : Packed := ⟨[],false⟩
def zeroP : Packed := raw []
def single (p : Packed) : Series
  | 0 => p
  | _+1 => zeroP
def num (a : ℤ) := single (const a)
def add (p q : Series) : Series := fun n => plus (p n) (q n)

def product (p q : Series) : ℕ → ℕ → ℕ → Packed
  | 0, i, j => Cut.trim (times (p i) (q j))
  | n+1, i, j => plus (product p q n (i+1) j) (product p q n i (j+1))

def mul (p q : Series) : Series := fun n => product p q n 0 0
def power (p : Series) : ℕ → Series
  | 0 => num 1
  | 1 => p
  | n+2 => mul (power p (n+1)) p

variable {R S : Type*} [CommRing R] [CommRing S] {s : ℕ → S} {X : ℕ → R}
  {Δ : Derivation ℤ R R} {π : R →+* S} {n : ℕ} {a b : R} {p q : Series}

def Models (Δ : Derivation ℤ R R) (π : R →+* S) (s : ℕ → S)
    (n : ℕ) (p : Series) (a : R) : Prop :=
  ∀ i ≤ n, Gives s (p i) (π (Δ^[i] a))

theorem gives_pad (s : ℕ → S) (a : S) : Gives s pad a := by
  intro h; cases h

theorem gives_zero (s : ℕ → S) : Gives s zeroP 0 := fun _ => eval_nil _

theorem Models.prev (h : Models Δ π s n p a) {m : ℕ} (hm : m ≤ n) :
    Models Δ π s m p a := fun i hi => h i (hi.trans hm)

theorem Models.fixed {f : Packed} (ha : Δ a = 0) (hf : Gives s f (π a)) :
    Models Δ π s n (single f) a := by
  rintro (_|i) _
  · exact hf
  rw [Function.iterate_succ_apply,ha,Function.iterate_fixed (map_zero Δ),map_zero]
  exact gives_zero s

theorem Models.num (z : ℤ) : Models Δ π s n (Jet.num z) (z:R) :=
  .fixed (Δ.map_intCast z) (by rw [map_intCast]; exact Packed.num _ _)

private theorem iter_add (Δ : Derivation ℤ R R) (n : ℕ) (a b : R) :
    Δ^[n] (a+b) = Δ^[n] a + Δ^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

theorem Models.add (hp : Models Δ π s n p a) (hq : Models Δ π s n q b) :
    Models Δ π s n (Jet.add p q) (a+b) := by
  intro i hi
  rw [iter_add,map_add]
  exact (hp i hi).add (hq i hi)

variable (h : Cut s)
include h

private theorem product_val (hp : Models Δ π s n p a) (hq : Models Δ π s n q b)
    (k i j : ℕ) (hi : k+i ≤ n) (hj : k+j ≤ n) :
    Gives s (product p q k i j) (π (Δ^[k] (Δ^[i] a * Δ^[j] b))) := by
  induction k generalizing i j with
  | zero => rw [Function.iterate_zero_apply,map_mul]; exact h.mul (hp i (by omega)) (hq j (by omega))
  | succ k ih =>
    rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      mul_comm (Δ^[j] b),add_comm (_*_) (_*_),iter_add,map_add,
      ← Function.iterate_succ_apply' Δ i a,← Function.iterate_succ_apply' Δ j b]
    exact (ih (i+1) j (by omega) (by omega)).add (ih i (j+1) (by omega) (by omega))

theorem Models.mul (hp : Models Δ π s n p a) (hq : Models Δ π s n q b) :
    Models Δ π s n (Jet.mul p q) (a*b) := fun i hi => product_val h hp hq i 0 0 hi hi

theorem Models.power (hp : Models Δ π s n p a) (k : ℕ) :
    Models Δ π s n (Jet.power p k) (a^k) := by
  induction k with
  | zero => simpa only [Jet.power,pow_zero,Int.cast_one] using (Models.num (Δ := Δ) (π := π)
      (n := n) (s := s) 1)
  | succ k ih =>
    cases k with
    | zero => rw [Nat.zero_add,Jet.power,pow_one]; exact hp
    | succ k => rw [Jet.power,pow_succ]; exact ih.mul h hp

end
end QS.IndependentClock.Horizon.Fiber.Jet
