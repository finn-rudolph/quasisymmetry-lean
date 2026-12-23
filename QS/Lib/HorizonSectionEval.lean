module

public import QS.Lib.HorizonSectionJet
public import QS.Lib.HorizonSectionFlow

/-! Evaluate the given rows and the polynomial vector field on jets.
Applying the product rule before projecting is essential. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber.Jet

open ActiveClock Packed Cert Pole.Formula

noncomputable section

abbrev Points := ℕ → Series

def form (Y : Points) : Term → Series
  | .c n => num n
  | .v i => Y i
  | .plus p q => add (form Y p) (form Y q)
  | .times p q => mul (form Y p) (form Y q)
  | .sq p => mul (form Y p) (form Y p)

/-- The first k digits of one monomial. -/
def mon (Y : Points) (m : ℕ) : ℕ → Series
  | 0 => num 1
  | k+1 => bif Nat.beq (digit m k) 0 then mon Y m k
            else mul (mon Y m k) (power (Y k) (digit m k))

def term (Y : Points) (t : ℤ × ℕ) : Series :=
  bif Nat.blt t.2 (256^49) then mul (num t.1) (mon Y t.2 49) else fun _ => pad

def row (Y : Points) (f : Packed) : Series := fun n =>
  collect (f.terms.map fun t => term Y t n)

variable {R S : Type*} [CommRing R] [CommRing S] {s : ℕ → S} {X : ℕ → R}
  {Δ : Derivation ℤ R R} {π : R →+* S} {n : ℕ} {Y : Points}
  (h : Cut s) (hy : ∀ i, Models Δ π s n (Y i) (X i))
include h hy

theorem form_val (p : Term) : Models Δ π s n (form Y p) (value X p) := by
  induction p with
  | c z => exact Models.num z
  | v i => exact hy i
  | plus _ _ ha hb => exact ha.add hb
  | times _ _ ha hb => exact ha.mul h hb
  | sq _ ha => rw [value,pow_two]; exact ha.mul h ha

theorem mon_val (m k : ℕ) :
    Models Δ π s n (mon Y m k) (∏ i ∈ Finset.range k, X i ^ digit m i) := by
  induction k with
  | zero =>
    simpa only [mon,Finset.range_zero,Finset.prod_empty,Int.cast_one] using
      (Models.num (Δ := Δ) (π := π) (s := s) (n := n) 1)
  | succ k ih =>
    rw [mon,Finset.prod_range_succ]
    cases he : Nat.beq (digit m k) 0
    · exact ih.mul h ((hy k).power h _)
    rw [Nat.beq_eq.mp he,pow_zero,mul_one]
    exact ih

private theorem term_val (t : ℤ × ℕ) :
    Models Δ π s n (term Y t) ((t.1:R)*mono X t.2) := by
  unfold term
  cases ht : Nat.blt t.2 (256^49)
  · exact fun _ _ => gives_pad _ _
  have hm : mono X t.2 = ∏ i ∈ Finset.range 49, X i ^ digit t.2 i := by
    rw [mono_eq_prod X (le_max_right 49 t.2)]
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_left _ _))
    intro i _ hi
    have hl : 49 ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
    have hl' : t.2 < 256^i := lt_of_lt_of_le (Nat.blt_eq.mp ht)
      (Nat.pow_le_pow_right (by decide) hl)
    simp [digit,Nat.div_eq_of_lt hl']
  rw [hm]
  exact (Models.num t.1).mul h (mon_val h hy _ _)

theorem row_val (p : Packed) : Models Δ π s n (row Y p) (val X p) := by
  unfold row val
  generalize p.terms = l
  induction l with
  | nil =>
    intro i _
    rw [eval_nil,Function.iterate_fixed (map_zero Δ),map_zero]
    exact gives_zero _
  | cons t l ih =>
    rw [eval_cons]
    intro i hi ho
    have hv := (term_val h hy t).add ih i hi
    rw [collect_val ho,List.map_cons,List.map_cons,List.sum_cons]
    have hm : (collect (l.map fun t => term Y t i)).ok = true := (Bool.and_eq_true_iff.mp ho).2
    rw [← collect_val hm]
    unfold val
    rw [← eval_addP]
    exact hv ho

end
end QS.IndependentClock.Horizon.Fiber.Jet
