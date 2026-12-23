module

public import QS.Lib.ClockMixedPoleWaves

/-! No assumption on the free first harmonic of row 3 or quartic
profiles. Their slots are absent from all three packed input rows. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Transform

open ActiveClock Slice Cert RowLift

def clean (t : ℤ × ℕ) : Bool :=
  Nat.beq (digit t.2 23) 0 && Nat.beq (digit t.2 31) 0 &&
  Nat.beq (digit t.2 32) 0 && Nat.beq (digit t.2 33) 0 &&
  Nat.beq (digit t.2 34) 0 && Nat.beq (digit t.2 38) 0

theorem clean_Q : jet_Q2_0.all clean = true := by decide +kernel

theorem clean_C : jet_C_0.all clean = true := by decide +kernel

theorem clean_M : jet_M_0.all clean = true := by decide +kernel

theorem clean_digit {t : ℤ × ℕ} (ht : clean t = true) {i : ℕ} (hi : skip i) :
    digit t.2 i = 0 := by
  simp only [clean,Bool.and_eq_true,Nat.beq_eq] at ht
  have he : i = 23 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 38 := by
    unfold skip at hi
    omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

variable {s : Parameters} {j : JetData} {m : ℕ} {l : CPoly} {d : ℤ}

theorem row_eq (v : s.Valid) (j : JetData) (d : ℤ) (hl : l.all clean = true) :
    pull s (row d j.h (j.slots s) l) =
      row d (move s j).h (s.scale.slots (move s j)) l := by
  induction l with
  | nil => exact map_zero _
  | cons t l ih =>
    obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp hl
    have hp : pull s (∏ i ∈ Finset.range 39, j.slots s i ^ digit t.2 i) =
        ∏ i ∈ Finset.range 39, s.scale.slots (move s j) i ^ digit t.2 i := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [map_pow]
      by_cases hu : skip i
      · rw [clean_digit ht hu,pow_zero,pow_zero]
      rw [slot v j (Finset.mem_range.mp hi) hu]
    specialize ih hl
    unfold row at ih ⊢
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,map_add,ih,
      map_mul,map_mul,map_intCast,hp,map_pow,h]

theorem row_dvd (v : s.Valid) (hl : l.all clean = true)
    (ht : Polynomial.X^(m+1) ∣ row d j.h (j.slots s) l) :
    Polynomial.X^(m+1) ∣ row d (move s j).h (s.scale.slots (move s j)) l := by
  rw [← row_eq v j d hl]
  exact carry s ht

end QS.ClockCurve.Curve.Mixed.Transform
