module

public import QS.Lib.HorizonSectionProjection
import QS.Lib.RowLiftAltLaurent

/-! Interpretation of the fixed projection. The checks use integer
linear combinations of actual vanishing jets. The four leading
relations are needed only modulo E. In the quadratic argument there
is no further deletion of terms after elimination. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open ActiveClock Packed Cert Pole.Formula

variable {R S : Type*} [CommRing R] [CommRing S] {s : ℕ → S}

structure First (s : ℕ → S) : Prop where
  c : s 5 = 0
  w : s 6 = 0
  y : s 7 ^ 2 = 0
  i : s 7 * s 8 = 0
  f : s 7 * s 9 = 0

namespace Test

private theorem dropped (h : First s) {m : ℕ} (hm : linearDrop m = true) :
    mono s m = 0 := by
  simp only [linearDrop,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hm
  rcases hm with (hc|hw)|⟨hy,(hy'|hi)|hf⟩
  · rw [mono_sub_unit s hc.ne',h.c,mul_zero]
  · rw [mono_sub_unit s hw.ne',h.w,mul_zero]
  · rw [(RowLiftAlt.mono_sub_units s _ _ hy').1,h.y,mul_zero]
  · have hm' : digit (m-256^7) 8 ≠ 0 := by
      rw [digit_sub_unit hy.ne',ite_eq_right (by decide)]; exact hi.ne'
    rw [mono_sub_unit s hy.ne',mono_sub_unit s hm',mul_assoc,mul_comm (s 8),h.i,mul_zero]
  have hm' : digit (m-256^7) 9 ≠ 0 := by
    rw [digit_sub_unit hy.ne',ite_eq_right (by decide)]; exact hf.ne'
  rw [mono_sub_unit s hy.ne',mono_sub_unit s hm',mul_assoc,mul_comm (s 9),h.f,mul_zero]

private theorem eliminate_val {p q : Packed} {a : S} (m : ℕ)
    (hp : Gives s p 0) (hq : Gives s q a) :
    Gives s (eliminate m p q) ((pick m p : S) * a) := by
  simpa only [mul_zero,add_zero] using!
    ((num s (pick m p)).mul hq).add ((num s (-(pick m q))).mul hp)

private theorem test_val {p q : Packed} {a : S} {m : ℕ} {drop : ℕ → Bool}
    (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : S))
    (hd : ∀ m, drop m = true → mono s m = 0)
    (hp : Gives s p 0) (hq : Gives s q a) (ht : test drop m p q = true) :
    a = 0 := by
  simp only [test,Bool.and_eq_true,Bool.not_eq_true'] at ht
  have hn : pick m p ≠ 0 := by
    intro he
    have hh := (intIsZero_iff _).mpr he
    rw [ht.1.1] at hh
    contradiction
  have unit : IsUnit (pick m p : S) := by
    generalize pick m p = b at hn ⊢
    cases b with
    | ofNat n =>
      change IsUnit ((n:ℤ):S)
      rw [Int.cast_natCast]
      exact hu _ (fun h => hn (by subst n; rfl))
    | negSucc n =>
      rw [Int.cast_negSucc]
      exact (hu (n+1) (by omega)).neg
  apply unit.mul_left_cancel
  rw [mul_zero,← eliminate_val m hp hq ht.1.2]
  unfold val eval
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨t,hmem,rfl⟩ := List.mem_map.mp hb
  rw [hd t.2 (List.all_eq_true.mp ht.2 t hmem),mul_zero]

variable {Δ : Derivation ℤ R R} {X : ℕ → R} {π : R →+* S}
  (o : System Δ X) (h : Cut s) (he : Matches π X s)
include o h he

theorem sweep_zero (k i : ℕ) (hk : k ≤ 5) (hi : i ≤ 6) : Gives s (sweep k i) 0 := by
  induction k generalizing i with
  | zero => exact residual_zero o h he i hi
  | succ k ih =>
    rw [sweep]
    cases Nat.beq i k
    · simpa only [mul_zero] using! eliminate_val (column k) (ih k (by omega) (by omega))
        (ih i (by omega) hi)
    exact ih i (by omega) hi

variable (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : S))
include hu

theorem first_zero (ht : verify = true) (hf : First s) (i : ℕ) (hi : i < 4) :
    s (i+1) = 0 := by
  simp only [verify,Bool.and_eq_true] at ht
  have hl := List.all_eq_true.mp ht.1.1 i (List.mem_range.mpr hi)
  exact test_val hu (fun _ => dropped hf) (sweep_zero o h he 5 i le_rfl (by omega))
    (var s _) hl

theorem quad_zero (ht : verify = true) :
    value s targetP = 0 ∧ value s targetQ = 0 := by
  simp only [verify,Bool.and_eq_true] at ht
  have aux (i : ℕ) (p : Term) (hi : i ≤ 6) (hc : projected i p = true) :
      value s p = 0 := by
    exact test_val (drop := fun _ => false) hu (by simp)
      (sweep_zero o h he 5 i le_rfl hi) (sound _ p) hc
  exact ⟨aux 5 _ (by decide) ht.1.2,aux 6 _ le_rfl ht.2⟩

end Test
end QS.IndependentClock.Horizon.Fiber
