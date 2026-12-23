module

public import QS.Lib.ActiveClockFieldPrincipal
public import QS.Lib.ActiveClockFieldControl
import Mathlib.Tactic.Ring

/-! The top two weight layers with remainder in any subring containing the scaled state. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Cert Packed RowLift MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {e : K} {R : Subring K}
  {q : Packed} {n : ℕ} {is : List ℕ}

def Contains (R : Subring K) (z : ℕ → K) (is : List ℕ) := ∀ i ∈ is, z i ∈ R

theorem term_mem {z : ℕ → K} (hz : Contains R z is) (h : uses q is = true)
    {a : ℤ × ℕ} (ha : a ∈ q.terms) : (a.1 : K) * mono z a.2 ∈ R := by
  apply R.mul_mem (intCast_mem R _)
  unfold mono
  apply R.prod_mem
  intro i _
  by_cases hi : digit a.2 i = 0
  · rw [hi, pow_zero]; exact R.one_mem
  exact pow_mem (hz i (suppOk_spec h i (term_support ha hi))) _

theorem piece_mem {z : ℕ → K} (hz : Contains R z is) (h : uses q is = true) (n : ℕ) :
    val z (piece q n) ∈ R := by
  unfold val eval
  apply R.list_sum_mem
  intro t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact term_mem hz h (List.mem_filter.mp ha).1

theorem scaled_expansion (he : e ∈ R) (hz : Contains R (scaled e x) is)
    (h : uses q is = true) (hl : limit q (n+1) = true) :
    ∃ a ∈ R, e ^ (n+1) * val x q = val (scaled e x) (piece q (n+1)) +
      e * val (scaled e x) (piece q n) + e ^ 2 * a := by
  have hh : ∀ s ∈ q.terms, weight s.2 ≤ n+1 ∧ (s.1 : K) * mono (scaled e x) s.2 ∈ R := by
    intro s hs
    exact ⟨Nat.ble_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).2 s hs),
      term_mem hz h hs⟩
  change ∃ a ∈ R, e ^ (n+1) * eval x q.terms =
    eval (scaled e x) (q.terms.filter fun b => Nat.beq (weight b.2) (n+1)) +
    e * eval (scaled e x) (q.terms.filter fun b => Nat.beq (weight b.2) n) + e ^ 2 * a
  clear h hl hz
  generalize q.terms = l at *
  induction l with
  | nil => exact ⟨0, R.zero_mem, by simp⟩
  | cons s l ih =>
    obtain ⟨ht, hm⟩ := hh s List.mem_cons_self
    obtain ⟨b, hb, heq⟩ := ih fun t h => hh t (List.mem_cons_of_mem _ h)
    rw [eval_cons, mul_add, heq, List.filter_cons, List.filter_cons]
    rcases ht.eq_or_lt with h₁ | h₁
    · refine ⟨b, hb, ?_⟩
      rw [h₁, Nat.beq_refl, ite_eq_left rfl, ite_eq_right (fun h =>
        (Nat.succ_ne_self n) (Nat.eq_of_beq_eq_true h)), eval_cons, mono_scaled, h₁]
      ring
    rw [ite_eq_right (fun h => h₁.ne (Nat.eq_of_beq_eq_true h))]
    rcases (Nat.le_of_lt_succ h₁).eq_or_lt with h₂ | h₂
    · refine ⟨b, hb, ?_⟩
      rw [h₂, Nat.beq_refl, ite_eq_left rfl, eval_cons, mono_scaled, h₂, pow_succ]
      ring
    rw [ite_eq_right (fun h => h₂.ne (Nat.eq_of_beq_eq_true h))]
    refine ⟨e ^ (n - 1 - weight s.2) * ((s.1 : K) * mono (scaled e x) s.2) + b,
      R.add_mem (R.mul_mem (pow_mem he _) hm) hb, ?_⟩
    have hw : e ^ (n+1) = e ^ (n - 1 - weight s.2) * e ^ weight s.2 * e ^ 2 := by
      rw [← pow_add, ← pow_add, show n - 1 - weight s.2 + weight s.2 + 2 = n + 1 by omega]
    rw [hw, mono_scaled]
    ring

theorem scaled_mem (he : e ∈ R) (hz : Contains R (scaled e x) is)
    (h : uses q is = true) (hl : limit q (n+1) = true) : e ^ (n+1) * val x q ∈ R := by
  obtain ⟨a, ha, hh⟩ := scaled_expansion he hz h hl
  rw [hh]
  exact R.add_mem (R.add_mem (piece_mem hz h _) (R.mul_mem he (piece_mem hz h _)))
    (R.mul_mem (pow_mem he _) ha)

variable {δ : Derivation ℤ K K}

theorem Orbit.scaled_pivots (h : Orbit x δ) (he : e ∈ R)
    (hz : Contains R (scaled e x) ratesState) : Contains R (scaled e x) pivotState := by
  intro i hi
  simp only [pivotState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | hi
  · unfold scaled
    rw [← h.L_val L_ok]
    exact scaled_mem (n := 0) he hz flow_support.1 polar_limits.1
  · unfold scaled
    rw [← h.B_val B_ok]
    exact scaled_mem (n := 1) he hz flow_support.2.1 polar_limits.2
  · exact hz _ hi

theorem Orbit.scaled_quad (h : Orbit x δ) (he : e ∈ R)
    (hz : Contains R (scaled e x) ratesState) : Contains R (scaled e x) quadState := by
  have hp := h.scaled_pivots he hz
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · unfold scaled
    rw [← h.DL_val]
    exact scaled_mem (n := 1) he hp flow_support.2.2.2.2 flow_support.2.2.2.1
  · exact hp _ hi

theorem Orbit.scaled_frame (h : Orbit x δ) (he : e ∈ R)
    (hz : Contains R (scaled e x) ratesState) : Contains R (scaled e x) allowed := by
  have hq := h.scaled_quad he hz
  intro i hi
  have hall : ∀ j ∈ allowed, j = 47 ∨ j = 48 ∨ j ∈ quadState := by decide +kernel
  rcases hall i hi with rfl | rfl | hi
  · unfold scaled
    rw [← h.DB_val]
    exact scaled_mem (n := 2) he hq DB_check.2.2 DB_check.2.1
  · unfold scaled
    rw [← h.DDL_val]
    exact scaled_mem (n := 2) he hq DDL_check.2.2 DDL_check.2.1
  · exact hq _ hi

end QS.ActiveClock.Polar
