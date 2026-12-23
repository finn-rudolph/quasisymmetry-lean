module

public import QS.Lib.ClockQuadraticExample
import Mathlib.Tactic.Ring

/-! Why the specialized calculation proves P5. First remove pairs of z
by the energy relation on the conic. The only other reductions are the
two reciprocal identities and polynomial division at the root t. -/

public section

namespace QS.ClockQuadraticExample

open Cert PressureInput QuarticExample

variable {x : ℕ → ℝ → ℝ} {y : ℕ → ℝ} {l : ℝ}

private theorem lowerTerm_ok (h : y 6 ^ 2 = eval y energy) (c : ℤ) (m : ℕ) :
    eval y (lowerTerm c m) = (c : ℝ) * mono y m := by
  unfold lowerTerm
  dsimp only
  split
  · rename_i hg
    let r := m - (256^6 + 256^6)
    have hr : r + 256^6 + 256^6 = m := hg.1
    have hd : digit r 6 < 254 := hg.2.1
    have hd' : digit (r + 256^6) 6 < 255 := by rw [digit_add_unit]; omega
    rw [eval_shiftP _ _ _ _ (fun t ht i => lt_of_le_of_lt
        (Nat.add_le_add_left (digit_le_orAll ht i) _) (noCarry_spec hg.2.2 i)), ← h]
    conv_rhs => rw [← hr, mono_add_unit _ _ _ hd', mono_add_unit _ _ _ (by omega : digit r 6 < 255)]
    ring
  · simp

private theorem lower_ok (h : y 6 ^ 2 = eval y energy) (p : CPoly) :
    eval y (lower p) = eval y p := by
  rw [lower, eval_sumAll]
  induction p with
  | nil => simp
  | cons t p ih => rw [List.map_cons, sumEval_cons, ih, lowerTerm_ok h, eval_cons]

theorem simplify_ok (hg : x 0 l * x 1 l = 1 ∧ x 2 l * x 3 l = 1)
    (he : x 6 l ^ 2 = val x l energy) (n : ℕ) (p : CPoly) :
    val x l (simplify n p) = val x l p := by
  induction n generalizing p with
  | zero => exact val_redP hg p
  | succ n ih =>
    rw [simplify, ih, val_redP hg]
    exact lower_ok he p

/-- Sufficient substitution facts for one arclength point. -/
structure Specializes (x : ℕ → ℝ → ℝ) (l : ℝ) (y : ℕ → ℝ) : Prop where
  energy_eq : x 6 l ^ 2 = val x l energy
  root : (Input.constant : ℝ) + eval y Input.tail = 0
  assignment : ∀ i, (assign i).Represents y (x i l)

variable {d : PressureData} {m : ℕ} {a : OTab}

private theorem columns_ok (hi : InsOk x Set.univ d 4 inputs) (hs : Specializes x l y)
    (ht : Rep x Set.univ m (Pressure.terminal d (Pressure.shape d m) m) a)
    (hc : columns m a = true) (i : ℕ) (hi' : i < m) : Pressure.C d m i l = 0 := by
  rcases a with _ | ⟨N,T⟩
  · simp [columns] at hc
  simp only [columns, Bool.and_eq_true, Bool.not_eq_true'] at hc
  have hn : N ≠ 0 := fun h => by simp [h] at hc
  have hz := Scaled.check_ok hs.assignment (by decide : Input.constant ≠ 0) hs.root
    (List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi'))
  rw [Rep] at ht
  have hv := ht l (Set.mem_univ _) (m-1-i) i (by omega)
  rw [MvPolynomial.coeff_C_mul, coeff_evl, coeff_tpoly,
    ← simplify_ok (hi.env.guards l (Set.mem_univ _)) hs.energy_eq 5] at hv
  exact (mul_eq_zero.mp (hv.trans hz)).resolve_left (by exact_mod_cast hn)

theorem p5_of_check (hi : InsOk x Set.univ d 4 inputs) (hr : d.RiccatiOn Set.univ)
    (hs : ∀ l, ∃ y, Specializes x l y) (hc : check = true) : Pressure.P5 d Set.univ := by
  have i2 := hi.mono (k := 2) (by decide) (by decide)
  have i3 := hi.mono (k := 3) (by decide) (by decide)
  have s2 := rep_adv i2 (rep_leading i2) le_rfl (by decide) (by decide)
  have s3 := rep_adv i3 s2 le_rfl (by decide) (by decide)
  have s4 := rep_adv hi s3 le_rfl (by decide) (by decide)
  have t2 := rep_terminal i2 (s2.mono (by decide)) le_rfl (by decide)
  have t3 := rep_terminal i3 (s3.mono (by decide)) le_rfl (by decide)
  have t4 := rep_terminal hi (s4.mono (by decide)) le_rfl (by decide)
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨hc2, hc3⟩, hc4⟩ := hc
  refine ⟨⟨hr, fun l _ => ?_⟩, fun l _ => ?_⟩
  · obtain ⟨y, hy⟩ := hs l
    have c2 := columns_ok hi hy t2 hc2
    have c3 := columns_ok hi hy t3 hc3
    exact ⟨by rw [Pressure.Q, c2 0 (by decide), mul_zero], c3 2 (by decide),
      by rw [Pressure.Q, c3 0 (by decide), mul_zero]⟩
  · obtain ⟨y, hy⟩ := hs l
    have c4 := columns_ok hi hy t4 hc4
    exact ⟨c4 2 (by decide), c4 3 (by decide), by rw [Pressure.Q, c4 0 (by decide), mul_zero]⟩

end QS.ClockQuadraticExample
