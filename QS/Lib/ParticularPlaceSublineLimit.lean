module

public import QS.Lib.ParticularPlaceSubline
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {a Z : ℂ} {t s : F}

open Face Cert Rows

theorem Face.side_error {p : CPoly} (he : good finiteW flat 4 0 p = true)
    (hk : good (weight 1 0 0) (weight 1 0 1) 3 3 p = true) :
    good jumpW sideW 7 3 p = true := by
  have heq (i : ℕ) (hi : i < 19) : jumpW i = weight 1 0 0 i + finiteW i := by
    interval_cases i <;> rfl
  have hd (m i : ℕ) (hi : i ≤ 19) :
      degN jumpW m i = degN (weight 1 0 0) m i + degN finiteW m i := by
    induction i with
    | zero => simp [degN]
    | succ i ih =>
      simp only [degN, ih (by omega), heq i (by omega)]
      ring
  simp only [good, List.all_eq_true, decide_eq_true_eq] at he hk ⊢
  intro e h
  refine ⟨?_, (hk e h).2⟩
  have ht := (he e h).1
  have hn := (hk e h).1
  have hl : deg jumpW e.2 = deg (weight 1 0 0) e.2 + deg finiteW e.2 := hd e.2 19 le_rfl
  omega

theorem Face.NIdentity.side (hn : NIdentity h u x p Y)
    (l : ∀ c, Chart v t s jumpW sideW (jet h x p Y c) (amplitudes c 1 a (a + 1) Z a 1)) :
    eval (amplitudes u 1 a (a + 1) Z a 1) sideN = 0 := by
  obtain ⟨e, R, he, hk, hz⟩ := hn
  have he' := ((l e).top_limit (side_error he hk)).reg (l e).place
  have hh := (l u).top_limit side_n
  apply hh.unique _ (l u).place
  rw [hz, limit_zero, show (4 : ℤ) = 1 + 3 by decide, zpow_add₀ (l e).ns, zpow_one,
    mul_assoc s, mul_left_comm, mul_comm s]
  exact mul_small he' (l e).ss

end QS.PressurePlace
