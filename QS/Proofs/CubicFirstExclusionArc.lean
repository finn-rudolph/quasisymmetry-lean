module

public import QS.Defs.PressureClock
import QS.Proofs.QuarticRigidityPhases
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real-interval step for a first cubic. All phases are fixed on the
original interval before choosing any Taylor center. -/

public section

namespace QS

variable {J : Set ℝ} {d : PressureData} {s : ℝ}

/-- Resolve a transported pair in the frame rotating with signed speed m n. -/
theorem TransportPairs.OscillatesOn.phases {c : TransportPairs} {j m : ℕ} {n : ℝ}
    (h : c.OscillatesOn n J j m) (hne : J.Nonempty) (ho : IsOpen J)
    (hj : IsPreconnected J) :
    ∃ A B : ℝ, ∀ l ∈ J,
      c.a j m l = A * Real.cos (m * n * l) - B * Real.sin (m * n * l) ∧
      c.b j m l = B * Real.cos (m * n * l) + A * Real.sin (m * n * l) := by
  have hpair : Quartic.Spin J (m * n) (c.a j m) (c.b j m) := by
    intro l hl
    have ha := (h.1.contDiffAt (ho.mem_nhds hl)).differentiableAt (by simp)
    have hb := (h.2.1.contDiffAt (ho.mem_nhds hl)).differentiableAt (by simp)
    rw [← neg_mul, ← neg_mul, ← (h.2.2 l hl).1, ← (h.2.2 l hl).2]
    exact ⟨ha.hasDerivAt, hb.hasDerivAt⟩
  have hframe : Quartic.Spin J (m * n) (fun l => Real.cos (m * n * l))
      (fun l => Real.sin (m * n * l)) := by
    intro l _
    have hd : HasDerivAt (fun t : ℝ => m * n * t) (m * n) l := by
      simpa only [mul_one] using (hasDerivAt_id' l).const_mul (m * n)
    exact ⟨by simpa only [neg_mul, mul_neg, mul_comm] using hd.cos,
      by simpa only [mul_comm] using hd.sin⟩
  exact hframe.phases hpair hne ho hj fun l _ => by
    rw [add_comm, Real.sin_sq_add_cos_sq]
    exact one_ne_zero

/-- A single inactive center suffices because both real components have
the same fixed phases throughout J. -/
theorem PressureData.particularThrough_of_inactive (hr : d.RegularOn J)
    (hj : IsPreconnected J) (hs : s ∈ J) (h : ¬d.ActiveThroughAt s 4) :
    d.ParticularThrough J 4 := by
  intro j m hj4 hm l hl
  obtain ⟨A, B, hAB⟩ := (hr.modes j m hj4 hm).phases ⟨s, hs⟩ hr.isOpen hj
  have hnorm (t : ℝ) (ht : t ∈ J) :
      d.modes.a j m t ^ 2 + d.modes.b j m t ^ 2 = A ^ 2 + B ^ 2 := by
    rw [(hAB t ht).1, (hAB t ht).2]
    calc
      _ = (A ^ 2 + B ^ 2) *
          (Real.sin (m * d.profiles.n * t) ^ 2 + Real.cos (m * d.profiles.n * t) ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hle : d.modes.a j m s ^ 2 + d.modes.b j m s ^ 2 ≤ 0 :=
    le_of_not_gt fun ha => h ⟨j, m, hj4, hm, ha⟩
  rw [hnorm s hs, ← hnorm l hl] at hle
  exact sq_add_sq_eq_zero.mp (le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _)))

namespace Pressure

/-- The particular residual has the opposite sign to the terminal increment.
Only the full C₄₃ identity of P5 is used. -/
theorem P5.cubic_residual (h : P5 d J) (hi : HasIncrementsOn d J) (l : ℝ) (hl : l ∈ J) :
    C (d.without 3) 4 3 l = (d.modes.a 3 1 l - 3 * d.modes.a 3 3 l) / 5 := by
  have he := (hi.cubic l hl).2.2
  rw [deltaC, show 4 - 1 = 3 from rfl, (h.2 l hl).2.1] at he
  linarith only [he]

/-- Both cubic indices are retained, including on the denominator-one branch. -/
theorem P5.cubic_trig (h : P5 d J) (hi : HasIncrementsOn d J) (hr : d.RegularOn J)
    (hne : J.Nonempty) (hj : IsPreconnected J) : IsTrigOn (C (d.without 3) 4 3) J := by
  obtain ⟨a, b, h₁⟩ := (hr.modes 3 1 (by decide) (by unfold TransportPairs.slot; decide)).phases
    hne hr.isOpen hj
  obtain ⟨c, e, h₃⟩ := (hr.modes 3 3 (by decide) (by unfold TransportPairs.slot; decide)).phases
    hne hr.isOpen hj
  refine ⟨d.profiles.n, 3, 0,
    (fun m => if m = 1 then a / 5 else if m = 3 then -3 * c / 5 else 0),
    (fun m => if m = 1 then -b / 5 else if m = 3 then 3 * e / 5 else 0),
    hr.transverse, ?_⟩
  intro l hl
  rw [h.cubic_residual hi l hl, (h₁ l hl).1, (h₃ l hl).1,
    show Finset.Icc 1 (3 : ℕ) = {1, 2, 3} by decide]
  norm_num
  ring

end Pressure

end QS
