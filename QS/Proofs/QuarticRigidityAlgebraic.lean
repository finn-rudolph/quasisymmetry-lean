module

public import QS.Proofs.QuarticRigidityEliminate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Algebraicity at constant curvature, even across zeros of T. The pressure rows give polynomials
of degrees 3 and 4 in U = DT. Clear powers of T before differentiating the cubic. This changes
the second polynomial only by a multiple of the first and a monomial factor. Use
pseudo-division, tracking the nonzero weighted coefficients along x = Z², T = Z. No arc
continuation or complexification enters here. -/

public section

namespace QS.Quartic

open QS.Cert PressureInput Tables Face

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

namespace Tables

theorem flow_rows (h : FixedK d J k) :
    (∀ l ∈ J, val (coords d (jets d)) l flowR = 0) ∧
    (∀ l ∈ J, val (coords d (jets d)) l flowS = 0) := by
  have e := jet_env h
  have hq : ∀ l ∈ J, val (coords d (jets d)) l jq2 = 0 := by
    intro l hl
    rw [jq2_val h l hl, (h.rows.1.2 l hl).1, mul_zero]
  have h1 := deriv_vanishes e dq_step dq_supp hq
  have h2 := deriv_vanishes e ddq_step ddq_supp h1
  have hr : ∀ l ∈ J, val (coords d (jets d)) l flowR = 0 := by
    intro l hl
    have hu := jc32_val h l hl
    rw [(h.rows.1.2 l hl).2.1, mul_zero] at hu
    have hg := e.guards l hl
    have hki := guard_eval (v := fun i => coords d (jets d) i l) hg.1 hg.2
    exact flowR_zero hu (h2 l hl) (h1 l hl) (hq l hl) hki.1 hki.2
  have h3 := deriv_vanishes e dr_step dr_supp hr
  refine ⟨hr, ?_⟩
  intro l hl
  have hg := e.guards l hl
  have hki := guard_eval (v := fun i => coords d (jets d) i l) hg.1 hg.2
  exact flowS_zero (h3 l hl) (hq l hl) hki.1 hki.2

theorem flow_read (h : FixedK d J k) {N D : ℕ} {p : CPoly} (hb : bounded p N D = true) (hd : D ≤ 4)
    (hz : ∀ l ∈ J, val (coords d (jets d)) l p = 0) (l : ℝ) (hl : l ∈ J) :
    Face.read p (center d k 0) (d.x l) (d.Yc l) (deriv d.Yc l) = 0 := by
  refine Eq.trans ?_ (hz l hl)
  symm
  apply eval_read hb hd
  intro t ht
  let v := fun i : ℕ => if i = 5 then deriv d.Yc l else center d k 0 i
  have hu : mono v t.2 = mono (center d k 0) t.2 * deriv d.Yc l ^ digit t.2 5 := by
    have he : mono v t.2 = mono (center d k 0) t.2 * deriv d.Yc l ^ digit t.2 5 *
        (1 : ℝ) ^ digit t.2 5 := by
      apply Project.mono_mark
      intro i _
      by_cases h5 : i = 5
      · subst i
        have hc : center d k 0 5 = 1 := rfl
        simp [v, hc]
      simp [v, h5]
    simpa only [one_pow, mul_one] using he
  rw [← hu]
  apply Project.mono_mark
  intro i hi
  by_cases h4 : i = 4
  · subst i
    change d.Yc l = 1 * (if (4 : ℕ) = 4 then d.Yc l else 1) * (if (4 : ℕ) = 6 then d.x l else 1)
    simp
  by_cases h6 : i = 6
  · subst i
    change d.x l = 1 * (if (6 : ℕ) = 4 then d.Yc l else 1) * (if (6 : ℕ) = 6 then d.x l else 1)
    simp
  by_cases h5 : i = 5
  · subst i
    simp only [v, ite_true, show ¬(5 : ℕ) = 4 by decide, show ¬(5 : ℕ) = 6 by decide, ite_false, mul_one]
    rfl
  simp only [bounded, List.all_eq_true, decide_eq_true_eq] at hb
  obtain ⟨_, _, ha, hc, hg, hh, hk⟩ := hb t ht
  have hm : ¬(4 ≤ i ∧ i < 12) := by
    rintro ⟨_, _⟩
    interval_cases i <;> contradiction
  have h10 : i ≠ 10 := by omega
  simp only [h4, h6, v, h5, ite_false, mul_one, coords, center, h.const l hl, h10, hm]

end Tables

/-- A nonzero polynomial in x and T satisfied on the entire interval. -/
theorem FixedK.algebraic (h : FixedK d J k) :
    ∃ p : Bi, p ≠ 0 ∧ ∀ l ∈ J, atPoint (d.x l) (d.Yc l) p = 0 := by
  obtain ⟨hr, hs⟩ := flow_rows h
  let v := center d k 0
  refine polynomial_relation (U := deriv d.Yc)
    (flowR_lead0 v rfl rfl rfl) (flowR_lead1 v rfl rfl rfl)
    (flowR_lead2 v rfl rfl rfl) (flowR_lead3 v rfl rfl rfl) ?_
    (flowS_lead0 v rfl rfl rfl) (flowS_lead1 v rfl rfl rfl)
    (flowS_lead2 v rfl rfl rfl) (flowS_lead3 v rfl rfl rfl) (flowS_lead4 v rfl rfl rfl) ?_
  · intro t ht
    have hh := flow_read h flowR_bound (by decide) hr t ht
    unfold Face.read at hh
    rw [layer_big flowR_bound (i := 4) (by decide), map_zero, zero_mul, add_zero] at hh
    exact hh
  · exact flow_read h flowS_bound le_rfl hs

end QS.Quartic
