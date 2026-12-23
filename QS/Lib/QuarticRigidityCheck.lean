module

public import QS.Lib.QuarticRigidityProject
public import QS.Lib.PressureInputTable
import QS.Lib.PressureRowModel

/-! Two reusable implications for integer checks on regular arcs. -/

public section

namespace QS.Quartic

open QS.Cert PressureInput PressureRowModel

theorem vanishes_of_sum {v : ℕ → ℝ} {p : CPoly} {cs : List (CPoly × CPoly)}
    (h : checkSum (([(1, 0)], p) :: cs) = true)
    (he : ∀ c ∈ cs, eval v c.2 = 0) : eval v p = 0 := by
  have hc : (cs.map (fun c => eval v c.1 * eval v c.2)).sum = 0 := by
    clear h
    induction cs with
    | nil => rfl
    | cons t cs ih =>
      rw [List.map_cons, List.sum_cons, he t List.mem_cons_self, mul_zero, zero_add]
      exact ih fun c ht => he c (List.mem_cons_of_mem _ ht)
  have hs := checkSum_sound v _ h
  rw [List.map_cons, List.sum_cons, hc, add_zero] at hs
  simpa only [eval_cons, mono_zero, eval_nil, Int.cast_one, add_zero, one_mul] using hs

theorem deriv_vanishes {x : ℕ → ℝ → ℝ} {J : Set ℝ} {rs : List (ℕ × CPoly)}
    {cs : List ℕ} {P Q : CPoly} {a : ℝ}
    (E : Env x J rs cs) (hc : checkDeriv 0 0 rs P Q = true)
    (hs : QS.RowLift.suppOk (cs ++ rs.map Prod.fst) 64 (orAll P) = true)
    (hv : ∀ l ∈ J, val x l P = a) : ∀ l ∈ J, val x l Q = 0 := by
  have he : ∀ l : J, ev l (eval (fun i => lift J (x i)) P) = (fun _ : ℝ => a) l := fun l => by
    rw [QS.PressureRowModel.map_eval]
    simp only [ev_lift (E.smooth _)]
    exact hv l l.2
  intro l hl
  have h := ev_δ_of (f := fun _ : ℝ => a) E.isOpen he ⟨l, hl⟩
  have hd := QS.RowLift.derivStep _ _ 64 hc hs (fun i => lift J (x i)) (δ E.isOpen)
    (rates_lift E.isOpen E.smooth fun c hh t ht => E.rates c hh t ht)
    (consts_lift E.isOpen E.smooth fun i hi t ht => E.consts i hi t ht)
  rw [← hd, QS.PressureRowModel.map_eval, deriv_const] at h
  simp only [ev_lift (E.smooth _)] at h
  exact h

end QS.Quartic
