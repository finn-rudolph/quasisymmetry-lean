module

public import QS.Proofs.RankMixedJets
public import QS.Statements.RankOneDisk
public import QS.Proofs.RankMixedRows

/-! `NoMovingArc` from the free identities of `RankOneDisk`, the two row evaluations
`Row32Identity`, `ReducedRows` and the algebraic exclusion `MovingArcAlgebra`. On the arc,
`R₂₁ = 0` gives `Q = 0` by `row21_eq_free`, hence `DQ = 0`, and `R₃₂ = 0` gives `Da = φ`. The
prescriptions and reduced rows come from `ReducedRows`. -/

public section

namespace QS.RankMixed

open QS.RankOne

theorem noMovingArc_of_free (free : FreeRows) (r32 : Row32Identity) (red : ReducedRows)
    (alg : MovingArcAlgebra) : NoMovingArc := by
  intro d a b hab hL he reg ric rows hk
  have hJ := reg.isOpen
  have hQ : ∀ l ∈ Set.Ioo a b, Q d l = 0 := fun l hl =>
    (row21_eq_free free d _ hL he reg ric l hl).symm.trans (rows.1 l hl).2.1
  have hQd : ∀ l ∈ Set.Ioo a b, deriv (Q d) l = 0 := fun l hl => by
    rw [(Filter.eventuallyEq_of_mem (hJ.mem_nhds hl) hQ).deriv_eq, deriv_const]
  have hDa : ∀ l ∈ Set.Ioo a b, deriv (RankMixed.a d) l = φ d l := fun l hl => by
    have hr := r32 d _ hL he reg ric (fun t ht => (rows.1 t ht).1) l hl
    rw [(rows.1 l hl).2.2.2.2, hQ l hl, hQd l hl] at hr
    linarith
  have hred := red d _ hL he reg ric (fun t ht => (rows.1 t ht).1) (fun t ht => (rows.1 t ht).2.2.1)
  refine alg d a b hab hL he reg ric hk hQ hDa (fun l hl => (hred l hl).1) fun l hl => ?_
  obtain ⟨_, h31, h42, h43⟩ := hred l hl
  exact ⟨h31 ▸ (rows.1 l hl).2.2.2.1, h42 ▸ (rows.2 l hl).1, h43 ▸ (rows.2 l hl).2⟩

theorem no_moving_arc_free (free : FreeRows) : NoMovingArc :=
  noMovingArc_of_free free row32_identity reduced_rows moving_arc_algebra

end QS.RankMixed
