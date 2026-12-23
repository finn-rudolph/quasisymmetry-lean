module

public import QS.Lib.ClockCurveExclusionPull
public import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Substituting all Taylor jets into the three identities in ℂ(X). -/

public section

namespace QS.ClockCurve.Rational.Represents

open ActiveClock Cert RowLift Pressure TaylorField

variable {u : Curve} {τ : ℂ} {z : Ser} {h : Eigen τ z} {J : Jets} (e : Represents u h J)
include e

theorem coords {i : ℕ} (hi : i < 38) (h₀ : 2 ≤ i) (hd : i ≠ 23 ∧ i ≠ 24 ∧ (i < 31 ∨ 35 ≤ i)) :
    atPhase h (inputs (params u) τ J i) = jetVars u.d u.s i := by
  by_cases hp : 5 ≤ i ∧ i < 12
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hp.1
    unfold inputs
    rw [ite_eq_left hp,Nat.add_sub_cancel_left,at_iter,e.p,jet_p _ _ l (by omega)]
    exact Tilt.taylor_iter _ _ _
  by_cases hy : 12 ≤ i ∧ i < 19
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hy.1
    unfold inputs
    rw [ite_eq_right hp,ite_eq_left hy,Nat.add_sub_cancel_left,at_iter,e.Y,jet_Y _ _ l (by omega)]
    exact Tilt.taylor_iter _ _ _
  have hconst (x : ℂ) : atPhase h (C₀ x) = c x := at_C h x
  rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨
      i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 35 ∨ i = 36 ∨ i = 37 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hconst u.n).trans (jet_n _ _).symm
  · change atPhase h (C₀ u.n)⁻¹ = _
    rw [map_inv₀,hconst,jet_n_inv]
    rfl
  · exact e.x
  · exact e.a
  · exact e.b
  · exact e.c₂
  · exact e.d
  all_goals
    simp only [inputs,params,jetVars,PressureRowModel.vars]
    norm_num only [and_false, false_and, ↓reduceIte, hconst, taylor_const]

theorem single {m : ℕ} (hv : valid m = true) (i : ℕ) (hi : i < 38) :
    atPhase h (inputs (params u) τ J i) ^ ex m i = jetVars u.d u.s i ^ digit m i := by
  unfold valid at hv
  obtain ⟨_,d₀,d₁,d₂,d₃,d₄,d₅,d₆,d₇⟩ := of_decide_eq_true hv
  unfold ex
  split
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · change atPhase h J.K ^ _ = u.k ^ _
      rw [e.K,Curve.K,← pow_mul,show 2*(digit m 0/2)=digit m 0 by omega]
    · change atPhase h J.K⁻¹ ^ _ = _
      rw [map_inv₀,e.K,Curve.K,← inv_pow,← pow_mul,show 2*(digit m 1/2)=digit m 1 by omega,
        jet_k_inv u.hr u.hs]
      rfl
  · by_cases hd : digit m i = 0
    · rw [hd,pow_zero,pow_zero]
    rw [e.coords hi (by omega) (by
      by_cases h₂ : i = 23
      · exact (hd (h₂ ▸ d₂)).elim
      by_cases h₃ : i = 24
      · exact (hd (h₃ ▸ d₃)).elim
      refine ⟨h₂,h₃,?_⟩
      by_contra! hb
      rcases (show i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with rfl|rfl|rfl|rfl <;>
        contradiction)]

theorem monomial {m : ℕ} (hv : valid m = true) :
    atPhase h (term (inputs (params u) τ J) m) = mono (jetVars u.d u.s) m := by
  have hm : m < 256^38 := (of_decide_eq_true hv).1
  rw [term,map_prod,mono_eq_prod_lt _ hm]
  exact Finset.prod_congr rfl fun i hi => by rw [map_pow,e.single hv _ (Finset.mem_range.mp hi)]

theorem identity {p : CPoly} (hp : allowed p = true) (he : eval (jetVars u.d u.s) p = 0) :
    row (inputs (params u) τ J) p = 0 := by
  apply (atPhase h).injective
  rw [map_zero,← he,row,map_list_sum,List.map_map]
  unfold eval
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [Function.comp_apply,map_mul,map_intCast]
  exact congrArg (fun b : Ser => (a.1 : Ser)*b) (e.monomial (List.all_eq_true.mp hp a ha))

theorem equations : Equations (params u) τ J := by
  have he := reduced u.hr u.hs u.rows (pilot_equations u.hr u.hs
    (pilot_of_active u.hc u.hs u.le_four u.active) u.two_le u.rows)
  exact ⟨e.identity check_QCM.1 he.q,e.identity check_QCM.2.1 he.c,e.identity check_QCM.2.2 he.m⟩

end QS.ClockCurve.Rational.Represents
