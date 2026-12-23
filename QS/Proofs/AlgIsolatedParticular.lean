module

public import QS.Proofs.AlgIsolatedFrame
public import QS.Proofs.AlgFastBranchFaces
import QS.Lib.AlgIsolatedSecond
import QS.Proofs.MomentFieldChain

/-! Specialization to the Laurent field at a generic curvature place. -/

public section

namespace QS.Conic20

open ActiveClock ActiveClock.Polar ParticularAlg ParticularAlg.Fast.Branch Pressure
  TaylorField LaurentSeries Spin.Particular RankTransverse.V

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Place (polar h).k (polar h).G}

private theorem higher {f : Germ} (e : v.Small f) : RankTransverse.V.Higher v.o f 0 := by
  rcases e with rfl|e
  · exact ⟨1,by decide,.zero _⟩
  exact ⟨_,e,.of_eq rfl⟩

private theorem fixed {l : ℕ} (hl : l ∈ slow) (h₀ : l ≠ 0) (h₁ : l ≠ 1) :
    laurentD.intDeriv (state h l) = 0 := by
  have hh : ∀ i ∈ slow, i ∈ Symbols.slots ∧ i < 40 := by decide
  obtain ⟨ha,hb⟩ := hh _ hl
  have eq : state h l = lift d s l := by
    rw [lift_spec h.regular h.center h.particular _ ha]
    unfold state phasePoint
    split <;> first | rfl | omega
  rw [eq]
  simp only [slow,List.mem_cons,List.mem_nil_iff,or_false,h₀,h₁,false_or] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [lift,Tilt.initial,Tilt.input,frequency]
    rw [algebraMap_C]
    exact TaylorField.derivative_C _

private theorem inputs (g : Isolated (polar h) v) : Input (state h) laurentD.intDeriv v.o := by
  refine ⟨orbit h,PeriodicMoment.laurent_isComplexConstants.deriv,⟨v.order,?_⟩,
    fun _ hl => v.trivial _ (slow_base h hl),fun _ => fixed,rfl,g.hT⟩
  intro r hr
  apply v.trivial
  · rw [PeriodicMoment.laurent_algebraMap_real,← LaurentSeries.algebraMap_apply]
    exact (base (polar h).k).algebraMap_mem _
  exact (map_ne_zero (algebraMap ℝ Germ)).mpr hr

theorem isolated (g : Isolated (polar h) v) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have a := inputs g
  refine Spin.exclude ?_ a.filtered
  apply a.path.point (higher g.pole)
  · change RankTransverse.V.Higher v.o ((polar h).T⁻¹*(polar h).X) 0
    rw [mul_comm,← div_eq_mul_inv]; exact higher g.x
  · change RankTransverse.V.Higher v.o ((polar h).T⁻¹*(polar h).p) 0
    rw [mul_comm,← div_eq_mul_inv]; exact higher g.p
  · change RankTransverse.V.Higher v.o ((polar h).T⁻¹*(polar h).α) 0
    rw [mul_comm,← div_eq_mul_inv]; exact higher g.a
  · change RankTransverse.V.Higher v.o ((polar h).T⁻¹*(polar h).β) 0
    rw [mul_comm,← div_eq_mul_inv]; exact higher g.b
  change RankTransverse.V.Higher v.o ((polar h).T⁻¹^2*derivative ℂ (polar h).β) 0
  rw [mul_comm,inv_pow,← div_eq_mul_inv]; exact higher g.s

end
end QS.Conic20
