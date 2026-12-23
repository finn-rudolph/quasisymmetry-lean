module

public import QS.Proofs.TransverseInvTests

/-! From the individual tests to the smooth alternatives. All orders used for compactness come
from the same ambient Laurent field. An order trivial on the smaller curve requires no local
estimates. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

section

variable [CharZero LField] {z : Jet LField} {J : LField}

theorem Path.ordinary (h : Path z) (hj : J^2 = -1) : Ordinary z := by
  intro o ho hk
  by_cases e : ∃ f ∈ z.curve J, f ≠ 0 ∧ o f ≠ 0
  · obtain ⟨u,θ,σ,p⟩ := h.place hj ho e
    exact h.unit_test p hk
  have a : ∀ f ∈ z.states, OrdGe o f 0 := by
    intro f hf
    by_cases hf' : f = 0
    · exact Or.inl hf'
    have s : insert J z.states ⊆ z.curve J := IntermediateField.subset_adjoin ℝ _
    exact OrdGe.of_eq (not_ne_iff.mp (fun hn => e ⟨f,s (.inr hf),hf',hn⟩))
  exact ⟨a _ (by simp [Jet.states]),a _ (by simp [Jet.states]),a _ (by simp [Jet.states])⟩

theorem Path.conclusion (h : Path z) :
    (z.D z.rad = 0 ∧ z.D z.mom = 0) ∨ Repeated z.K (z.D z.K) := by
  let J := algebraMap ℂ LField Complex.I
  have hj : J^2 = -1 := by dsimp [J]; rw [← map_pow, Complex.I_sq,map_neg,map_one]
  have zeros : Zeros z := by
    intro o ho hk
    obtain ⟨u,θ,σ,p⟩ := h.at_end hj ho hk.ne'
    exact h.zero_test p hk
  have bounded : BoundedTest z := by
    intro o ho hk
    obtain ⟨u,θ,σ,p⟩ := h.at_end hj ho hk.ne
    exact h.bounded_test p hk
  have unbounded : UnboundedTest z := by
    intro o ho hk
    obtain ⟨u,θ,σ,p⟩ := h.at_end hj ho hk.ne
    exact h.unbounded_test p hk
  have hf := finite_of_tests h.spin h.real.1 h.der h.real.2 (h.ordinary hj) zeros bounded unbounded
  rcases end_dichotomy bounded unbounded with slow|⟨y,linear⟩
  · obtain ⟨r,m⟩ := slow.regular hf h.toRates
    exact Or.inl ⟨r.killed h.der,m.killed h.der⟩
  · have m := h.moving hf
    obtain ⟨w,l⟩ := h.common m linear
    exact Or.inr (l.conclusion m linear h.Q)

end

theorem formalMoving : FormalMoving := by
  intro w hw hk
  letI : CharZero LField := charZero_of_injective_algebraMap (algebraMap ℝ LField).injective
  have m := maps_complex hw.diff
  have inj : Function.Injective toLaurent := QS.TaylorField.realToLaurent_injective
  rcases (hw.path hk).conclusion with ⟨rad,mom⟩|⟨r,a,b,e⟩
  · left
    constructor
    · apply inj
      simp only [m.D,Jet.rad,map_add,map_mul,map_pow,m.K,m.X,m.r,map_zero]
      exact rad
    · apply inj
      simp only [m.D,Jet.mom,map_add,map_mul,m.K,m.X,m.p,m.T,map_zero]
      exact mom
  · right
    refine ⟨r,a,b,inj ?_⟩
    simp only [map_pow,map_mul,map_add,map_sub,m.D,m.K,AlgHom.commutes]
    exact e

end

end QS.RankTransverse.V
