module

public import QS.Proofs.TransverseAlgCancel
import QS.Proofs.TransverseInvCorrect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Grading only needs to give a differential embedding of the seven-coordinate orbit field.
Transport the original equations before correcting the rows, avoiding a second calculation of
Q,C,M,N. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

open QS.MomentField

variable [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F] [CharZero F⸨X⸩]

theorem log_support (L : Derivation ℂ F F) (a : F⸨X⸩) :
    (delta L a).support ⊆ a.support := by
  intro i hi
  rw [HahnSeries.mem_support,coeff_delta] at hi
  rw [HahnSeries.mem_support]
  exact fun e => hi (by simp [e])

theorem log_rule (L : Derivation ℂ F F) : IsRealDeriv (delta L) := by
  constructor
  · intro a b
    ext i
    simp only [coeff_delta,coeff_add,map_add]
    ring
  · intro a b
    ext i
    rw [coeff_delta,coeff_add,coeff_mul_left' a.isPWO_support (log_support L a),
      coeff_mul_right' b.isPWO_support (log_support L b),coeff_mul,Finset.mul_sum,
      map_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨m,n⟩ ht
    rw [Finset.mem_antidiagonal] at ht
    have e : m+n=i := ht.2.2
    simp only [← e,Int.cast_add,coeff_delta,L.leibniz,smul_eq_mul]
    ring
  · intro a
    ext i
    rw [coeff_delta,HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C]
    by_cases hi : i=0
    · subst i
      simp [log_real]
    simp [hi]

theorem Frame.deriv (w : Frame F) (c : Profile) : IsRealDeriv (w.state c).D := by
  have d := log_rule w.L
  constructor
  · intro a b
    simp only [state,d.add,mul_add]
  · intro a b
    simp only [state,d.mul]
    ring
  · intro a
    simp only [state,d.const,mul_zero]

theorem reflect_system {R S : Type} [Field R] [Field S] [Algebra ℝ R] [Algebra ℝ S]
    {x : Jet R} {y : Jet S} {φ : R →ₐ[ℝ] S} (h : Maps φ x y) (e : System y) :
    System x := by
  have inj : Function.Injective φ := φ.injective
  refine ⟨⟨?_,?_,?_,?_⟩,h.c.symm ▸ e.gauge,?_,?_,?_,?_,?_,?_⟩
  all_goals apply inj
  · rw [map_mul,h.K,h.r,map_one,e.unit]
  · rw [h.D,h.K,map_mul,map_mul,map_ofNat,h.K,map_sub,h.p,h.X,e.dK]
  · rw [h.D,h.r,map_neg,map_mul,map_mul,map_ofNat,h.r,map_sub,h.p,h.X,e.dr]
  · rw [h.D,h.X,map_sub,map_add,map_mul,map_mul,map_ofNat,map_pow,map_pow,h.X,h.r,h.T,e.dX]
  · rw [h.R20,e.row20,map_zero]
  · rw [h.R32,e.row32,map_zero]
  · rw [h.R30,e.row30,map_zero]
  · rw [h.R43,e.row43,map_zero]
  · rw [h.R42,e.row42,map_zero]
  · rw [h.R40,e.row40,map_zero]

variable [CharZero LField] {z : Jet LField}

/-- The orbit and its natural inclusion into the Laurent series field
at the given Taylor center. -/
def restriction (h : Correct z) (hc : IsDerivOn z.orbit z.D) : Jet z.orbit where
  c := z.c
  D a := ⟨z.D a, hc.mem _ a.property⟩
  K := ⟨z.K, IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])⟩
  r := ⟨z.r, by
    rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
      (h.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).symm)]
    exact inv_mem (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states]))⟩
  X := ⟨z.X, IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])⟩
  p := ⟨z.p, IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])⟩
  T := ⟨z.T, IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])⟩

theorem inclusion (h : Correct z) (hc : IsDerivOn z.orbit z.D) :
    Maps z.orbit.toSubalgebra.val (restriction h hc) z :=
  ⟨rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem transport {h : Correct z} {hc : IsDerivOn z.orbit z.D}
    {w : Frame F} {φ : z.orbit →ₐ[ℝ] F⸨X⸩}
    (f : Maps φ (restriction h hc) (w.state z.c)) : Rows w z.c := by
  have s := f.system (reflect_system (inclusion h hc) h.system)
  have g : (w.state z.c).G ≠ 0 := by
    rw [Jet.G,← f.p,← f.T,← map_pow,← map_pow,← map_add]
    exact (map_ne_zero φ).mpr fun e => h.spin (congrArg Subtype.val e)
  have t := Flow.correct ⟨s.toRates,w.deriv z.c⟩ s g
  exact ⟨h.system.gauge,s.dX,t.Q,t.C,t.M,t.N⟩

end

end QS.RankTransverse.V.Fast
