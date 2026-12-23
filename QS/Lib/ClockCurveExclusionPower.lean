module

public import QS.Lib.ClockCurveExclusionPlace
public import QS.Lib.ParticularConicCurve
public import QS.Lib.MomentFieldLocal
import QS.Lib.MomentFieldPowerPlace
import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Power rule and residue at an arbitrary logarithmic place. Apply the local power rule in a
finitely generated field for each element tested. This avoids imposing any ramification bound
on the input series. -/

@[expose] public section

namespace QS.ClockCurve

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField
open ParticularConic (constants ii complexIn D)

noncomputable section

variable {z y : Ser}

theorem constants_real {a : Ser} (ha : a ∈ adjoin ℝ ({ii} : Set Ser)) :
    ∃ t : ℂ, a = c t := by
  have hd := constants.deriv.eq_zero_of_mem_adjoin
    (S := ({ii} : Set Ser)) (by rintro _ rfl; exact constants.deriv_I) ha
  exact ⟨_, (derivative_eq_zero_iff _).mp hd⟩

theorem Place.triv_real (v : Place) (a : Ser)
    (ha : a ∈ adjoin ℝ ({ii} : Set Ser)) (hn : a ≠ 0) : v.o a = 0 := by
  obtain ⟨t, rfl⟩ := constants_real ha
  exact v.trivial _ ((map_ne_zero c).mp hn)

/-- Transport algebraicity across the two copies of ℂ(z).
The coefficient map is literally inclusion on underlying series. -/
theorem algebraic_real (hy : IsAlgebraic (adjoin ℂ {z}) y) :
    IsAlgebraic (adjoin ℝ {ii,z}) y := by
  let B := adjoin ℝ ({ii,z} : Set Ser)
  have hin {x : Ser} (h : x ∈ adjoin ℂ {z}) : x ∈ B := by
    induction h using IntermediateField.adjoin_induction with
    | mem b hb => exact subset_adjoin _ _ (Set.mem_insert_of_mem _ hb)
    | algebraMap a => exact complexIn (subset_adjoin _ _ (Set.mem_insert _ _)) a
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
    | inv _ _ ha => exact inv_mem ha
  let j : adjoin ℂ ({z} : Set Ser) →+* B :=
    { toFun := fun a => ⟨a.val, hin a.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hq⟩ := hy
  refine ⟨p.map j, (Polynomial.map_ne_zero_iff j.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hq

def hull (z y : Ser) := adjoin ℝ ({y,ii,z} : Set Ser)

theorem hull_alg (hy : IsAlgebraic (adjoin ℂ {z}) y) :
    ∀ f ∈ hull z y, IsAlgebraic (adjoin ℝ {ii,z}) f := by
  apply algebraic_adjoin_le
  rintro a (rfl | ha)
  · exact algebraic_real hy
  · exact algebraic_of_mem (subset_adjoin ℝ _ ha)

/-- Existence of a finite value. The place may be trivial on smaller
subfields, but it must see at least the parameter or y. -/
theorem Place.residue (v : Place) (hy : IsAlgebraic (adjoin ℂ {z}) y)
    (hm : y ∈ v.reg) (hz : z ≠ 0) (hv : v.o z ≠ 0) :
    ∃ t : ℂ, v.small (y - c t) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hi : ii ∈ hull z y := subset_adjoin _ _ (by simp)
  have hz' : z ∈ hull z y := subset_adjoin _ _ (by simp)
  have hfg : ∃ S : Set Ser, S.Finite ∧ hull z y = adjoin ℝ S :=
    ⟨{y,ii,z}, by simp, rfl⟩
  obtain ⟨τ,hτ,hτ0,hpos,hdisc⟩ := exists_uniformizer constants.deriv constants.deriv_I
    hi hfg (hull_alg hy) v.law v.triv_real ⟨z,hz',hz,hv⟩
  obtain ⟨a,ha,hsmall⟩ := exists_residue constants.I_sq hi (hull_alg hy) v.law v.triv_real
    hτ hτ0 hpos hdisc y (subset_adjoin _ _ (Set.mem_insert _ _)) hm
  obtain ⟨t, rfl⟩ := constants_real ha
  exact ⟨t, Higher.of_ge hsmall hpos⟩

theorem hull_closed {μ : ℂ} (hz : D z = c μ * z)
    (hy : IsAlgebraic (adjoin ℂ {z}) y) :
    ∀ f ∈ hull z y, D f ∈ hull z y := by
  let A := adjoin ℝ ({ii,z} : Set Ser)
  have he : A ≤ hull z y :=
    adjoin_le_iff.mpr ((Set.subset_insert _ _).trans (subset_adjoin _ _))
  have hR (r : ℝ) : D (algebraMap ℝ Ser r) ∈ hull z y := by
    rw [constants.deriv.const]; exact zero_mem _
  have hD : ∀ f ∈ ({ii,z} : Set Ser), D f ∈ hull z y := by
    rintro _ (rfl | hf)
    · rw [constants.deriv_I]; exact zero_mem _
    · rw [Set.mem_singleton_iff.mp hf, hz]
      have hm := he (complexIn (subset_adjoin ℝ _ (Set.mem_insert _ _)) μ)
      rw [algebraMap_C] at hm
      exact mul_mem hm (he (subset_adjoin _ _ (by simp)))
  refine laurentD.adjoin_mem le_rfl hR ?_
  rintro _ (rfl | hf)
  · exact laurentD.algebraic_mem he (laurentD.adjoin_mem he hR hD)
      (subset_adjoin _ _ (Set.mem_insert _ _)) (algebraic_real hy)
  · exact hD _ hf

theorem Place.log_rule (v : Place) {μ : ℂ} (hz : D z = c μ * z)
    (hμ : μ ≠ 0) (hn : z ≠ 0) (hv : v.o z ≠ 0) (hy : IsAlgebraic (adjoin ℂ {z}) y) :
    ∃ (a : Ser) (σ : ℚ), IsPowerRule v.o D (hull z y) a 0 σ := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hi : ii ∈ hull z y := subset_adjoin _ _ (by simp)
  have hz' : z ∈ hull z y := subset_adjoin _ _ (by simp)
  have hfg : ∃ S : Set Ser, S.Finite ∧ hull z y = adjoin ℝ S :=
    ⟨{y,ii,z}, by simp, rfl⟩
  have hd : D z ≠ 0 := hz.symm ▸ mul_ne_zero ((map_ne_zero c).mpr hμ) hn
  obtain ⟨a,θ,σ,hh⟩ := exists_power_rule constants.deriv constants.I_sq constants.deriv_I
    hi hfg (hull_closed hz hy) hz' hd (hull_alg hy) v.law v.triv_real ⟨z,hz',hn,hv⟩
  have he := (hh.ord_deriv v.law v.triv_real hz' hn hv).2
  rw [hz, v.law.mul _ _ ((map_ne_zero c).mpr hμ) hn, v.trivial μ hμ] at he
  have h0 : θ = 0 := by linarith
  subst θ
  exact ⟨a, σ, hh⟩

theorem Place.log_bound (v : Place) {μ : ℂ} (hz : D z = c μ * z)
    (hμ : μ ≠ 0) (hn : z ≠ 0) (hv : v.o z ≠ 0) (hy : IsAlgebraic (adjoin ℂ {z}) y)
    {t : ℚ} (h : OrdGe v.o y t) : OrdGe v.o (D y) t := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨a, σ, hh⟩ := v.log_rule hz hμ hn hv hy
  simpa using hh.ordGe_deriv v.law v.triv_real constants.deriv.zero
    (subset_adjoin _ _ (Set.mem_insert _ _)) h

end

end QS.ClockCurve
