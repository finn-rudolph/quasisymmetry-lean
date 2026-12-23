module

public import QS.Lib.ActiveClockFieldLogSplit
public import QS.Lib.MomentFieldValuationPole
public import QS.Lib.ParticularAlgConstants
import QS.Lib.MomentFieldCoefData
import Mathlib.Tactic.Ring

/-! The Euler derivative at infinity of an algebraic function field.
We only extend a valuation and a derivation on fields of characteristic
zero. Ramification enters through rational orders in the Euler rule. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField

noncomputable section

variable {R : Type} [Field R] [Algebra ℂ R] {K : R}

structure Curve (K : R) : Prop where
  trans : Transcendental ℂ K
  alg : ∀ y : R, IsAlgebraic (IntermediateField.adjoin ℂ {K}) y

structure Clock (K : R) (E : Derivation ℂ R R) (o : R → ℚ) : Prop extends Curve K where
  order : IsOrder o
  pole : o K = -1
  trivial : ∀ c : ℂ, c ≠ 0 → o (algebraMap ℂ R c) = 0
  euler : E K = K
  leading : ∀ y : R, y ≠ 0 → Higher o (E y + (o y:R)*y) (o y)

theorem Curve.unique (h : Curve K) {D E : Derivation ℂ R R} (he : D K = E K) : D = E := by
  let k := IntermediateField.adjoin ℂ {K}
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  have h₀ : (D-E) K = 0 := sub_eq_zero.mpr he
  ext y
  have hh := Fast.kill_polynomial h₀ y (minpoly k y)
  have hn : Polynomial.aeval y (Polynomial.derivative (minpoly k y)) ≠ 0 :=
    (minpoly.irreducible (h.alg y).isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval k y)
  rw [minpoly.aeval,map_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hn)

section Construct

variable [Algebra ℝ R] [IsScalarTower ℝ ℂ R] [CharZero R]

abbrev coefficients (R : Type) [Field R] [Algebra ℂ R] [Algebra ℝ R] [IsScalarTower ℝ ℂ R] :=
  (⊥ : IntermediateField ℂ R).restrictScalars ℝ

omit [CharZero R] in
theorem complex_base (K : R) : Extension (coefficients R) K =
    (IntermediateField.adjoin ℂ {K}).restrictScalars ℝ := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro y (hy | hy)
    · subst y
      exact IntermediateField.subset_adjoin ℂ {K} (Set.mem_singleton K)
    exact (show (⊥ : IntermediateField ℂ R) ≤ IntermediateField.adjoin ℂ {K} from bot_le) hy
  · intro y hy
    change y ∈ IntermediateField.adjoin ℂ {K} at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y h =>
      obtain rfl : y = K := h
      exact variable_mem
    | algebraMap c => exact base_le (show algebraMap ℂ R c ∈ coefficients R from ⟨c,rfl⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
    | inv x _ hx => exact inv_mem hx

private theorem construct_aux (h : Curve K) (o : R → ℚ) (p : AtInfinity (coefficients R) K o) :
    ∃ E, Clock K E o := by
  let B := coefficients R
  let F := Extension B K
  have halg (y : R) : IsAlgebraic F y := by
    unfold F B
    rw [complex_base]
    exact h.alg y
  obtain ⟨d₁,h₁,hb₁,he₁⟩ := exists_derivOn_adjoin_transcendental (isDerivOn_zero B)
    p.trans (u := K) variable_mem
  obtain ⟨d,hD,hd⟩ := CoefSeries.exists_derivOn_algClosure h₁
  have he : d K = K := (hd _ variable_mem).trans he₁
  have hb (c : R) (hc : c ∈ B) : d c = 0 := (hd _ (base_le hc)).trans (hb₁ c hc)
  have hm (y : R) : y ∈ algClosure F := mem_algClosure.mpr (halg y)
  let E : Derivation ℂ R R :=
    { toFun := d
      map_add' := fun x y => hD.add _ (hm x) _ (hm y)
      map_smul' := by
        intro c x
        rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,hD.mul _ (hm _) _ (hm _),
          hb _ (show algebraMap ℂ R c ∈ B from ⟨c,rfl⟩),zero_mul,zero_add]
      map_one_eq_zero' := hD.one
      leibniz' := by
        intro x y
        change d (x*y) = x*d y + y*d x
        rw [hD.mul _ (hm _) _ (hm _)]
        ring }
  have bound (y : R) (hy : y ≠ 0) : OrdGe o (d y) (o y) := by
    obtain ⟨d₂,h₂,hb₂,he₂,hle⟩ :=
      p.extend_bound (isDerivOn_zero B) (halg y) (one_mem B)
    rw [one_mul] at he₂
    let T := Extension F y
    have hs : IsDerivInto T (fun u => d u - d₂ u) := by
      constructor
      · intro u hu v hv
        rw [hD.add _ (hm _) _ (hm _),h₂.add _ hu _ hv]
        ring
      · intro u hu v hv
        rw [hD.mul _ (hm _) _ (hm _),h₂.mul _ hu _ hv]
        ring
      · intro c
        rw [hD.const,h₂.const,sub_self]
    have ht (u : R) (hu : u ∈ F) : d u - d₂ u = 0 := by
      apply hs.eq_zero_of_mem_adjoin (S := insert K (B : Set R)) base_le _ hu
      rintro _ (rfl | hv)
      · rw [he,he₂,sub_self]
      · rw [hb _ hv,hb₂ _ hv,sub_self]
    rw [sub_eq_zero.mp (hs.eq_zero_of_isAlgebraic base_le ht variable_mem (halg y))]
    exact hle y variable_mem hy
  have hh : Euler B (algClosure F) o d :=
    ⟨base_le.trans (le_algClosure F),hD,hb,fun y _ => bound y⟩
  exact ⟨E,h,p.order,p.pole,fun c hc => p.base _ ⟨c,rfl⟩ ((map_ne_zero _).mpr hc),
    he,fun y hy => p.euler_exact hh (hm K) he (hm y) (halg y) hy⟩

end Construct

theorem Curve.clock (h : Curve K) : ∃ o E, Clock K E o := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  let _ := ((algebraMap ℂ R).comp (algebraMap ℝ ℂ)).toAlgebra
  let _ := IsScalarTower.of_algebraMap_eq (R := ℝ) (S := ℂ) (A := R) (fun _ => rfl)
  obtain ⟨o,ho,hc,he⟩ := exists_isOrder_pole h.trans
  refine ⟨o,construct_aux h o ⟨ho,?_,he,h.trans.ne_zero⟩⟩
  rintro _ ⟨c,rfl⟩ hn
  exact hc c ((map_ne_zero _).mp hn)


end

end QS.ParticularAlg.ConicEnd
