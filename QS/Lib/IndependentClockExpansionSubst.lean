module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.Tactic.Ring

/-! A power series in a displacement can be evaluated after mapping
the coefficients to H-series, provided the displacement is divisible
by the H-series variable. Dependence on the displacement is triangular. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open PowerSeries

noncomputable section

variable {A R : Type} [CommRing A] [CommRing R] (φ : A →+* PowerSeries R)

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology in
theorem evaluate (w : PowerSeries R) (hw : constantCoeff w = 0) :
    ∃ f : PowerSeries A →+* PowerSeries R, f X = w ∧ ∀ x, f (C x) = φ x := by
  let : UniformSpace A := ⊥
  let : UniformSpace R := ⊥
  have ha : HasEval w := WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hw
  refine ⟨eval₂Hom (φ := φ) (continuous_of_discreteTopology) ha,?_,?_⟩
  · rw [coe_eval₂Hom,eval₂_X]
  intro x
  rw [coe_eval₂Hom,eval₂_C]

theorem split (x : PowerSeries A) : ∃ y, x = C (constantCoeff x) + X*y := by
  obtain ⟨y,hy⟩ := X_dvd_iff.mpr (show constantCoeff (x-C (constantCoeff x)) = 0 by simp)
  exact ⟨y,by rw [← hy,add_sub_cancel]⟩

theorem causal (f g : PowerSeries A →+* PowerSeries R)
    (hc : ∀ a, f (C a) = g (C a)) (hf : X ∣ f X)
    (n : ℕ) (h : X^n ∣ (f X-g X)) (x : PowerSeries A) : X^n ∣ (f x-g x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,hy⟩ := split x
    rw [hy,map_add,map_add,hc,add_sub_add_left_eq_sub,map_mul,map_mul]
    have he := ih ((pow_dvd_pow X (Nat.le_succ n)).trans h) y
    rw [show f X*f y-g X*g y = f X*(f y-g y)+(f X-g X)*g y by ring]
    exact dvd_add (by rw [pow_succ']; exact mul_dvd_mul hf he) (dvd_mul_of_dvd_left h _)

theorem initial_eval (f : PowerSeries A →+* PowerSeries R)
    (hc : ∀ a, f (C a) = φ a) (hf : constantCoeff (f X) = 0) (x : PowerSeries A) :
    constantCoeff (f x) = constantCoeff (φ (constantCoeff x)) := by
  obtain ⟨y,hy⟩ := split x
  conv_lhs => rw [hy,map_add,hc,map_mul,map_add,map_mul,hf,zero_mul,add_zero]

end
end QS.ClockExclusion.Expansion
