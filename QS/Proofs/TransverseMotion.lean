module

public import QS.Proofs.TransverseAlgMotion
public import QS.Lib.IndependentClockDimensionProjective
public import QS.Lib.ShellDirectionCut
import QS.Lib.IndependentClockDimensionCurves
import QS.Lib.ShellDirectionClassify
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Apply the common ten-jet test to a moving formal point. The principal field acts before
dividing by the projective scale. -/

namespace QS.RankTransverse.V.Fast.Projective.Motion

open PowerSeries QS.IndependentClock Shell.Direction

noncomputable section

variable {R : Type} [Field R]

-- Restrict over an abstract target so that the integer algebra is the
-- one used by Shell.System on any commutative ring.
private def asInt {S : Type} [CommRing S] [Algebra R S] (D : Derivation R S S) :
    Derivation ℤ S S := D.restrictScalars ℤ

open Pole.Formula in
private theorem quartic_eq {S : Type} [CommRing S] (y : ℕ → S) :
    value y Shell.quartic = quartic (y 4) (y 5) (y 12) (y 40) (y 41) (y 42) := by
  norm_num [Shell.quartic, Shell.cubic, Shell.quadratic, Shell.mixed, Shell.base,
    add, mul, value, Pole.Formula.x, Shell.p, Pole.Formula.t, Pole.Formula.a,
    Pole.Formula.b, Pole.Formula.s, quartic]
  ring

open Pole.Formula in
/-- The Lie operator of the common cut uses twice the principal velocity.
In this chart there is no Euler correction until after differentiation. -/
private theorem system (d : Motion R) :
    Shell.System (asInt derivative) (slots d.x d.u d.t d.a d.b d.s) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [asInt, slots, d.dx]
  · simp [asInt, slots, d.du, mul_comm]
  · simp [asInt, slots, d.dt, mul_comm, add_comm]
  · norm_num [asInt, slots, d.da, Shell.radial, add, mul, value, Pole.Formula.x,
      Shell.p, Pole.Formula.a]
    ring
  · simp [asInt, slots, d.db]
  · norm_num [asInt, slots, d.ds, rate, Shell.angular, add, mul, value, Pole.Formula.x,
      Shell.p, Pole.Formula.t, Pole.Formula.a, Pole.Formula.b, Pole.Formula.s]
    ring
  rw [quartic_eq]
  exact d.Q

/-- Subtracting the constant coefficient from an algebraic series gives
a nonunit integral over a field. In a domain it must be zero. -/
private theorem constant {g : R⟦X⟧} (h : IsIntegral R g) : g = C (constantCoeff g) := by
  apply sub_eq_zero.mp
  by_contra hn
  have hc : IsIntegral R (C (constantCoeff g)) := isIntegral_algebraMap
  have hu := ((h.sub hc).isUnit hn).map constantCoeff
  simp at hu

/-- A weighted ratio in the fraction field that is algebraic over the
coefficient field has no pole, and its regular representative is constant. -/
private theorem fraction_constant {g : FractionRing R⟦X⟧} (h : IsAlgebraic R g) :
    ∃ c : R, algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (C c) = g := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral R⟦X⟧ g from h.isIntegral.tower_top)
  exact ⟨constantCoeff y, congrArg _ (constant (isIntegral_algebraMap_iff.mp h.isIntegral)).symm⟩

private def cones (y : ℕ → R) :=
  Shell.VerticalCone y ∨ Shell.AngularCone y ∨ Shell.IsotropicCone y

/-- Return from a normalized point to the original cone. -/
private theorem rescale {y : ℕ → R} (h : cones y) (r : R) :
    cones (fun i => r ^ Shell.Lie.wt i * y i) := by
  rcases h with ⟨hx, hu, ht, hs⟩ | ⟨hx, ha, hs, hb⟩ | ⟨j, hj, ht, hb, ha, hs⟩
  · left
    norm_num [Shell.VerticalCone, Shell.Lie.wt, hx, hu, ht]
    linear_combination r^4*hs
  · right; left
    norm_num [Shell.AngularCone, Shell.Lie.wt, hx, ha]
    exact ⟨by linear_combination r^2*hs, by linear_combination r^2*hb⟩
  right; right
  refine ⟨j, hj, ?_, ?_, ?_, ?_⟩ <;> norm_num [Shell.Lie.wt]
  · linear_combination r*ht
  · linear_combination r*hb
  · linear_combination r^2*ha
  · linear_combination r^2*hs

/-- The sign on the isotropic cone is algebraic, so it too specializes.
No square root in the coefficient field needs to be chosen in advance. -/
private theorem specialize {y : ℕ → R⟦X⟧} (π : R⟦X⟧ →+* R)
    (h : cones (algebraMap R⟦X⟧ (FractionRing R⟦X⟧) ∘ y)) : cones (π ∘ y) := by
  let ι := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
  have spec {v w : R⟦X⟧} (e : ι v = ι w) : π v = π w :=
    congrArg π (IsFractionRing.injective _ _ e)
  rcases h with ⟨hx, hu, ht, hs⟩ | ⟨hx, ha, hs, hb⟩ | ⟨j, hj, ht, hb, ha, hs⟩
  case' inl => refine .inl ⟨?_, ?_, ?_, ?_⟩
  case' inr.inl => refine .inr (.inl ⟨?_, ?_, ?_, ?_⟩)
  case' inr.inr =>
    have hj' : IsAlgebraic R j := by
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [eq_neg_of_add_eq_zero_left hj]
      exact isAlgebraic_one.neg
    obtain ⟨k, rfl⟩ := fraction_constant hj'
    refine .inr (.inr ⟨π (C k), ?_, ?_, ?_, ?_, ?_⟩)
  all_goals
    simp only [Function.comp_apply, ← map_add π, ← map_sub π, ← map_mul π, ← map_pow π,
      ← map_zero π, ← map_one π, ← map_ofNat π]
    apply spec
    simp only [ι, map_add, map_sub, map_mul, map_pow, map_zero, map_one, map_ofNat]
    assumption

/-- For constant projective coordinates the common velocity at the
centre is the logarithmic derivative of the chosen pivot. -/
private theorem velocity {f g : R⟦X⟧} (hf : constantCoeff f ≠ 0) {w : ℕ} {c : R}
    (e : g = f^w * C c) :
    constantCoeff (derivative g) =
      w * (constantCoeff (derivative f) / constantCoeff f) * constantCoeff g := by
  rw [e]
  cases w with
  | zero => simp
  | succ n =>
    simp only [Derivation.leibniz, derivative_C, smul_eq_mul, mul_zero, zero_add,
      Derivation.leibniz_pow, nsmul_eq_mul, Nat.succ_sub_one, map_mul, map_natCast, map_pow]
    rw [pow_succ]
    field_simp

private def stationary (z : ℕ → R⟦X⟧) (m : R) :=
  ∀ i ∈ Slice.coords, constantCoeff (derivative (z i)) =
    (Shell.Lie.wt i : R) * m * constantCoeff (z i)

variable [CharZero R]

/-- The ten equations hold for the whole motion. Normalizing just its
constant point would not suffice in the algebraic branch. -/
private theorem projective {z : ℕ → R⟦X⟧} (h : Shell.System (asInt derivative) z 0)
    (hp : ∃ k ∈ Slice.weights, constantCoeff (z k) ≠ 0) :
    cones (constantCoeff ∘ z) ∨ ∃ m, stationary z m := by
  obtain ⟨k, hk, hf⟩ := hp
  let F := FractionRing R⟦X⟧
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap R F).injective
  let ι := algebraMap R⟦X⟧ F
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hn : ι (z k) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι inj]
    exact fun e => hf (by rw [e, map_zero])
  let y (i : ℕ) := (ι (z k))⁻¹ ^ Shell.Lie.wt i * ι (z i)
  have he (i : ℕ) : ι (z k) ^ Shell.Lie.wt i * y i = ι (z i) := by
    dsimp only [y]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
  have hw : Shell.Lie.wt k = 1 := (show ∀ i ∈ Slice.weights, Shell.Lie.wt i = 1 by decide) k hk
  have hy : y k = 1 := by simp only [y, hw, pow_one, inv_mul_cancel₀ hn]
  have jets (n : ℕ) (_ : n < 10) : Pole.Formula.value y (Shell.Lie.jet n) = 0 := by
    rw [scale_jet (u := ι ∘ z) (v := y) (ι (z k))⁻¹ (fun _ _ => rfl),
      ← Shell.Lie.map, Shell.Lie.zero h, map_zero, mul_zero]
  rcases Shell.ten_jets y ⟨k, hk, hy⟩ jets with ha | hc
  · right
    refine ⟨constantCoeff (derivative (z k)) / constantCoeff (z k), ?_⟩
    intro i hi
    obtain ⟨c, hc⟩ := fraction_constant ((ha i hi).tower_top R)
    apply velocity (c := c) hf
    apply inj
    rw [map_mul, map_pow, show ι (C c) = y i from hc, he]
  left
  apply specialize
  exact (show (fun i => ι (z k) ^ Shell.Lie.wt i * y i) = ι ∘ z from funext he) ▸
    rescale hc (ι (z k))

variable {x u t a b s m : R}

omit [CharZero R] in
private theorem initial_quartic {d : Motion R} (e : Weight.Initial d x u t a b s) :
    quartic x u t a b s = 0 := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  simpa only [quartic, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero]
    using congrArg constantCoeff d.Q

omit [CharZero R] in
private theorem equilibrium {d : Motion R} (e : Weight.Initial d x u t a b s)
    (h : stationary (slots d.x d.u d.t d.a d.b d.s) m) : Equilibrium x u t a b s m := by
  have hq := initial_quartic e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hq⟩
  · simpa [Shell.Lie.wt, slots, d.dx] using h 4 (by decide)
  · simpa [Shell.Lie.wt, slots, d.du] using h 5 (by decide)
  · simpa [Shell.Lie.wt, slots, d.dt] using h 12 (by decide)
  · have ha := h 40 (by decide)
    norm_num [Shell.Lie.wt, slots] at ha
    have hh := congrArg constantCoeff d.da
    simp only [map_mul, map_ofNat, map_add, map_sub, map_pow, ha] at hh
    linear_combination -hh
  · simpa [Shell.Lie.wt, slots, d.db] using h 41 (by decide)
  have hs := h 42 (by decide)
  norm_num [Shell.Lie.wt, slots] at hs
  have hh := congrArg constantCoeff d.ds
  simp only [map_mul, map_ofNat, map_add, map_sub, map_pow, map_neg, rate, hs] at hh
  unfold rate
  linear_combination -hh

/-- Classify the initial point of a formal motion over any characteristic-zero
field. Even when all five linear slots vanish, the quartic still applies. -/
public theorem classify (d : Motion R) (e : Weight.Initial d x u t a b s) :
    (Shell.VerticalCone (slots x u t a b s) ∨ Shell.AngularCone (slots x u t a b s) ∨
      Shell.IsotropicCone (slots x u t a b s)) ∨ ∃ m, Equilibrium x u t a b s m := by
  let z := slots d.x d.u d.t d.a d.b d.s
  have h₀ : constantCoeff ∘ z = slots x u t a b s := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    funext i
    simp only [Function.comp_apply, z, slots]
    split <;> simp
  by_cases hp : ∃ k ∈ Slice.weights, constantCoeff (z k) ≠ 0
  · rcases projective d.system hp with hc | ⟨m, hm⟩
    · exact .inl (show cones (slots x u t a b s) from h₀ ▸ hc)
    exact .inr ⟨m, equilibrium e hm⟩
  change ¬ ∃ k ∈ Slice.weights, (constantCoeff ∘ z) k ≠ 0 at hp
  rw [h₀] at hp
  simp [Slice.weights, slots] at hp
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
  have hq := initial_quartic e
  norm_num [quartic] at hq
  exact .inl (.inl ⟨rfl, rfl, rfl, by simpa [slots] using hq⟩)

end
end QS.RankTransverse.V.Fast.Projective.Motion
