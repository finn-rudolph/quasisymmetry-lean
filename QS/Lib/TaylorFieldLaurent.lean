module

public import QS.Lib.TaylorFieldSeries
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Laurent field of a Taylor germ with its ordinary derivative

Mathlib defines `LaurentSeries.derivative R : R⸨X⸩ →ₗ[R] R⸨X⸩` (coefficient `n ↦ (n+1) a_{n+1}`).
The following lemmas supply the product rule and relate the derivative to Taylor series.

* `euler_mul`, `derivative_mul`: the Leibniz rule, through the Euler operator `z d/dz`
  (`(euler f).coeff n = n • f.coeff n`) and `derivative = z⁻¹ · euler`;
* `derivative_one`, `derivative_pow`, `derivative_inv` (in a field), `derivative_C`;
* `derivative_ofPowerSeries`: it extends the formal derivative `d⁄dX` of `R⟦X⟧`;
* `derivative_eq_zero_iff`: over a field of characteristic zero its constants are exactly the
  constants `C c`;
* `laurentMap φ`: coefficientwise ring homomorphisms (conjugation `laurentConj` on `ℂ⸨X⸩`),
  commuting with the derivative;
* `realToLaurent : ℝ⟦X⟧ →+* ℂ⸨X⸩`, injective, commuting with derivatives and fixed by
  conjugation; it sends inverses of units to inverses;
* `taylorLaurent f s₀ ∈ ℂ⸨X⸩` for smooth `f : ℝ → ℂ`, with the transfer lemmas.

The ring of smooth germs has zero divisors, so the construction works directly with series.
-/

@[expose] public section

namespace QS.TaylorField

open PowerSeries HahnSeries LaurentSeries Filter Topology
open scoped ContDiff

section Euler

variable {R : Type*} [CommRing R]

/-- The Euler operator `z d/dz` on Laurent series: coefficient `n ↦ n • a_n`. -/
def euler (f : R⸨X⸩) : R⸨X⸩ where
  coeff n := n • f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    rw [HahnSeries.mem_support]
    intro h
    exact (Function.mem_support.mp hn) (by simp [h])

@[simp]
theorem coeff_euler (f : R⸨X⸩) (n : ℤ) : (euler f).coeff n = n • f.coeff n := rfl

theorem support_euler_subset (f : R⸨X⸩) : (euler f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [coeff_euler, h, smul_zero]

/-- The Euler operator is a derivation. -/
theorem euler_mul (f g : R⸨X⸩) : euler (f * g) = euler f * g + f * euler g := by
  ext n
  rw [HahnSeries.coeff_add, coeff_euler, HahnSeries.coeff_mul, coeff_mul_left' f.isPWO_support (support_euler_subset f),
    coeff_mul_right' g.isPWO_support (support_euler_subset g), Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  simp only [coeff_euler]
  rw [← hij.2.2, add_smul, smul_mul_assoc, mul_smul_comm]

/-- Mathlib's derivative of Laurent series is `z⁻¹` times the Euler operator. -/
theorem derivative_eq_single_mul_euler (f : R⸨X⸩) :
    derivative R f = single (-1) 1 * euler f := by
  ext n
  conv_rhs => rw [show n = (n + 1) + (-1) by ring]
  rw [coeff_single_mul_add, one_mul, coeff_euler, derivative_apply, hasseDeriv_coeff,
    Nat.cast_one, Ring.choose_one_right]

@[simp]
theorem coeff_derivative' (f : R⸨X⸩) (n : ℤ) :
    (derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right]

/-- The Leibniz rule for Mathlib's derivative of Laurent series. -/
theorem derivative_mul (f g : R⸨X⸩) :
    derivative R (f * g) = derivative R f * g + f * derivative R g := by
  simp only [derivative_eq_single_mul_euler, euler_mul]
  ring

theorem derivative_pow (f : R⸨X⸩) (k : ℕ) :
    derivative R (f ^ (k + 1)) = ((k : R⸨X⸩) + 1) * f ^ k * derivative R f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, derivative_mul, ih]
    push_cast
    ring

theorem derivative_one : derivative R (1 : R⸨X⸩) = 0 := by
  have h := derivative_mul (R := R) 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- The derivative of Laurent series extends the formal derivative of power series. -/
theorem derivative_ofPowerSeries (p : R⟦X⟧) :
    derivative R (ofPowerSeries ℤ R p) = ofPowerSeries ℤ R (d⁄dX p) := by
  ext n
  rw [coeff_derivative', coeff_coe, coeff_coe]
  rcases lt_trichotomy n (-1) with h | h | h
  · simp only [show n + 1 < 0 by lia, show n < 0 by lia, ite_true, smul_zero]
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ n by lia)
    simp only [show ¬((k : ℤ) + 1 < 0) by lia, show ¬((k : ℤ) < 0) by lia, ite_false]
    rw [coeff_derivative, Int.natAbs_natCast, show ((k : ℤ) + 1).natAbs = k + 1 by lia,
      zsmul_eq_mul]
    push_cast
    ring

end Euler

section Constants

variable {K : Type*} [Field K] [CharZero K]

/-- The constants of the derivative on `K⸨X⸩` (characteristic zero) are exactly `K`. -/
theorem derivative_eq_zero_iff (f : K⸨X⸩) :
    derivative K f = 0 ↔ f = HahnSeries.C (f.coeff 0) := by
  constructor
  · intro h
    ext n
    rw [HahnSeries.C_apply, coeff_single]
    split_ifs with hn
    · rw [hn]
    · have h1 := congrArg (fun F => HahnSeries.coeff F (n - 1)) h
      simp only [coeff_derivative', sub_add_cancel, HahnSeries.coeff_zero, zsmul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn)
  · intro h
    rw [h]
    ext n
    rw [coeff_derivative', HahnSeries.C_apply, coeff_single, HahnSeries.coeff_zero]
    split_ifs with hn
    · rw [hn, zero_smul]
    · rw [smul_zero]

omit [CharZero K] in
/-- The derivative of an inverse in the field `K⸨X⸩`. -/
theorem derivative_inv {f : K⸨X⸩} (hf : f ≠ 0) :
    derivative K f⁻¹ = -(derivative K f) * f⁻¹ ^ 2 := by
  have h := derivative_mul f f⁻¹
  rw [mul_inv_cancel₀ hf, derivative_one] at h
  have h2 : f * derivative K f⁻¹ = -(derivative K f * f⁻¹) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← h]
  have := congrArg (fun F => f⁻¹ * F) h2
  rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul] at this
  rw [this]
  ring

theorem derivative_C (c : K) : derivative K (HahnSeries.C c : K⸨X⸩) = 0 := by
  rw [derivative_eq_zero_iff]
  congr 1
  rw [HahnSeries.C_apply, coeff_single_same]

end Constants

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism applied to each coefficient of a Laurent series. -/
noncomputable def laurentMap (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f g := by
    have h := HahnSeries.map_mul (Γ := ℤ) (φ : R →ₙ+* S) (x := f) (y := g)
    exact h
  map_zero' := HahnSeries.map_zero (φ : ZeroHom R S)
  map_add' f g := HahnSeries.map_add (φ : R →+ S)

@[simp]
theorem coeff_laurentMap (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) :
    (laurentMap φ f).coeff n = φ (f.coeff n) := rfl

theorem derivative_laurentMap (φ : R →+* S) (f : R⸨X⸩) :
    derivative S (laurentMap φ f) = laurentMap φ (derivative R f) := by
  ext n
  simp

theorem laurentMap_ofPowerSeries (φ : R →+* S) (p : R⟦X⟧) :
    laurentMap φ (ofPowerSeries ℤ R p) = ofPowerSeries ℤ S (PowerSeries.map φ p) := by
  ext n
  rw [coeff_laurentMap, coeff_coe, coeff_coe]
  split_ifs <;> simp

end Map

section Complex

/-- Complex conjugation of the coefficients of `ℂ⸨X⸩`. -/
noncomputable abbrev laurentConj : ℂ⸨X⸩ →+* ℂ⸨X⸩ := laurentMap (starRingEnd ℂ)

theorem laurentConj_laurentConj (f : ℂ⸨X⸩) : laurentConj (laurentConj f) = f := by
  ext n
  simp

theorem derivative_laurentConj (f : ℂ⸨X⸩) :
    derivative ℂ (laurentConj f) = laurentConj (derivative ℂ f) :=
  derivative_laurentMap _ f

/-- Real power series inside the Laurent field `ℂ⸨X⸩`. -/
noncomputable def realToLaurent : ℝ⟦X⟧ →+* ℂ⸨X⸩ :=
  (ofPowerSeries ℤ ℂ).comp (PowerSeries.map Complex.ofRealHom)

@[simp]
theorem realToLaurent_apply (p : ℝ⟦X⟧) :
    realToLaurent p = ofPowerSeries ℤ ℂ (PowerSeries.map Complex.ofRealHom p) := rfl

theorem realToLaurent_algebraMap (r : ℝ) :
    realToLaurent (algebraMap ℝ ℝ⟦X⟧ r) = algebraMap ℝ ℂ⸨X⸩ r := by
  rw [PowerSeries.algebraMap_eq, realToLaurent_apply, PowerSeries.map_C,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
  rfl

theorem realToLaurent_injective : Function.Injective realToLaurent := by
  intro p q h
  simp only [realToLaurent_apply] at h
  have h' := ofPowerSeries_injective h
  ext n
  have := congrArg (PowerSeries.coeff n) h'
  simpa using this

theorem derivative_realToLaurent (p : ℝ⟦X⟧) :
    derivative ℂ (realToLaurent p) = realToLaurent (d⁄dX p) := by
  rw [realToLaurent_apply, realToLaurent_apply, derivative_ofPowerSeries]
  congr 1
  ext n
  simp [coeff_derivative]

theorem laurentConj_realToLaurent (p : ℝ⟦X⟧) : laurentConj (realToLaurent p) = realToLaurent p := by
  ext n
  simp only [realToLaurent_apply, coeff_laurentMap, coeff_coe]
  split_ifs <;> simp

/-- Ring homomorphisms from power series over a field into a field send the inverse of a
power series with nonzero constant coefficient to the inverse. -/
theorem map_inv_powerSeries {k L : Type*} [Field k] [Field L] (φ : k⟦X⟧ →+* L) {p : k⟦X⟧}
    (hp : constantCoeff p ≠ 0) : φ p⁻¹ = (φ p)⁻¹ := by
  have h : φ p * φ p⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel p hp, map_one]
  exact (eq_inv_of_mul_eq_one_right h)

theorem realToLaurent_inv {p : ℝ⟦X⟧} (hp : constantCoeff p ≠ 0) :
    realToLaurent p⁻¹ = (realToLaurent p)⁻¹ :=
  map_inv_powerSeries realToLaurent hp

theorem realToLaurent_ne_zero {p : ℝ⟦X⟧} (hp : p ≠ 0) : realToLaurent p ≠ 0 := by
  intro h
  apply hp
  apply realToLaurent_injective
  rw [h, map_zero]

/-- The Taylor series at `s₀` of `f : ℝ → ℂ`, in the Laurent field `ℂ⸨X⸩`. -/
noncomputable def taylorLaurent (f : ℝ → ℂ) (s₀ : ℝ) : ℂ⸨X⸩ := ofPowerSeries ℤ ℂ (taylorSeries f s₀)

variable {s₀ : ℝ}

theorem derivative_taylorLaurent (f : ℝ → ℂ) :
    derivative ℂ (taylorLaurent f s₀) = taylorLaurent (deriv f) s₀ := by
  rw [taylorLaurent, taylorLaurent, derivative_ofPowerSeries, taylorSeries_deriv]

theorem taylorLaurent_ofReal {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s₀) :
    taylorLaurent (fun s => (f s : ℂ)) s₀ = realToLaurent (taylorSeries f s₀) := by
  rw [taylorLaurent, taylorSeries_ofReal hf, realToLaurent_apply]

theorem laurentConj_taylorLaurent {f : ℝ → ℂ} (hf : ContDiffAt ℝ ∞ f s₀) :
    laurentConj (taylorLaurent f s₀) = taylorLaurent (fun s => starRingEnd ℂ (f s)) s₀ := by
  rw [taylorLaurent, taylorLaurent, taylorSeries_conj hf, laurentMap_ofPowerSeries]

theorem taylorLaurent_inv {f : ℝ → ℂ} (hf : ContDiffAt ℝ ∞ f s₀) (h0 : f s₀ ≠ 0) :
    taylorLaurent (fun s => (f s)⁻¹) s₀ = (taylorLaurent f s₀)⁻¹ := by
  rw [taylorLaurent, taylorLaurent, taylorSeries_inv hf h0]
  exact map_inv_powerSeries (ofPowerSeries ℤ ℂ) (by simpa using h0)

/-- The value at the center is the coefficient of degree zero. -/
theorem coeff_zero_taylorLaurent (f : ℝ → ℂ) : (taylorLaurent f s₀).coeff 0 = f s₀ := by
  rw [taylorLaurent, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_coe_powerSeries,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries]

end Complex

end QS.TaylorField
