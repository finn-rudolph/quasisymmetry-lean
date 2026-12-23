module

public import QS.Lib.ParticularAlgOrbit
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! A logarithmic Euler operator on a Laurent expansion at the fast
point. Nilpotence is required only on the negative coefficients of
the residual, never on the entire field. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open HahnSeries LaurentSeries WithZero

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F]

def delta (L : Derivation ℂ F F) (f : F⸨X⸩) : F⸨X⸩ where
  coeff r := (r : F) * f.coeff r + L (f.coeff r)
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    rw [HahnSeries.mem_support]
    intro h
    exact (Function.mem_support.mp hn) (by simp [h])

theorem coeff_delta (L : Derivation ℂ F F) (f : F⸨X⸩) (r : ℤ) :
    (delta L f).coeff r = (r : F) * f.coeff r + L (f.coeff r) := rfl

def step {N : ℂ⸨X⸩} (f : orbit N) : orbit N :=
  ⟨derivative ℂ f.val, orbit_deriv f.property⟩

/-- The completion data for the fast surface. The variable z is the Laurent
series variable. The unit V is z (p-X). -/
structure Expansion (N : ℂ⸨X⸩) (F : Type) [Field F] [Algebra ℂ F] where
  φ : orbit N →ₐ[ℂ] F⸨X⸩
  L : Derivation ℂ F F
  V : F⸨X⸩
  unit : Valued.v V = 1
  D : ∀ a, single (1:ℤ) 1 * φ (step a) = -V * delta L (φ a)
  nil : ∀ r : ℤ, r < 0 → ∃ m : ℕ, L^[m] ((φ (start N)).coeff r) = 0

theorem constant_map (c : ℂ) :
    algebraMap ℂ F⸨X⸩ c = single (0:ℤ) (algebraMap ℂ F c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  rfl

theorem val_const (c : ℂ) : Valued.v (algebraMap ℂ F⸨X⸩ c) ≤ 1 := by
  rw [constant_map]
  have hv := valuation_le_iff_coeff_lt_eq_zero F (D := 0)
    (f := single (0:ℤ) (algebraMap ℂ F c))
  rw [neg_zero, exp_zero] at hv
  exact hv.mpr fun i hi => by simp [hi.ne]

theorem nil_cancel (L : Derivation ℂ F F) {r : ℤ} (hr : r ≠ 0) {a : F}
    (he : (r:F)*a + L a = 0) {m : ℕ} (hm : L^[m] a = 0) : a = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  induction m generalizing a with
  | zero => exact hm
  | succ m ih =>
    have hu := congrArg L he
    rw [map_zero, map_add, L.leibniz, L.map_intCast, smul_zero, add_zero, smul_eq_mul] at hu
    have h₀ := ih hu (by rwa [Function.iterate_succ_apply] at hm)
    rw [h₀, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr hr)

namespace Expansion

variable {N : ℂ⸨X⸩} (e : Expansion N F)

def n := e.φ (start N)

theorem shift : Valued.v (delta e.L e.n) = exp (-1 : ℤ) * Valued.v (e.φ (velocity N)) := by
  have h := congrArg Valued.v (e.D (start N))
  rw [map_mul, map_mul, Valuation.map_neg, e.unit, one_mul, valuation_single_zpow] at h
  exact h.symm

theorem advance (hp : PoleBound N) {r : ℤ} (hr : r ≤ 0)
    (hf : ∀ i : ℤ, i < r → e.n.coeff i = 0) :
    (r:F)*e.n.coeff r + e.L (e.n.coeff r) = 0 := by
  have hv := hp _ e.φ _ Valued.v (val_const (F := F))
  have hh : Valued.v (e.φ (velocity N)) ≤ exp (-r : ℤ) := by
    refine hv.trans (max_le ?_ ((valuation_le_iff_coeff_lt_eq_zero F).mpr hf))
    rw [← exp_zero (M := ℤ), exp_le_exp]
    exact neg_nonneg.mpr hr
  have hd : Valued.v (delta e.L e.n) ≤ exp (-(r+1) : ℤ) := by
    rw [e.shift, neg_add_rev, exp_add]
    exact mul_le_mul_of_nonneg_left hh zero_le
  exact (valuation_le_iff_coeff_lt_eq_zero F).mp hd r (by omega)

theorem regular (hp : PoleBound N) : ∀ i : ℤ, i < 0 → e.n.coeff i = 0 := by
  intro i hi
  by_contra hn
  have hi₀ := (order_le_of_coeff_ne_zero hn).trans_lt hi
  obtain ⟨m, hm⟩ := e.nil _ hi₀
  have hz := nil_cancel e.L hi₀.ne
    (e.advance hp hi₀.le fun _ h => coeff_eq_zero_of_lt_order h) hm
  exact hn (by rw [coeff_order_eq_zero.mp hz]; rfl)

theorem horizontal (hp : PoleBound N) : e.L (e.n.coeff 0) = 0 := by
  simpa using e.advance hp le_rfl (e.regular hp)

end Expansion

end

end QS.ParticularAlg.Fast
