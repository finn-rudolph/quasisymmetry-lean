module

public import QS.Lib.ParticularAlgClock
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Ring

/-! Every active phase belongs to the complex algebra of the residual
and its derivatives. In particular it can be evaluated by an algebra
homomorphism even if that homomorphism collapses the pole divisor. -/

@[expose] public section

namespace QS.ParticularAlg

noncomputable section

open TaylorField LaurentSeries

def orbit (N : ℂ⸨X⸩) : Subalgebra ℂ ℂ⸨X⸩ :=
  Algebra.adjoin ℂ (Set.range fun n : ℕ => (derivative ℂ)^[n] N)

theorem orbit_self (N : ℂ⸨X⸩) : N ∈ orbit N :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem orbit_deriv {N f : ℂ⸨X⸩} (hf : f ∈ orbit N) : derivative ℂ f ∈ orbit N := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨n + 1, Function.iterate_succ_apply' _ n _⟩
  | algebraMap c =>
    rw [LaurentSeries.algebraMap_apply, derivative_C]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx hy hx' hy' =>
    rw [derivative_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hx hy')

def start (N : ℂ⸨X⸩) : orbit N := ⟨N, orbit_self N⟩

def velocity (N : ℂ⸨X⸩) : orbit N := ⟨derivative ℂ N, orbit_deriv (orbit_self N)⟩

namespace Spectrum

variable {a : Spectrum ℂ⸨X⸩} {w : ℝ}

theorem derivative_sum (ha : a.Eigen w) {S : Finset ℤ} (hs : S ⊆ a.support)
    (b : ℤ → ℂ) :
    derivative ℂ (∑ i ∈ S, algebraMap ℂ ℂ⸨X⸩ (b i) * a.phase i) =
      ∑ i ∈ S, algebraMap ℂ ℂ⸨X⸩ (b i * eig w i) * a.phase i := by
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [derivative_mul, ha _ (hs hi), map_mul, LaurentSeries.algebraMap_apply,
    derivative_C, zero_mul, zero_add, mul_assoc]

theorem derivative_value (ha : a.Eigen w) :
    derivative ℂ a.value =
      ∑ i ∈ a.support, algebraMap ℂ ℂ⸨X⸩ (a.amplitude i * eig w i) * a.phase i := by
  rw [value, map_add, LaurentSeries.algebraMap_apply, derivative_C, zero_add]
  exact derivative_sum ha (Finset.Subset.refl _) _

/-- Successively annihilate other eigenvalues with D - λ. -/
private theorem isolate (hw : w ≠ 0) (ha : a.Eigen w) (S : Finset ℤ)
    (hs : S ⊆ a.support) (b : ℤ → ℂ) {i : ℤ} (hi : i ∈ S) (hne : b i ≠ 0)
    (hm : ∑ j ∈ S, algebraMap ℂ ℂ⸨X⸩ (b j) * a.phase j ∈ orbit a.value) :
    a.phase i ∈ orbit a.value := by
  by_cases he : ∃ j ∈ S, j ≠ i
  · obtain ⟨j, hj, hji⟩ := he
    let c (k : ℤ) := b k * (eig w k - eig w j)
    have hc : c i ≠ 0 := mul_ne_zero hne (sub_ne_zero.mpr (fun h => hji.symm (eig_injective hw h)))
    refine isolate hw ha (S.erase j) ((Finset.erase_subset _ _).trans hs) c
      (Finset.mem_erase.mpr ⟨hji.symm, hi⟩) hc ?_
    have h := sub_mem (orbit_deriv hm) (mul_mem ((orbit a.value).algebraMap_mem (eig w j)) hm)
    rw [derivative_sum ha hs, Finset.mul_sum, ← Finset.sum_sub_distrib] at h
    have he : ∑ k ∈ S, algebraMap ℂ ℂ⸨X⸩ (c k) * a.phase k ∈ orbit a.value := by
      refine Eq.mp (congrArg (· ∈ orbit a.value) (Finset.sum_congr rfl ?_)) h
      intro k _
      simp only [c, map_mul, map_sub]
      ring
    rw [← Finset.sum_erase_add _ _ hj] at he
    have he0 : c j = 0 := by simp [c]
    rwa [he0, map_zero, zero_mul, add_zero] at he
  · have hS : S = {i} := by
      ext k
      simp only [Finset.mem_singleton]
      exact ⟨fun hk => by_contra fun h => he ⟨k, hk, h⟩, fun h => h.symm ▸ hi⟩
    rw [hS, Finset.sum_singleton] at hm
    have h := mul_mem ((orbit a.value).algebraMap_mem (b i)⁻¹) hm
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hj

theorem phase_mem (hw : w ≠ 0) (ha : a.Eigen w) {i : ℤ} (hi : i ∈ a.support) :
    a.phase i ∈ orbit a.value := by
  apply isolate hw ha a.support (Finset.Subset.refl _) a.amplitude hi (a.active i hi)
  have h := sub_mem (orbit_self a.value) ((orbit a.value).algebraMap_mem a.c)
  have e : a.value - algebraMap ℂ ℂ⸨X⸩ a.c = ∑ i ∈ a.support, a.term i :=
    add_sub_cancel_left _ _
  rwa [e] at h

end Spectrum


namespace Spectrum

variable {a : Spectrum ℂ⸨X⸩} {w : ℝ} (hw : w ≠ 0) (ha : a.Eigen w)

def lifted (i : ℤ) : orbit a.value :=
  if hi : i ∈ a.support then ⟨a.phase i, phase_mem hw ha hi⟩ else 1

theorem coe_lifted {i : ℤ} (hi : i ∈ a.support) :
    (lifted hw ha i : ℂ⸨X⸩) = a.phase i := by
  simp [lifted, hi]

theorem lifted_unit {i : ℤ} (hi : i ∈ a.support) :
    lifted hw ha i * lifted hw ha (-i) = 1 := by
  apply Subtype.ext
  change (lifted hw ha i : ℂ⸨X⸩) * (lifted hw ha (-i) : ℂ⸨X⸩) = 1
  rw [coe_lifted hw ha hi, coe_lifted hw ha (a.opposite _ hi), a.unit _ hi]

variable {K : Type*} [Field K] [Algebra ℂ K] (φ : orbit a.value →ₐ[ℂ] K)

theorem lifted_pow {i : ℤ} (hi : i ∈ a.support) (j : ℤ) :
    ∃ t : orbit a.value, (t : ℂ⸨X⸩) = a.phase i ^ j ∧
      φ t = φ (lifted hw ha i) ^ j := by
  cases j with
  | ofNat n =>
    refine ⟨lifted hw ha i ^ n, ?_, by simp⟩
    simp [coe_lifted hw ha hi]
  | negSucc n =>
    have hmap : φ (lifted hw ha (-i)) = (φ (lifted hw ha i))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul, lifted_unit hw ha hi, map_one]
    have he : a.phase (-i) = (a.phase i)⁻¹ := eq_inv_of_mul_eq_one_right (a.unit _ hi)
    refine ⟨lifted hw ha (-i) ^ (n + 1), ?_, ?_⟩
    · simp [coe_lifted hw ha (a.opposite _ hi), he, zpow_negSucc]
    · simp [hmap, zpow_negSucc]

private theorem incl_sum (f : ℤ → orbit a.value) :
    ((∑ i ∈ a.support, f i : orbit a.value) : ℂ⸨X⸩) = ∑ i ∈ a.support, (f i : ℂ⸨X⸩) :=
  map_sum (orbit a.value).val f a.support

def image : Spectrum K where
  support := a.support
  c := a.c
  amplitude := a.amplitude
  phase := fun i => φ (lifted hw ha i)
  active := a.active
  opposite := a.opposite
  unit := by
    intro i hi
    rw [← map_mul, lifted_unit hw ha hi, map_one]
  powers := by
    intro i hi j hj
    obtain ⟨x, hx, hfx⟩ := lifted_pow hw ha φ hi j
    obtain ⟨y, hy, hfy⟩ := lifted_pow hw ha φ hj i
    have he : x = y := Subtype.ext (hx.trans ((a.powers i hi j hj).trans hy.symm))
    rw [← hfx, ← hfy, he]

theorem image_value : (image hw ha φ).value = φ (start a.value) := by
  have he : start a.value = algebraMap ℂ (orbit a.value) a.c +
      ∑ i ∈ a.support, algebraMap ℂ (orbit a.value) (a.amplitude i) * lifted hw ha i := by
    apply Subtype.ext
    change algebraMap ℂ ℂ⸨X⸩ a.c + ∑ i ∈ a.support, a.term i =
      algebraMap ℂ ℂ⸨X⸩ a.c + ((∑ i ∈ a.support, algebraMap ℂ (orbit a.value) (a.amplitude i) *
        lifted hw ha i : orbit a.value) : ℂ⸨X⸩)
    rw [incl_sum]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, term]
    refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
    intro i hi
    rw [coe_lifted hw ha hi]
  rw [he, map_add, map_sum, φ.commutes]
  simp only [map_mul, φ.commutes]
  rfl

theorem image_velocity : φ (velocity a.value) =
    ∑ i ∈ a.support, algebraMap ℂ K (a.amplitude i * eig w i) * (image hw ha φ).phase i := by
  have he : velocity a.value =
      ∑ i ∈ a.support, algebraMap ℂ (orbit a.value) (a.amplitude i * eig w i) *
        lifted hw ha i := by
    apply Subtype.ext
    simp only [velocity, incl_sum, Subalgebra.coe_mul,
      Subalgebra.coe_algebraMap, derivative_value ha]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [coe_lifted hw ha hi]
  rw [he, map_sum]
  simp only [map_mul, φ.commutes]
  rfl

end Spectrum

/-- The place bound on the residual's differential algebra. Any specialization, in particular an
embedding into the orbit field or a completed branch, is allowed. -/
def PoleBound (N : ℂ⸨X⸩) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] (φ : orbit N →ₐ[ℂ] K)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
    (∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1) →
      v (φ (velocity N)) ≤ max 1 (v (φ (start N)))

theorem Spectrum.poleBound {a : Spectrum ℂ⸨X⸩} {w : ℝ} (hw : w ≠ 0) (ha : a.Eigen w) :
    PoleBound a.value := by
  intro K _ _ φ Γ _ v hv
  rw [image_velocity hw ha φ, ← image_value hw ha φ]
  exact (image hw ha φ).val_sum_le v hv (fun i => a.amplitude i * eig w i)

end

end QS.ParticularAlg
