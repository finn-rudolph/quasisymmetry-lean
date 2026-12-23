module

public import QS.Lib.IndependentClockDimensionPatch

/-! Arithmetic in the image of the H1 normal ideal in the orbit field.
We keep the subring arbitrary, without assuming closure under differentiation. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Velocity

open Slice

variable {K : Type*} [Field K] {R : Subring K} {x : ℕ → K} {D : Derivation ℤ K K}

def Vanish (R : Subring K) (x : ℕ → K) (t : K) : Prop :=
  ∃ b : R, b ∈ normal R x ∧ b.val = t

namespace Vanish

variable {t z : K}

theorem gen (h : t ∈ R) (hg : t ∈ w x :: normals x) : Vanish R x t :=
  ⟨⟨t,h⟩,Ideal.subset_span hg,rfl⟩

theorem zero : Vanish R x 0 := ⟨0,(normal R x).zero_mem,rfl⟩

theorem mem (h : Vanish R x t) : t ∈ R := by
  obtain ⟨b,_,rfl⟩ := h
  exact b.property

theorem add (h : Vanish R x t) (g : Vanish R x z) : Vanish R x (t+z) := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := g
  exact ⟨i+j,(normal R x).add_mem hi hj,rfl⟩

theorem sub (h : Vanish R x t) (g : Vanish R x z) : Vanish R x (t-z) := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := g
  exact ⟨i-j,(normal R x).sub_mem hi hj,rfl⟩

theorem left (h : Vanish R x t) (g : z ∈ R) : Vanish R x (z*t) := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨⟨z,g⟩*i,(normal R x).mul_mem_left _ hi,rfl⟩

theorem right (h : Vanish R x t) (g : z ∈ R) : Vanish R x (t*z) := by
  rw [mul_comm]
  exact h.left g

theorem pow (h : Vanish R x t) {n : ℕ} (hn : n ≠ 0) : Vanish R x (t^n) := by
  cases n with
  | zero => contradiction
  | succ n => rw [pow_succ]; exact h.left (pow_mem h.mem n)

theorem cancel (h : Vanish R x (z*t)) (hz : z ≠ 0) (hi : z⁻¹ ∈ R) : Vanish R x t := by
  simpa only [inv_mul_cancel_left₀ hz] using h.left hi

end Vanish

structure Chart (D : Derivation ℤ K K) (x : ℕ → K) (R : Subring K) : Prop where
  orbit : ActiveClock.Polar.Orbit x D
  tilt : x 4 ≠ 0
  fixed : ∀ z, D z = 0 → z ∈ R
  coords : ∀ z ∈ compactCoords x, z ∈ R

namespace Chart

variable (h : Chart D x R)
include h

theorem U : u x ∈ R := h.coords _ (by simp [compactCoords])
theorem V : v x ∈ R := h.coords _ (by simp [compactCoords])
theorem alpha : a x ∈ R := h.coords _ (by simp [compactCoords])
theorem beta : ratio x 4 41 ∈ R := h.coords _ (by simp [compactCoords])
theorem jet : second x 4 ∈ R := h.coords _ (by simp [compactCoords])
theorem nu : x 2 ∈ R := h.fixed _ h.orbit.model.d_nu
theorem ki_eq : x 1 = (x 0)⁻¹ := eq_inv_of_mul_eq_one_right h.orbit.model.guard_k
theorem ki : x 1 ∈ R := h.ki_eq.symm ▸ h.coords _ (by simp [compactCoords])
theorem cx : c x*x 4 = 1 := inv_mul_cancel₀ h.tilt

theorem inv_nat (n : ℕ) : (n:K)⁻¹ ∈ R := h.fixed _ (by
  rw [Derivation.leibniz_inv,D.map_natCast,smul_zero])

theorem C₀ : Vanish R x (c x) :=
  .gen (h.coords _ (by simp [compactCoords])) (by simp [normals])
theorem Y₀ : Vanish R x (y x) :=
  .gen (h.coords _ (by simp [compactCoords])) (by simp [normals])
theorem W₀ : Vanish R x (w x) :=
  .gen (h.coords _ (by simp [compactCoords])) (by simp)
theorem G₀ : Vanish R x (G x) :=
  .gen (R.add_mem (pow_mem h.U 2) (pow_mem h.V 2)) (by simp [normals])
theorem A₀ : Vanish R x (A x) :=
  .gen (R.add_mem (R.mul_mem (R.add_mem R.one_mem (R.mul_mem (ofNat_mem R 4) h.U))
    h.alpha) h.U) (by simp [normals])
theorem B₀ : Vanish R x (B x) :=
  .gen (R.add_mem (R.mul_mem h.U h.beta) (R.mul_mem h.V (R.add_mem h.alpha
    (R.mul_mem (ofNat_mem R 2) h.U)))) (by simp [normals])
theorem S₀ : Vanish R x (S x) := by
  apply Vanish.gen _ (by simp [normals])
  unfold S
  repeat' first | exact h.U | exact h.V | exact h.alpha | exact h.jet | apply R.add_mem |
    apply R.mul_mem | apply R.sub_mem | apply ofNat_mem | apply pow_mem

end Chart
end QS.IndependentClock.Horizon.Velocity
