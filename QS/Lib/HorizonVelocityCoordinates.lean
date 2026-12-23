module

public import QS.Lib.HorizonVelocityPivots

/-! The fifteen coordinate tests and the second derivative of u.
The elements of R with one regular derivative form a subring.
In this subring we can evaluate the expression for the first derivative of u. -/

public section

namespace QS.IndependentClock.Horizon.Velocity.Chart

open Slice

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K} {R : Subring K}

private def once (D : Derivation ℤ K K) (x : ℕ → K) (R : Subring K) : Subring K where
  carrier := {t | t ∈ R ∧ c x*D t ∈ R}
  zero_mem' := ⟨R.zero_mem,by rw [map_zero,mul_zero]; exact R.zero_mem⟩
  one_mem' := ⟨R.one_mem,by rw [Derivation.map_one_eq_zero,mul_zero]; exact R.zero_mem⟩
  neg_mem' {a} ha := ⟨R.neg_mem ha.1,by rw [map_neg,mul_neg]; exact R.neg_mem ha.2⟩
  add_mem' {a b} ha hb := ⟨R.add_mem ha.1 hb.1,by
    rw [map_add,mul_add]; exact R.add_mem ha.2 hb.2⟩
  mul_mem' {a b} ha hb := ⟨R.mul_mem ha.1 hb.1,by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm _ a,mul_left_comm _ b]
    exact R.add_mem (R.mul_mem ha.1 hb.2) (R.mul_mem hb.1 ha.2)⟩

private theorem vel {t : K} (ht : t ∈ once D x R) : c x*D t ∈ R := ht.2

private theorem inv {t : K} (ht : t ∈ once D x R) (hi : t⁻¹ ∈ R) : c x*D t⁻¹ ∈ R := by
  rw [Derivation.leibniz_inv,smul_eq_mul,mul_left_comm]
  exact R.mul_mem (R.neg_mem (pow_mem hi _)) (vel ht)

variable (h : Chart D x R)
include h

private theorem once_u : u x ∈ once D x R := by
  refine ⟨h.U,?_⟩
  rw [h.du]
  exact R.sub_mem (R.add_mem (R.mul_mem h.dc_mem h.U) (R.mul_mem h.alpha h.U))
    (R.mul_mem h.beta h.V)

private theorem once_v : v x ∈ once D x R := by
  refine ⟨h.V,?_⟩
  rw [h.dv]
  exact R.add_mem (R.add_mem (R.mul_mem h.dc_mem h.V) (R.mul_mem h.alpha h.V))
    (R.mul_mem h.beta h.U)

private theorem once_b : ratio x 4 41 ∈ once D x R := by
  refine ⟨h.beta,?_⟩
  rw [h.db]
  exact R.add_mem (R.mul_mem h.dc_mem h.beta) h.jet

private theorem once_ki : x 1 ∈ once D x R := by
  refine ⟨h.ki,?_⟩
  rw [h.dki]
  exact R.mul_mem (R.sub_mem R.one_mem h.U) h.ki

private theorem once_dc : D (c x) ∈ once D x R := by
  let T := once D x R
  have hn : x 2 ∈ T := ⟨h.nu,by rw [h.orbit.model.d_nu,mul_zero]; exact R.zero_mem⟩
  have hc : c x ∈ T := ⟨h.C₀.mem,h.dC₀.mem⟩
  rw [← add_sub_cancel_right (D (c x)) 1,h.dc]
  repeat' first | exact hn | exact hc | exact h.once_ki | exact h.once_v | exact T.one_mem |
    apply T.mul_mem | apply T.sub_mem | apply ofNat_mem | apply pow_mem

variable [CharZero K]

private theorem once_a : a x ∈ once D x R := by
  refine ⟨h.alpha,?_⟩
  rw [h.da]
  exact R.add_mem (R.sub_mem (R.mul_mem h.dc_mem h.alpha)
    (R.mul_mem (ofNat_mem R 2) (pow_mem h.alpha _))) h.l_mem

theorem second_u : c x*D (c x*D (u x)) ∈ R := by
  apply vel
  rw [h.du]
  let T := once D x R
  exact T.sub_mem (T.add_mem (T.mul_mem h.once_dc h.once_u) (T.mul_mem h.once_a h.once_u))
    (T.mul_mem h.once_b h.once_v)

theorem velocities : ∀ t ∈ compactCoords x, c x*D t ∈ R := by
  intro t ht
  simp only [compactCoords,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact vel h.once_u
  · exact vel h.once_v
  · exact vel h.once_a
  · exact vel h.once_b
  · rw [h.ds]
    exact R.add_mem (R.mul_mem (R.sub_mem (R.mul_mem (ofNat_mem R 2) h.dc_mem)
      (R.mul_mem (ofNat_mem R 4) h.alpha)) h.jet) h.q_mem
  · exact h.dC₀.mem
  · exact h.dY₀.mem
  · exact h.dW₀.mem
  · rw [← h.ki_eq]; exact vel h.once_ki
  · rw [h.orbit.model.d_a]
    exact R.mul_mem h.C₀.mem (R.mul_mem (R.neg_mem h.nu) (h.coords _ (by simp [compactCoords])))
  · rw [h.orbit.model.d_b]
    exact R.mul_mem h.C₀.mem (R.mul_mem h.nu (h.coords _ (by simp [compactCoords])))
  · rw [h.orbit.model.d_c]
    exact R.mul_mem h.C₀.mem (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) h.nu)
      (h.coords _ (by simp [compactCoords])))
  · rw [h.orbit.model.d_d]
    exact R.mul_mem h.C₀.mem (R.mul_mem (R.mul_mem (ofNat_mem R 2) h.nu)
      (h.coords _ (by simp [compactCoords])))
  · exact inv h.once_u (h.coords _ (by simp [compactCoords]))
  let T := once D x R
  exact inv (T.add_mem T.one_mem (T.mul_mem (ofNat_mem T 4) h.once_u))
    (h.coords _ (by simp [compactCoords]))

end QS.IndependentClock.Horizon.Velocity.Chart
