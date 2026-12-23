module

public import QS.Lib.IndependentClockDimensionShellSite
public import QS.Lib.IndependentClockDimensionShellMembership

/-! Pass from bounded coordinates to a differential subring using
the triangular order of the scaled pivots. -/

public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {D : Derivation ℤ K K} {x : ℕ → K} {j : ℕ}

namespace Site

variable (s : Site B o D x j) {e : K}

include s

theorem deriv_mem {R : Subring K} (h : e = (x j)⁻¹) (he : e ∈ R) (hc : (24:K)⁻¹ ∈ R)
    (hr : Contains R (point e x) ratesState) :
    D e ∈ R ∧ ∀ i ∈ ratesState, e*D (point e x i) ∈ R := by
  have hs := pivots (e := ⟨e,he⟩) s.orbit hc hr
  have hv : ∀ i, i ∈ ratesState → speed e x D i ∈ R :=
    speed_mem s.orbit hs he
  have hj : ∀ i ∈ Slice.weights, i ∈ ratesState := by decide +kernel
  have hd := inv_deriv s.scale.index (by rw [h,inv_mul_cancel₀ s.scale.nz])
    (hv j (hj _ s.scale.index))
  refine ⟨hd,fun i hi => ?_⟩
  rw [speed_eq]
  exact R.add_mem (hv i hi) (R.mul_mem (R.mul_mem (natCast_mem R _) hd) (hr _ hi))

theorem control (h : e = (x j)⁻¹) :
    e ∈ controlled s.pole.order (e • D) ∧ D e ∈ controlled s.pole.order (e • D) ∧
      Contains (controlled s.pole.order (e • D)) (point e x) quadState := by
  let U : Set K := {z | z = e ∨ z = (24:K)⁻¹ ∨ ∃ i ∈ ratesState, z = point e x i}
  have hb : ∀ z ∈ U, OrdGe o z 0 := by
    rintro _ (rfl|rfl|⟨i,hi,rfl⟩)
    · rw [h]; exact s.small.ge
    · exact s.base (inv_mem (ofNat_mem B 24))
    rw [h]
    exact s.coordinates i hi
  have hm {R : Subring K} (hr : U ⊆ R) : e ∈ R ∧ (24:K)⁻¹ ∈ R ∧
      Contains R (point e x) ratesState :=
    ⟨hr (Or.inl rfl),hr (Or.inr (Or.inl rfl)),fun i hi => hr (Or.inr (Or.inr ⟨i,hi,rfl⟩))⟩
  have hd : ∀ R : Subring K, U ⊆ R → ∀ z ∈ U, (e • D : Derivation ℤ K K) z ∈ R := by
    intro R hr
    obtain ⟨he,hc,hp⟩ := hm hr
    obtain ⟨hd,hi⟩ := s.deriv_mem h he hc hp
    intro z hz
    change e*D z ∈ R
    rcases hz with rfl|rfl|⟨i,hj,rfl⟩
    · exact R.mul_mem he hd
    · have h₂ : D 24 = 0 := by simpa using D.map_natCast 24
      rw [Derivation.leibniz_inv,h₂,smul_zero,mul_zero];exact R.zero_mem
    exact hi i hj
  obtain ⟨he,hc,hp⟩ := hm (control_many s.pole.order _ hb hd)
  exact ⟨he,(s.deriv_mem h he hc hp).1,pivots (e := ⟨e,he⟩) s.orbit hc hp⟩

theorem vanish (h : e = (x j)⁻¹) :
    Vanish (e • D) o e ∧ Vanish (e • D) o (x 43) := by
  obtain ⟨_,hd,hr⟩ := s.control h
  have h₁ : Control (e • D) o (point e x 40) := hr 40 (by decide)
  have hc : Control (e • D) o (-2:K) := by
    apply Control.of_const (s.base (B.neg_mem (ofNat_mem B 2)))
    rw [map_neg,show (e • D : Derivation ℤ K K) 2 = 0 by
      simpa using (e • D : Derivation ℤ K K).map_natCast 2,neg_zero]
  exact ⟨vanish_of_eigen s.pole.order (h.symm ▸ s.small) rfl hd,
    vanish_of_eigen s.pole.order s.guard (speed_z s.orbit e) (hc.mul s.pole.order h₁)⟩

end Site
end QS.IndependentClock.Shell
