module

public import QS.Lib.IndependentClockDimensionFrame
public import QS.Lib.IndependentClockDimensionAngularExclude
public import QS.Lib.ActiveClockFieldScaledFlow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! All scaled quantities and their derivatives stay bounded.
Use the finite chain rings so no invariance assumption on the
original valuation ring is needed. -/

public section

namespace QS.IndependentClock.Pole.Double.Frame

open ActiveClock ActiveClock.Polar Direction MomentField

variable {K : Type*} [Field K] {R : Subring K} {D : Derivation ℤ K K}
  {x : ℕ → K} {e t b r A L C X E : K}
  (h : Frame x D e t b r A L C X E) (m : Given R x t b r A L C X E)

include h m

theorem first : First R (e • D) t b r A L C X E (x 1^2*x 2) (x 35) := by
  have hv := h.rows m
  obtain ⟨_,_,hr,ha,_,_,hx,he,hn,_⟩ := m.inside
  refine ⟨h.c,h.dt,?_,hv.radial m.inside,hv.angular m.inside,?_,?_,?_,?_,
    hv.constraint h.nz m.inside h.c⟩
  · change e*D b = _
    rw [h.db]
    linear_combination h.l
  · have hk := m.fixed 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := m.fixed 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨-A*X+X^2+E^2*(-x 1^4*x 2^2+x 2^2),?_,?_⟩
    · repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem | apply pow_mem
    change e*D (r*X) = _
    rw [← h.xeq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.model.d_x]
    have hy := h.teq
    have hx' := h.xeq
    rw [h.ee] at hy hx' ⊢
    linear_combination (t*b-r*A+r*E*x 4+r*X)*hx'+2*r*E*x 1^2*x 2*hy
  · change e*D (r*E) = _
    rw [← h.ee,h.de,h.ee]; ring
  · refine ⟨(-A+2*X)*(E*(x 1^2*x 2)),?_,?_⟩
    · exact R.mul_mem (R.add_mem (R.neg_mem ha) (R.mul_mem (ofNat_mem R 2) hx))
        (R.mul_mem he hn)
    change e*D (r*(E*(x 1^2*x 2))) = _
    rw [← mul_assoc r,← h.ee]
    simp only [_root_.sq,Derivation.leibniz,smul_eq_mul,h.de,h.orbit.model.d_ki,h.orbit.model.d_nu]
    have hp := h.inv
    have hz := h.xeq
    rw [h.ee] at hp hz ⊢
    linear_combination 2*r*E*x 1^2*x 2*(hz-hp)
  change e*D (r*(E*x 35)) = _
  rw [← mul_assoc r,← h.ee,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,
    h.orbit.model.d_I2,h.ee]
  ring

theorem ground {u : K} (hu : Ground x u) : e*D u ∈ R := by
  obtain ⟨j,hj,hp,hy,hz,hx,rfl⟩ := hu
  have hm := m.fixed j hj hp hy hz hx
  have he : e ∈ R := h.ee.symm ▸ R.mul_mem m.inside.r m.inside.e
  have hk := R.mul_mem m.inside.r m.inside.x
  have hall : ∀ j ∈ fixedState, j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 12 ∨
      j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 43 ∨ j ∈ RowLift.consts := by decide +kernel
  rcases hall j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
  · rw [h.orbit.model.d_k, mul_add, mul_left_comm e, mul_left_comm e (x 0),h.xeq,h.inv,mul_one]
    exact R.add_mem (R.mul_mem (R.neg_mem hm) hk) hm
  · rw [h.orbit.model.d_ki,mul_sub,mul_left_comm e,mul_left_comm e (x 1),h.xeq,h.inv,mul_one]
    exact R.sub_mem (R.mul_mem hm hk) hm
  · exact (hx rfl).elim
  · exact (hp rfl).elim
  · exact (hy rfl).elim
  · rw [h.orbit.model.d_a]
    exact R.mul_mem he (R.mul_mem (R.neg_mem (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide))) (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide)))
  · rw [h.orbit.model.d_b]
    exact R.mul_mem he (R.mul_mem (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide)) (m.fixed _ (by decide) (by decide)
      (by decide) (by decide) (by decide)))
  · rw [h.orbit.model.d_c]
    exact R.mul_mem he (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2))
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  · rw [h.orbit.model.d_d]
    exact R.mul_mem he (R.mul_mem (R.mul_mem (ofNat_mem R 2)
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (m.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  · exact (hz rfl).elim
  rw [h.orbit.model.consts_ok j hc,mul_zero]
  exact R.zero_mem

theorem guard : e*D (x 5^2*x 43) ∈ R := by
  have ht := m.inside.t
  have hb := m.inside.b
  rw [show e*D (x 5^2*x 43) = -2*t*b*(x 5^2*x 43) by
    simp only [_root_.sq,Derivation.leibniz,smul_eq_mul,h.orbit.dp,h.orbit.dz,← h.teq,← h.beq]
    linear_combination 2*e*x 41*x 12*x 5*x 43*h.inv]
  exact R.mul_mem (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) ht) hb) m.g

omit m in
theorem control [CharZero K] {o : K → ℚ} (ho : IsOrder o)
    (hg : ∀ y ∈ Generators x t b r A L C X E, OrdGe o y 0) :
    Given (controlled ho (e • D)) x t b r A L C X E := by
  apply given
  apply control_many ho _ hg
  intro S hs
  have w := given hs
  obtain ⟨_,dr,dt,db,da,dl,dc,dx,de⟩ :=
    (h.first w).deriv w.inside h.nz h.pivot w.half (by norm_num)
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hu)
  · exact dt
  · exact db
  · exact dr
  · exact da
  · exact dl
  · exact dc
  · exact dx
  · exact de
  · exact h.guard w
  · change e*D (2:K)⁻¹ ∈ S
    have hd : D 2 = 0 := by simpa using D.map_natCast 2
    rw [Derivation.leibniz_inv,hd]
    simp
  exact h.ground w hu

omit m in
theorem exclude [Algebra ℝ K] [CharZero K] {B : IntermediateField ℝ K}
    {o : K → ℚ} (ho : IsOrder o) (c : Disk.Center (Slice.flat ho) B)
    (hg : ∀ y ∈ Generators x t b r A L C X E, OrdGe o y 0)
    (hs : Higher o r 0) (hn : ¬Higher o (x 1^2*x 2) 0) (ht : ¬Slice.Over B o b) :
    False := by
  have w := h.control ho hg
  have f := h.first w
  exact f.exclude ho c w.inside h.nz h.pivot
    (f.deriv w.inside h.nz h.pivot w.half (by norm_num)).1 hs hn ht

end QS.IndependentClock.Pole.Double.Frame
