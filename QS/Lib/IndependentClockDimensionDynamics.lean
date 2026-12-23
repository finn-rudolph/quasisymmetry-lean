module

public import QS.Lib.IndependentClockDimensionSetup
public import QS.Lib.IndependentClockDimensionCompare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The rotation equations in the two leading coefficient fields.
No extension of the Taylor derivation to an algebraic closure is needed. -/

public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar ActiveClock.Packed MomentField IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {x : ℕ → K} {D : Derivation ℤ K K} {a c w b e : K} {P Q J : K → K}

namespace Setup

variable (h : Setup E R x D)
include h

theorem split (r : Rates E R x a c w b e) :
    ∃ P Q J, Layers R (x 4) D P Q J := by
  have hd : IsDerivative D := by
    refine ⟨map_add D, fun u v => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have ha : Quad R (x 4) (x 40) := by
    rw [r.radial]
    exact ((Quad.var _ _).mul_left (h.free.le r.am)).add (.const r.cm)
  have hw := Quad.of_eq r.wm r.bm r.em r.angular
  apply Quad.split hd h.const h.trans
  have hl : field E (x 5) (x 12) ≤ R := h.free.eq.ge
  intro z hz
  apply Quad.adjoin_deriv hd h.const hl _ z (h.free.eq.le hz)
  rintro _ (rfl | rfl | hz')
  · rw [h.orbit.dy]
    exact (ha.mul h.free.ym).add (hw.mul h.free.pm)
  · rw [h.orbit.dp]
    exact (ha.mul h.free.pm).sub (hw.mul h.free.ym)
  obtain ⟨u,hu,v,hv,he⟩ := h.coeff _ hz'
  rw [he]
  exact ((Quad.var _ _).mul_left (h.free.le hu)).add (.const hv)

theorem Cw_mem : Cw x ∈ E :=
  E.mul_mem (E.mul_mem h.gm h.zm) (E.add_mem (E.neg_mem (ofNat_mem _ 60))
    (E.mul_mem (E.mul_mem (E.mul_mem (ofNat_mem _ 144) h.dm) h.km) h.zm))
theorem Ch_mem : Ch x ∈ E :=
  E.mul_mem (E.mul_mem h.gm h.zm) (E.neg_mem (ofNat_mem _ 60))
theorem Ca_mem : Ca x ∈ E :=
  E.mul_mem (E.mul_mem h.gm h.zm) (E.sub_mem (E.neg_mem (ofNat_mem _ 120))
    (E.mul_mem (E.mul_mem (ofNat_mem _ 576) h.gm) h.zm))

variable (r : Rates E R x a c w b e) (s : Layers R (x 4) D P Q J)

include r in
theorem weighted_law {m : ℕ} (hm : 1 ≤ m)
    (hc : ∀ z ∈ R, Deg R (x 4) m (D z)) (hw : Deg R (x 4) m (x 41)) :
    Law R D (x 4) (x 41) (Ch x-4*a) (Cw x+Ca x*a) m := by
  apply law h.orbit r.cm r.radial hm (h.free.le h.Ca_mem)
  have hd : Deg R (x 4) 2 (D (x 4)) := by
    simpa only [sub_add_cancel] using (Deg.const h.velocity).add (Deg.X R (x 4) 2)
  intro i hi
  change i ∈ [40,41,42] ++ fixedState at hi
  rcases List.mem_append.mp hi with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [r.radial]
      exact ((Deg.var.coeff_mul (h.free.le r.am)).add (.const r.cm)).mono
        (by simpa [tiltGrade] using hm)
    · simpa [tiltGrade] using hw
    · rw [← h.orbit.dw]
      exact (hw.derive hc (hd.mono (by omega))).mono (by change m+m ≤ m*2; omega)
  by_cases he : i = 4
  · rw [he]; exact Deg.var.mono (by simpa [tiltGrade] using hm)
  exact .const (h.fixedR i hi he)

include s in
theorem base_read {z : K} (hz : z ∈ E) : P z = 0 ∧ Q z ∈ E := by
  obtain ⟨u,hu,v,hv,he⟩ := h.coeff _ hz
  have ht := s.read (h.free.le hz) (zero_mem _) (h.free.le hu) hv
    (by rw [he, zero_mul, zero_add])
  exact ⟨ht.1,ht.2.1.symm ▸ hu⟩

include r s in
theorem p_read : P (x 5) = -w*x 12 ∧ Q (x 5) = a*x 5-b*x 12 := by
  have hp := h.free.pm
  have hy := h.free.ym
  have ht := s.read hp (R.mul_mem (R.neg_mem r.wm) hy)
    (R.sub_mem (R.mul_mem (h.free.le r.am) hp) (R.mul_mem r.bm hy))
    (R.sub_mem (R.mul_mem r.cm hp) (R.mul_mem r.em hy))
    (by rw [h.orbit.dp, r.radial, r.angular]; ring)
  exact ⟨ht.1,ht.2.1⟩

include r s in
theorem y_read : P (x 12) = w*x 5 ∧ Q (x 12) = a*x 12+b*x 5 := by
  have hp := h.free.pm
  have hy := h.free.ym
  have ht := s.read hy (R.mul_mem r.wm hp)
    (R.add_mem (R.mul_mem (h.free.le r.am) hy) (R.mul_mem r.bm hp))
    (R.add_mem (R.mul_mem r.cm hy) (R.mul_mem r.em hp))
    (by rw [h.orbit.dy, r.radial, r.angular]; ring)
  exact ⟨ht.1,ht.2.1⟩

include r s in
theorem vanish (hw : w = 0) : ∀ z ∈ R, P z = 0 := by
  have hi : IsDerivInto R P := ⟨s.top.add,s.top.mul,s.top.const⟩
  have hl : field E (x 5) (x 12) ≤ R := h.free.eq.ge
  intro z hz
  apply hi.eq_zero_of_mem_adjoin hl _ (h.free.eq.le hz)
  rintro _ (rfl | rfl | hm)
  · rw [(h.y_read r s).1, hw, zero_mul]
  · rw [(h.p_read r s).1, hw, neg_zero, zero_mul]
  exact (h.base_read s hm).1

include r s in
theorem quadratic :
    Law R D (x 4) (x 41) (Ch x-4*a) (Cw x+Ca x*a) 2 := by
  apply h.weighted_law r (by decide) s.bound
  rw [r.angular]
  exact (((Deg.X R _ 2).coeff_mul r.wm).add
    ((Deg.var.coeff_mul r.bm).mono (by decide))).add (.const r.em)

include r s in
theorem w_algebraic [CharZero K] : IsAlgebraic E w := by
  have hl := h.free.le
  have ht := fourth s h.velocity
    (hl (E.sub_mem h.Ch_mem (E.mul_mem (ofNat_mem _ 4) r.am)))
    (hl (E.add_mem h.Cw_mem (E.mul_mem h.Ca_mem r.am))) r.wm r.bm r.em r.angular
    (h.quadratic r s)
  exact h.free.rotation s.top (fun _ hz => by rw [(h.base_read s hz).1]; exact zero_mem _)
    (zero_mem _) r.wm (by rw [(h.p_read r s).1]; ring) (by rw [(h.y_read r s).1]; ring)
    (zero_mem _) (zero_mem _) (by rw [ht]; ring)

include r s in
theorem b_algebraic [CharZero K] (hw : w = 0) : IsAlgebraic E b := by
  have hp := h.vanish r s hw
  have hy : x 41 = b*x 4+e := by rw [r.angular, hw, zero_mul, zero_add]
  have hw' : Deg R (x 4) 1 (x 41) := by
    rw [hy]; exact (Deg.var.coeff_mul r.bm).add (.const r.em)
  have hl := h.weighted_law r le_rfl (s.affine hp) hw'
  have hu := E.sub_mem h.Ch_mem (E.mul_mem (ofNat_mem _ 4) r.am)
  have hv := E.add_mem h.Cw_mem (E.mul_mem h.Ca_mem r.am)
  have ht := second_law s h.velocity (h.free.le hu) (h.free.le hv) hp r.bm r.em hy hl
  exact h.free.rotation s.mid (fun _ hz => (h.base_read s hz).2) r.am r.bm
    (h.p_read r s).2 (h.y_read r s).2 (E.sub_mem hu (ofNat_mem _ 3))
    (E.sub_mem (E.add_mem hu hv) (ofNat_mem _ 2)) ht

end Setup
end QS.IndependentClock.Conic
