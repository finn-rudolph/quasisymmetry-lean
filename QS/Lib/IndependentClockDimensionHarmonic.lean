module

public import QS.Lib.IndependentClockDimensionFourier
public import QS.Lib.IndependentClockDimensionCurve
public import QS.Lib.IndependentClockDimensionTop
import Mathlib.Tactic.Ring

/-! Scale the Taylor derivation by the clock z. On the field without
the clock this gives an ordinary quadratic polynomial in z. The coefficient
of z² is a rotation just as in the tilt calculation. -/

@[expose] public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar MomentField IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {x : ℕ → K} {D : Derivation ℤ K K} {z μ w b c : K}

structure Carrier (E R : IntermediateField ℝ K) (x : ℕ → K)
    (D : Derivation ℤ K K) (z μ : K) : Prop where
  free : Free E R (x 5) (x 12)
  orbit : Orbit x D
  trans : Transcendental R z
  mu : μ ∈ R
  dmu : D μ = 0
  dz : D z = μ*z
  coeff : ∀ t ∈ E, D t ∈ R
  const : ∀ t : ℝ, D (algebraMap ℝ K t) = 0
  radial : x 40 ∈ R
  fixed : ∀ i ∈ fixedState, Band R z (phaseGrade i) (x i)

namespace Carrier

variable (h : Carrier E R x D z μ)
include h

theorem velocity : Deg R z 2 ((z • D) z) := by
  rw [smul_apply, smul_eq_mul, h.dz, mul_left_comm, ← pow_two]
  exact (Deg.X R z 2).coeff_mul h.mu

theorem split (hw : w ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (he : z*x 41 = w*z^2+b*z+c) : ∃ P Q J, Layers R z (z • D : Derivation ℤ K K) P Q J := by
  have hd : IsDerivative (z • D : Derivation ℤ K K) := by
    refine ⟨map_add _, fun u v => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have co : ∀ t : ℝ, (z • D) (algebraMap ℝ K t) = 0 := fun t => by
    rw [smul_apply, h.const, smul_zero]
  apply Quad.split hd co h.trans
  have hl : field E (x 5) (x 12) ≤ R := h.free.eq.ge
  intro t ht
  apply Quad.adjoin_deriv hd co hl _ t (h.free.eq.le ht)
  have hw' := Quad.of_eq hw hb hc he
  have ha := (Quad.var R z).mul h.radial
  rintro _ (rfl | rfl | ht')
  · rw [smul_apply, smul_eq_mul, h.orbit.dy, mul_add, ← mul_assoc, ← mul_assoc]
    exact (ha.mul h.free.ym).add (hw'.mul h.free.pm)
  · rw [smul_apply, smul_eq_mul, h.orbit.dp, mul_sub, ← mul_assoc, ← mul_assoc]
    exact (ha.mul h.free.pm).sub (hw'.mul h.free.ym)
  rw [smul_apply, smul_eq_mul]
  exact (Quad.var R z).mul (h.coeff _ ht')

theorem derivative (hw : Band R z 1 (x 41)) {P Q J : K → K} (s : Layers R z (z • D : Derivation ℤ K K) P Q J) :
    Band R z 2 (x 42) := by
  have hm : Deg R z 2 (z*x 41) := by simpa only [Band, pow_one] using hw
  have hd := hm.derive (D := z • D) s.bound (h.velocity.mono (by decide))
  rw [smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    h.orbit.dw, h.dz] at hd
  have ht := hd.sub (((Deg.var.mul hm).coeff_mul h.mu).mono (by decide))
  unfold Band
  convert ht using 1
  ring

theorem accel (hw : Band R z 1 (x 41)) (hh : Band R z 2 (x 42)) : Band R z 2 (D (x 42)) := by
  rw [h.orbit.dh, ← h.orbit.B_val B_ok]
  refine (hh.coeff_mul (R.mul_mem (R.neg_mem (ofNat_mem _ 4)) h.radial)).add (Band.acceleration ?_)
  intro i hi
  change i ∈ [40,41,42] ++ fixedState at hi
  rcases List.mem_append.mp hi with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact Band.const h.radial
    · exact hw
    · exact hh
  exact h.fixed i hi

theorem second (hw : Band R z 1 (x 41)) (hh : Band R z 2 (x 42)) :
    Deg R z 5 ((z • D) ((z • D) (z*x 41))) := by
  have h₁ : Deg R z 2 (z*x 41) := by simpa only [Band, pow_one] using hw
  have h₂ : Deg R z 4 (z^2*x 42) := hh
  have h₃ : Deg R z 4 (z^2*D (x 42)) := h.accel hw hh
  have h₄ := (((Deg.X R z 2).mul h₁).coeff_mul
    (R.mul_mem (ofNat_mem _ 2) (pow_mem h.mu 2))).mono (by decide : 2+2 ≤ 5)
  have h₅ := (Deg.var.mul h₂).coeff_mul (R.mul_mem (ofNat_mem _ 3) h.mu)
  have h₆ := Deg.var.mul h₃
  rw [smul_apply, smul_apply]
  simp only [smul_eq_mul, Derivation.leibniz, map_add, h.orbit.dw, h.dz, h.dmu]
  convert (h₄.add h₅).add h₆ using 1
  ring

theorem leading [CharZero K] (hw : w ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (he : z*x 41 = w*z^2+b*z+c) : IsAlgebraic E w := by
  obtain ⟨P,Q,J,s⟩ := h.split hw hb hc he
  have h₁ : Deg R z 1 (z*x 41-w*z^2) := by
    rw [he, add_assoc, add_sub_cancel_left]
    exact (Deg.var.coeff_mul hb).add (.const hc)
  have h₂ : Band R z 1 (x 41) := by
    unfold Band
    rw [pow_one, he]
    exact (((Deg.X R z 2).coeff_mul hw).add
      ((Deg.var.coeff_mul hb).mono (by decide))).add (.const hc)
  have h₃ := s.leading_two (n := 1) h.velocity hw h₁
  have h₄ := s.leading_two (n := 3) h.velocity (s.top.mem _ hw) h₃
  have h₅ := Deg.top s.trans (s.top.mem _ (s.top.mem _ hw))
    (h.second h₂ (h.derivative h₂ s)) h₄ (by decide)
  have ht (t : K) (hm : t ∈ E) : P t = 0 :=
    (s.read (h.free.le hm) (zero_mem _) (h.coeff _ hm) (zero_mem _)
      (by rw [smul_apply, smul_eq_mul]; ring)).1
  have hp := h.free.pm
  have hy := h.free.ym
  have h₆ := s.read hp (R.mul_mem (R.neg_mem hw) hy)
    (R.sub_mem (R.mul_mem h.radial hp) (R.mul_mem hb hy)) (R.neg_mem (R.mul_mem hc hy))
    (by rw [smul_apply, smul_eq_mul, h.orbit.dp, mul_sub, ← mul_assoc z (x 41), he]; ring)
  have h₇ := s.read hy (R.mul_mem hw hp)
    (R.add_mem (R.mul_mem h.radial hy) (R.mul_mem hb hp)) (R.mul_mem hc hp)
    (by rw [smul_apply, smul_eq_mul, h.orbit.dy, mul_add, ← mul_assoc z (x 41), he]; ring)
  exact h.free.rotation s.top (fun t hm => by rw [ht t hm]; exact zero_mem _)
    (zero_mem _) hw (by rw [h₆.1]; ring) (by rw [h₇.1]; ring)
    (zero_mem _) (zero_mem _) (by rw [h₅]; ring)

end Carrier
end QS.IndependentClock.Conic
