module

public import QS.Lib.ParticularAlgLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Speed Tilt LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H : Germ} {V : ValuationSubring Germ}

variable (r : Forced k n x p T i b pp d f H) {y : Germ}
  (hy : y⁻¹ ∈ localRing k x p T) (hx : x*y⁻¹ ∈ localRing k x p T)
  (hz : (d-3)*x^2*y⁻¹ ∈ localRing k x p T)

include r hy hx hz in
theorem rot_rate : beta p T*y⁻¹ ∈ localRing k x p T := by
  have ht : torque k n p T*y⁻¹ ∈ localRing k x p T := by
    rw [r.rot, add_mul, add_mul, show (d-3)*k^2*x^2*y⁻¹ = (d-3)*x^2*y⁻¹*k^2 by ring,
      mul_assoc (slope ..)]
    exact add_mem (add_mem (mul_mem hz (baseIn (pow_mem (self_mem k) 2)))
      (mul_mem (line_mem r).1 hx)) (mul_mem (line_mem r).2 hy)
  unfold torque at ht
  rw [mul_assoc] at ht
  simpa only [inv_mul_cancel_left₀ (denominator r).2] using
    mul_mem (baseIn (inv_mem (denominator r).1)) ht

include r hy hx in
theorem radial_rate : alpha x p (norm p T) (-(k^2)/2)*y⁻¹ ∈ localRing k x p T := by
  have ha := sub_mem (mul_mem (show p ∈ localRing k x p T from pIn) hy) hx
  rw [alpha, div_eq_mul_inv, show (p-x)*(-(k^2)/2)*(2*norm p T)⁻¹*y⁻¹ =
    (p*y⁻¹-x*y⁻¹)*((-(k^2)/2)*(2*norm p T)⁻¹) by ring]
  exact mul_mem ha (baseIn (mul_mem (div_mem (neg_mem (pow_mem (self_mem k) 2)) (ofNat_mem _ 2))
    (inv_mem (mul_mem (ofNat_mem _ 2) r.hG))))

include r hy hx in
theorem c_rate :
    ∃ u ∈ localRing k x p T, relative y x⁻¹ = x⁻¹*u := by
  refine ⟨_, neg_mem (add_mem hx (mul_mem (mul_mem (Wmem r) cIn) hy)), ?_⟩
  rw [Derivation.leibniz_inv, smul_eq_mul, relative_apply, r.DX]
  by_cases hn : x = 0
  · simp [hn]
  field_simp

include r hy hx hz in
theorem stabilize : Stable (localRing k x p T) (relative y) := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | ha | ha | ha
    · obtain ⟨u, hu, he⟩ := base_rate r ha
      rw [relative_apply, he, div_eq_mul_inv, show (p-x)*u*y⁻¹ = (p*y⁻¹-x*y⁻¹)*u by ring]
      exact mul_mem (sub_mem (mul_mem pIn hy) hx) (baseIn hu)
    · subst a
      obtain ⟨u,hu,he⟩ := c_rate r hy hx
      rw [he]
      exact mul_mem cIn hu
    · subst a
      rw [relative_apply, (r.forced_rates r.rH.fixed.D r.G).components.1,
        div_eq_mul_inv, sub_mul, mul_right_comm _ p, mul_right_comm _ T]
      exact sub_mem (mul_mem (radial_rate r hy hx) pIn) (mul_mem (rot_rate r hy hx hz) tIn)
    · subst a
      rw [relative_apply, (r.forced_rates r.rH.fixed.D r.G).components.2,
        div_eq_mul_inv, add_mul, mul_right_comm _ T, mul_right_comm _ p]
      exact add_mem (mul_mem (radial_rate r hy hx) tIn) (mul_mem (rot_rate r hy hx hz) pIn)
  | algebraMap a =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact add_mem h₁ h₂
  | mul _ _ ha hb h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha h₂) (mul_mem hb h₁)

include r hy hx hz in
theorem specialize_local (v : Pole k x V) (hb : V.valuation p ≤ 1) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (q : Collapse (localRing k x p T) V (relative y) R), Image q x⁻¹ 0 :=
  collapse (laws _) (stabilize r hy hx hz) (finite_bound r v hb) cIn
    (by simpa only [sub_zero] using v.inverse.diff) (c_rate r hy hx)

end

end QS.ParticularAlg.EndPoint
