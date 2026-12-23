module

public import QS.Lib.ParticularAlgQuadratic
import Mathlib.Tactic.Ring

/-! Derivative estimates obtained from exact identities in the
original germ. No extension theorem for derivations at valuations. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

open Tilt TaylorField LaurentSeries

noncomputable section

def A (Y d n : Germ) := (d-3)*Y^2/(4*n)

structure Flow (v : ValuationSubring Germ) (k n p T x j G d F : Germ) : Prop where
  pole : Pole k x v
  comp : Est v.valuation p x 1 T (-j)
  freq : n ∈ alg k
  rate : D k = k*(p-x)
  step : p-x ≠ 0
  tilt : D x = x^2 + W k n T
  ge : norm p T = G
  g : G ∈ alg k
  nz : G ≠ 0
  aux : F ∈ alg k
  a : A (k^2) d n ∈ alg k
  m : M (k^2) d ∈ alg k
  c : C (k^2) G d ∈ alg k
  r : radial p T = R (k^2)*(p-x)
  jrow : spin p T = A (k^2) d n*x^2 + C (k^2) G d*T + F
  dr : D (R (k^2)) = 2*R (k^2)*(p-x)
  da : D (A (k^2) d n) = 4*A (k^2) d n*(p-x)
  dm : D (M (k^2) d) = 2*M (k^2) d*(p-x)
  dc : D (C (k^2) G d) = 2*M (k^2) d*(p-x)

namespace Flow

variable {v : ValuationSubring Germ} {k n p T x j G d F a : Germ}
  (h : Flow v k n p T x j G d F)
include h

theorem base (ha : a ∈ alg k) : Est v.valuation p x 0 a a :=
  Est.const h.comp.size (h.pole.base ha).le

theorem delta : Est v.valuation p x 1 (p-x) 1 := by
  simpa only [sub_zero] using (Est.pole h.comp.size).sub (Est.tilt h.comp.size)

theorem base_diff (ha : a ∈ alg k) :
    ∃ u, u ∈ alg k ∧ D a = u*(p-x) := by
  have he : relative (p-x) k ∈ alg k := by
    rw [relative_apply, show derivative ℂ k = k*(p-x) from h.rate, mul_div_cancel_right₀ _ h.step]
    exact self_mem _
  exact ⟨_, derivation_mem he ha, (div_mul_cancel₀ _ h.step).symm⟩

theorem first (ha : a ∈ alg k) : v.valuation (D a) ≤ v.valuation p := by
  obtain ⟨u, hu, hd⟩ := h.base_diff ha
  rw [hd]
  simpa using ((h.base hu).mul h.delta).bound

theorem dx : v.valuation (D x) ≤ v.valuation p := by
  have hh := h.comp.size
  have h₁ := inv_mem (self_mem k)
  have h₂ := mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem h₁ 2)) h.freq
  rw [h.tilt, W]
  apply v.valuation.map_add_le
  · rw [map_pow]; exact hh.square
  apply v.valuation.map_add_le _ ((h.pole.base (pow_mem h.freq 2)).le.trans hh.pole.le)
  apply v.valuation.map_add_le
  · exact (h.pole.base (mul_mem (neg_mem (pow_mem h₁ 4)) (pow_mem h.freq 2))).le.trans hh.pole.le
  · simpa using ((h.base h₂).mul h.comp).bound

theorem dx_small : Est v.valuation p x 2 (D x) 0 :=
  Est.lower h.comp.size (m := 1) (by simpa using h.dx)

theorem rad : Est v.valuation p x 1 (radial p T) (R (k^2)) := by
  have hr := h.base (show R (k^2) ∈ alg k from
    div_mem (neg_mem (pow_mem (self_mem k) 2)) (ofNat_mem _ 4))
  rw [h.r]
  simpa only [mul_one] using hr.mul h.delta

def z (k n p x d : Germ) := A (k^2) d n * (x^2/p)

theorem ang : Est v.valuation p x 1 (spin p T) (L (k^2) G d j (z k n p x d)) := by
  rw [h.jrow]
  simpa only [add_zero, z, L] using (((h.base h.a).mul (Est.ratio h.comp.size)).add
    ((h.base h.c).mul h.comp)).add (h.base h.aux).raise

theorem dp : Est v.valuation p x 2 (D p) (Z (k^2) G d j (z k n p x d)) := by
  have he : D p = (radial p T * p - spin p T * T) / G := by
    apply (eq_div_iff h.nz).mpr
    rw [← h.ge, Tilt.norm, radial, spin]
    ring
  rw [he]
  simpa only [mul_one, Z] using
    (((h.rad.mul (Est.pole h.comp.size)).sub (h.ang.mul h.comp)).div_const
      (h.pole.base (inv_mem h.g)).le)

theorem dt : Est v.valuation p x 2 (D T) (P (k^2) G d j (z k n p x d)) := by
  have he : D T = (radial p T * T + spin p T * p) / G := by
    apply (eq_div_iff h.nz).mpr
    rw [← h.ge, Tilt.norm, radial, spin]
    ring
  rw [he]
  simpa only [mul_one, P] using
    (((h.rad.mul h.comp).add (h.ang.mul (Est.pole h.comp.size))).div_const
      (h.pole.base (inv_mem h.g)).le)

theorem dl : Est v.valuation p x 2 (D (p-x)) (Z (k^2) G d j (z k n p x d)) := by
  rw [map_sub]
  simpa only [sub_zero] using h.dp.sub h.dx_small

theorem second (ha : a ∈ alg k) : v.valuation (D (D a)) ≤ v.valuation p^2 := by
  obtain ⟨u, hu, hd⟩ := h.base_diff ha
  rw [hd, show D (u*(p-x)) = D u*(p-x)+u*D (p-x) from derivative_mul _ _]
  apply v.valuation.map_add_le
  · rw [map_mul, pow_two]
    exact mul_le_mul' (h.first hu) (by simpa using h.delta.bound)
  · exact ((h.base hu).mul h.dl).bound

theorem ddx : v.valuation (D (D x)) ≤ v.valuation p^2 := by
  let a := (2:Germ)*k⁻¹^2*n
  let b := -k⁻¹^4*n^2 + n^2
  have h₁ := inv_mem (self_mem k)
  have ha : a ∈ alg k := mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem h₁ 2)) h.freq
  have hb : b ∈ alg k := add_mem (mul_mem (neg_mem (pow_mem h₁ 4)) (pow_mem h.freq 2))
    (pow_mem h.freq 2)
  have he : D x = x*x + a*T + b := by rw [h.tilt, W]; unfold a b; ring
  rw [he, map_add D, map_add D]
  apply v.valuation.map_add_le _ ((h.first hb).trans (by
    simpa using pow_le_pow_right₀ h.comp.size.pole.le (show 1 ≤ 2 by decide)))
  apply v.valuation.map_add_le
  · simp only [D, derivative_mul]
    have hh := h.comp.size.strict.le
    apply v.valuation.map_add_le <;> rw [map_mul, pow_two]
    · exact mul_le_mul' h.dx hh
    · exact mul_le_mul' hh h.dx
  · simp only [D, derivative_mul]
    apply v.valuation.map_add_le
    · rw [map_mul, pow_two]
      exact mul_le_mul' (h.first ha) (by simpa using h.comp.bound)
    · exact ((h.base ha).mul h.dt).bound

end Flow

end

end QS.ParticularAlg.Joint
