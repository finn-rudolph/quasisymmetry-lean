module

public import QS.Lib.ParticularAlgAngular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Prescribed norm and the degeneration A=0. The linear equation for rotation is used without
dividing by A. -/

@[expose] public section

namespace QS.ParticularAlg.Speed

open Tilt LaurentSeries

noncomputable section

structure Prescribed (k n x p T i b pp d f : Germ) : Prop where
  hk : Transcendental ℂ k
  hn : n ≠ 0
  hm : n ∈ alg k
  hG : norm p T ∈ alg k
  hg : norm p T ≠ 0
  hp : p ∉ alg k
  hs : p-x ≠ 0
  Dk : derivative ℂ k = k * (p-x)
  DX : derivative ℂ x = x^2 + W k n T
  Q : law k n x p T i b pp d f = 0

variable {k n x p T i b pp d f H : Germ}

namespace Prescribed

variable (h : Prescribed k n x p T i b pp d f)

include h

theorem pole : ∃ V, Pole k x V :=
  pole_of_trans fun hx => h.hp (conic_tilt h.hG h.hg h.hk.ne_zero h.hn h.hm h.hs h.Dk h.DX hx)

theorem system :
    ∃ U V : Germ, U ∈ alg k ∧ V ∈ alg k ∧ Rates k n x p T U V ∧
      speedCoeff k n T (norm p T) U ≠ 0 ∧
      beta p T = rhs k n x p T i b pp d f (norm p T) U V / speedCoeff k n T (norm p T) U := by
  let E := relative (p-x)
  have he : E k ∈ alg k := by
    rw [relative_apply, h.Dk, mul_div_cancel_right₀ _ h.hs]
    exact self_mem k
  let U := E (norm p T)
  have hU := derivation_mem he h.hG
  have hr : Rates k n x p T U (E U) := by
    refine ⟨h.hg, ?_, ?_, h.DX⟩
    · unfold U E; rw [relative_apply, mul_div_cancel₀ _ h.hs]
    · rw [relative_apply, mul_div_cancel₀ _ h.hs]
  have hc := conic_coeff h.hk.ne_zero h.hn h.hm h.hG h.hg hU h.hp
  refine ⟨U, E U, hU, derivation_mem he hU, hr, hc, (eq_div_iff hc).mpr ?_⟩
  rw [mul_comm]
  exact hr.solve h.Q

theorem forced_rates (hH : derivative ℂ H = 0) (he : norm p T = H - k^2/4) :
    Rates k n x p T (-(k^2)/2) (-(k^2)) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hr (u : Germ) : relative 1 u = derivative ℂ u := by rw [relative_apply, div_one]
  have h₂' : relative 1 (2⁻¹) = 0 := by
    simpa only [map_inv₀, map_ofNat] using (relative 1).map_algebraMap ((2 : ℂ)⁻¹)
  have h₄' : relative 1 (4⁻¹) = 0 := by
    simpa only [map_inv₀, map_ofNat] using (relative 1).map_algebraMap ((4 : ℂ)⁻¹)
  refine ⟨h.hg, ?_, ?_, h.DX⟩
  · rw [he, div_eq_mul_inv, ← hr, map_sub, Derivation.leibniz, h₄', smul_zero, zero_add,
      smul_eq_mul, Origin.d_sq, hr, hr, hH, h.Dk]
    ring
  · rw [div_eq_mul_inv, ← hr, Derivation.leibniz, h₂', smul_zero, zero_add,
      smul_eq_mul, map_neg, Origin.d_sq, hr, h.Dk]
    ring

end Prescribed

def constantPart (k n i pp d f g : Germ) :=
  n^2 * (2*k^2 - 2*k⁻¹^2 + 8*g*k⁻¹^4 + d*k⁻¹^2 + k^2*f + 2*(g-i^2)) +
    4*n*i - 2*pp - 8*n*i*g*k⁻¹^2

def forcedRhs (k n x p T i b pp d f g H : Germ) :=
  (d-3)*k^2*x^2 + (4*(i^2-H)*p + 12*b*T + 6*n*k^2*b)*x -
    12*n*b*p*k⁻¹^2 + 4*n*((i^2-3*g)*k⁻¹^2-d)*T + constantPart k n i pp d f g

private theorem forced_identity {g : Germ} (hk : k ≠ 0) (he : g = H - k^2/4) :
    rhs k n x p T i b pp d f g (-(k^2)/2) (-(k^2)) =
      forcedRhs k n x p T i b pp d f g H := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have h : H = g + k^2/4 := by rw [he]; ring
  rw [h]
  unfold rhs forcedRhs constantPart equation W
  generalize alpha x p g (-(k^2)/2) = u
  field_simp
  ring

/-- The equation for β when the prescribed norm is H − k²/4 with H constant. -/
theorem Prescribed.forced (h : Prescribed k n x p T i b pp d f)
    (hH : derivative ℂ H = 0) (he : norm p T = H - k^2/4) :
    4*n*norm p T*k⁻¹^2 * beta p T = forcedRhs k n x p T i b pp d f (norm p T) H := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hr := (h.forced_rates hH he).solve h.Q
  have h₀ : speedCoeff k n T (norm p T) (-(k^2)/2) = 4*n*norm p T*k⁻¹^2 := by
    unfold speedCoeff
    ring
  rw [h₀, forced_identity h.hk.ne_zero he] at hr
  exact hr

end

end QS.ParticularAlg.Speed
