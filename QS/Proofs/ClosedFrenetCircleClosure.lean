module

public import QS.Defs.Frenet
public import QS.Defs.Rotation
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import QS.Lib.FrenetFrame
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module

/-! The closed-curve half of `ClosedFrenetCircle` (`statements/ClosedFrenetCircle.md`). `τT + κL`
is constant; pairing it with the closed displacement gives `τ P = 0`. Then the binormal and
the centre of curvature are constant, and the curve is the rotation of `γ 0 - o` about `L` at
rate `κ`. -/

public section

namespace QS

namespace HasConstantFrenetData

variable {γ : ℝ → E3} {P κ τ : ℝ}

/-- Closure kills constant torsion. -/
theorem torsion_eq_zero (h : HasConstantFrenetData γ P κ τ) : τ = 0 := by
  set c : E3 := τ • deriv γ 0 + κ • Frenet.binormal γ 0 with hcdef
  have hc : ∀ s, τ • deriv γ s + κ • Frenet.binormal γ s = c := by
    intro s
    have hd : ∀ t, HasDerivAt (fun t => τ • deriv γ t + κ • Frenet.binormal γ t) 0 t := by
      intro t
      have H := ((h.hasDerivAt_tangent t).const_smul τ).add ((h.hasDerivAt_binormal t).const_smul κ)
      convert H using 1
      rw [smul_smul, smul_smul, ← add_smul]
      simp only [mul_neg, mul_comm κ τ, add_neg_cancel, zero_smul]
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  have hf : ∀ s, HasDerivAt (fun s => inner ℝ c (γ s) - τ * s) 0 s := by
    intro s
    have h1 := (hasDerivAt_const s c).inner ℝ (h.differentiable s).hasDerivAt
    have h2 : inner ℝ c (deriv γ s) = τ := by
      rw [← hc s, inner_add_left, inner_smul_left, inner_smul_left, h.norm_tangent_sq,
        inner_binormal_tangent]
      simp
    have h3 : HasDerivAt (fun s : ℝ => τ * s) τ s := by
      simpa using (hasDerivAt_id s).const_mul τ
    have H := h1.sub h3
    rw [h2, inner_zero_left, add_zero, sub_self] at H
    exact H
  have hP := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) P 0
  have hper : γ P = γ 0 := by simpa using h.periodic 0
  simp only [hper, mul_zero, sub_zero] at hP
  have : τ * P = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_right h.period_pos.ne'

/-- The explicit circle: constant centre of curvature `o`, constant binormal `e`, and rotation of
`γ 0 - o` about `e` at rate `κ`. -/
theorem exists_circle_param (h : HasConstantFrenetData γ P κ τ) :
    ∃ o e : E3, ‖e‖ = 1 ∧ inner ℝ (γ 0 - o) e = 0 ∧ ‖γ 0 - o‖ = κ⁻¹ ∧
      (∀ s, γ s + κ⁻¹ • Frenet.normal γ s = o ∧ Frenet.binormal γ s = e) ∧
      (∀ s, γ s - o = -κ⁻¹ • Frenet.normal γ s) ∧
      ∀ s, γ s - o = Real.cos (κ * s) • (γ 0 - o) + Real.sin (κ * s) • cross e (γ 0 - o) := by
  have hτ := h.torsion_eq_zero
  have hκ := h.curvature_pos
  set o : E3 := γ 0 + κ⁻¹ • Frenet.normal γ 0 with hodef
  set e : E3 := Frenet.binormal γ 0 with hedef
  have hL : ∀ s, Frenet.binormal γ s = e := by
    intro s
    have hd : ∀ t, HasDerivAt (Frenet.binormal γ) 0 t := fun t => by
      simpa [hτ] using h.hasDerivAt_binormal t
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  have ho : ∀ s, γ s + κ⁻¹ • Frenet.normal γ s = o := by
    intro s
    have hd : ∀ t, HasDerivAt (fun t => γ t + κ⁻¹ • Frenet.normal γ t) 0 t := by
      intro t
      have H := (h.differentiable t).hasDerivAt.add ((h.hasDerivAt_normal t).const_smul κ⁻¹)
      convert H using 1
      rw [hτ, zero_smul, add_zero, smul_smul, mul_neg, inv_mul_cancel₀ hκ.ne', neg_smul, one_smul,
        add_neg_cancel]
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  have hy : ∀ s, γ s - o = -κ⁻¹ • Frenet.normal γ s := by
    intro s
    rw [← ho s]
    module
  have he : ‖e‖ = 1 := h.norm_binormal 0
  have hNe : ∀ s, inner ℝ (Frenet.normal γ s) e = 0 := by
    intro s
    rw [← hL s]
    exact inner_normal_binormal s
  have hye : ∀ s, inner ℝ (γ s - o) e = 0 := by
    intro s
    rw [hy s, inner_smul_left, hNe s, mul_zero]
  have hode : ∀ s, HasDerivAt (fun s => γ s - o) (κ • cross e (γ s - o)) s := by
    intro s
    have H := (h.differentiable s).hasDerivAt.sub_const o
    convert H using 1
    rw [hy s, ← hL s, binormal_eq, cross_smul_right', cross_swap, cross_cross_eq,
      real_inner_self_eq_norm_sq, h.norm_normal s, real_inner_comm, h.inner_tangent_normal s]
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hκ.ne']
    simp
  refine ⟨o, e, he, hye 0, ?_, fun s => ⟨ho s, hL s⟩, hy, fun s => eq_of_rotation_ode he (hye 0) hode s⟩
  rw [hy 0, norm_smul, h.norm_normal 0, mul_one, norm_neg, norm_inv, Real.norm_eq_abs,
    abs_of_pos hκ]

/-- Without injectivity the period counts whole turns: `P = n · 2π/κ` with `n ≥ 1`. -/
theorem exists_nat_period (h : HasConstantFrenetData γ P κ τ) :
    ∃ n : ℕ, 0 < n ∧ P = n * (2 * Real.pi / κ) := by
  have hκ := h.curvature_pos
  obtain ⟨o, e, -, -, han, -, -, hparam⟩ := h.exists_circle_param
  have ha0 : γ 0 - o ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at han
    exact (inv_pos.mpr hκ).ne han
  have hper : γ P = γ 0 := by simpa using h.periodic 0
  have hcos : Real.cos (κ * P) = 1 := by
    apply cos_eq_one_of_rotation_eq ha0 (e := e)
    rw [← hparam P, hper]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hcos
  have hκP : 0 < κ * P := mul_pos hκ h.period_pos
  have hmpos : (0 : ℝ) < m := by
    by_contra hle
    rw [not_lt] at hle
    have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle Real.two_pi_pos.le
    linarith
  have hm0 : 0 < m := by exact_mod_cast hmpos
  refine ⟨m.toNat, by omega, ?_⟩
  have hcast : ((m.toNat : ℕ) : ℝ) = m := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  rw [hcast, ← mul_div_assoc, hm, mul_div_cancel_left₀ _ hκ.ne']

end HasConstantFrenetData

open HasConstantFrenetData in
/-- The first conjunct of `QS.ClosedFrenetCircle`. -/
theorem closedFrenetCircle_closure (γ : ℝ → E3) (P κ τ : ℝ) (h : HasConstantFrenetData γ P κ τ) :
    τ = 0 ∧
    (∃ o e : E3, IsAxisCircle (Set.range γ) o e κ⁻¹ ∧
      ∀ s, γ s + κ⁻¹ • Frenet.normal γ s = o ∧ Frenet.binormal γ s = e) ∧
    (Set.InjOn γ (Set.Ico 0 P) →
      P = 2 * Real.pi / κ ∧ Set.BijOn γ (Set.Ico 0 P) (Set.range γ)) := by
  have hκ := h.curvature_pos
  obtain ⟨o, e, he, hae, han, hoe, hy, hparam⟩ := h.exists_circle_param
  set a := γ 0 - o with hadef
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at han
    exact (inv_pos.mpr hκ).ne han
  refine ⟨h.torsion_eq_zero, ⟨o, e, ⟨he, inv_pos.mpr hκ, ?_⟩, hoe⟩, fun hinj => ⟨?_, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hy s, inner_smul_left, ← (hoe s).2, inner_normal_binormal, mul_zero]
      · rw [hy s, norm_smul, h.norm_normal s, mul_one, norm_neg, norm_inv, Real.norm_eq_abs,
          abs_of_pos hκ]
    · rintro ⟨hx1, hx2⟩
      obtain ⟨θ, hθ⟩ := exists_angle_of_mem_circle he hae hx1 (hx2.trans han.symm)
      refine ⟨θ / κ, ?_⟩
      have := hparam (θ / κ)
      rw [mul_div_cancel₀ θ hκ.ne', ← hθ] at this
      exact sub_left_injective this
  · have h2π : γ (2 * Real.pi / κ) = γ 0 := by
      have := hparam (2 * Real.pi / κ)
      rw [mul_div_cancel₀ _ hκ.ne', Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul,
        add_zero] at this
      exact sub_left_injective this
    have hpos : 0 < 2 * Real.pi / κ := div_pos Real.two_pi_pos hκ
    rcases lt_trichotomy P (2 * Real.pi / κ) with hlt | heq | hgt
    · exfalso
      have hper : γ P = γ 0 := by simpa using h.periodic 0
      have hcos : Real.cos (κ * P) = 1 := by
        apply cos_eq_one_of_rotation_eq ha0 (e := e)
        rw [← hparam P, hper]
      have hκP : κ * P < 2 * Real.pi := by
        rw [lt_div_iff₀ hκ] at hlt
        linarith
      have hκP0 : 0 < κ * P := mul_pos hκ h.period_pos
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hκP).mp hcos
      linarith
    · exact heq
    · exfalso
      have := hinj ⟨hpos.le, hgt⟩ ⟨le_rfl, h.period_pos⟩ h2π
      exact hpos.ne' this
  · refine ⟨fun s _ => Set.mem_range_self s, hinj, ?_⟩
    rintro x ⟨s, rfl⟩
    obtain ⟨y, hy, hys⟩ := h.periodic.exists_mem_Ico₀ h.period_pos s
    exact ⟨y, hy, hys.symm⟩

end QS
