module

public import QS.Defs.Frenet
public import QS.Defs.Rotation
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-! The circular-orbit corollary of `ClosedFrenetCircle` (`statements/ClosedFrenetCircle.md`).
On the circle the velocity is `σ e × (η - o)` with `|σ| = c / r`; continuity makes `σ` constant,
the orbit is then the rotation at rate `σ`, period `2π` makes `σ` an integer and injectivity on
`[0, 2π)` makes it `±1`. -/

public section

namespace QS

/-- The core of the corollary: the orbit is the rotation about `e` at angular rate `ω = ±1`. -/
theorem constantSpeedOrbit_core {Γ : Set E3} {o e : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o e r)
    {K : E3 → E3} {η : ℝ → E3} {c : ℝ} (hη : IsConstantSpeedOrbit Γ K η c) :
    ∃ ω : ℝ, (ω = 1 ∨ ω = -1) ∧ c = r ∧ (∀ v, deriv η v = ω • cross e (η v - o)) ∧
      ∀ v, η v - o = Real.cos (ω * v) • (η 0 - o) + Real.sin (ω * v) • cross e (η 0 - o) := by
  obtain ⟨he, hr, hΓeq⟩ := hΓ
  have hmem : ∀ v, inner ℝ (η v - o) e = 0 ∧ ‖η v - o‖ = r := by
    intro v
    have hv : η v ∈ Γ := hη.image ▸ Set.mem_range_self v
    rw [hΓeq] at hv
    exact hv
  have hdiff : Differentiable ℝ η := hη.curve.contDiff.differentiable one_ne_zero
  have hcont' : Continuous (deriv η) := hη.curve.contDiff.continuous_deriv_one
  have hcont : Continuous η := hη.curve.contDiff.continuous
  have hy : ∀ v, HasDerivAt (fun v => η v - o) (deriv η v) v :=
    fun v => (hdiff v).hasDerivAt.sub_const o
  have h1 : ∀ v, inner ℝ (deriv η v) (η v - o) = 0 := by
    intro v
    rw [real_inner_comm]
    exact inner_eq_zero_of_norm_const (hy v) (fun t => (hmem t).2)
  have h2 : ∀ v, inner ℝ (deriv η v) e = 0 := by
    intro v
    have := inner_deriv_sum_eq_zero (hy v) (hasDerivAt_const v e) (fun t => (hmem t).1)
    simpa using this
  have hy0 : ∀ v, η v - o ≠ 0 := by
    intro v h0
    have := (hmem v).2
    rw [h0, norm_zero] at this
    exact hr.ne this
  set σ : ℝ → ℝ := fun v => (r ^ 2)⁻¹ * inner ℝ (deriv η v) (cross e (η v - o)) with hσdef
  have hσ : ∀ v, deriv η v = σ v • cross e (η v - o) := by
    intro v
    have := eq_smul_cross_of_perp he (hmem v).1 (hy0 v) (h1 v) (h2 v)
    rw [(hmem v).2] at this
    exact this
  have hσabs : ∀ v, |σ v| = c / r := by
    intro v
    have hs := hη.speed v
    rw [hσ v, norm_smul, norm_cross_of_perp he (hmem v).1, (hmem v).2, Real.norm_eq_abs] at hs
    rw [← hs]
    field_simp
  have hc : 0 < c := by
    rw [← hη.speed 0]
    exact norm_pos_iff.mpr (hη.curve.deriv_ne_zero 0)
  have hcr : 0 < c / r := div_pos hc hr
  have hσcont : Continuous σ :=
    continuous_const.mul (hcont'.inner (continuous_cross continuous_const (hcont.sub continuous_const)))
  have hσconst : ∀ v, σ v = σ 0 := by
    intro v
    by_contra hne
    have hneg : σ v = -σ 0 := by
      rcases abs_eq_abs.mp ((hσabs v).trans (hσabs 0).symm) with h | h
      · exact absurd h hne
      · exact h
    have h0mem : (0 : ℝ) ∈ Set.uIcc (σ 0) (σ v) := by
      rw [hneg, Set.mem_uIcc]
      rcases le_total 0 (σ 0) with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hσcont.continuousOn h0mem
    have := hσabs t
    rw [ht, abs_zero] at this
    exact hcr.ne this
  set ω := σ 0 with hωdef
  have hode : ∀ v, HasDerivAt (fun v => η v - o) (ω • cross e (η v - o)) v := by
    intro v
    rw [← hσconst v, ← hσ v]
    exact hy v
  have hparam := eq_of_rotation_ode he (hmem 0).1 hode
  have hper : η (2 * Real.pi) = η 0 := by simpa using hη.curve.periodic 0
  have hcos : Real.cos (ω * (2 * Real.pi)) = 1 := by
    apply cos_eq_one_of_rotation_eq (hy0 0) (e := e)
    rw [← hparam (2 * Real.pi), hper]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hcos
  have hωm : ω = m := by
    have := Real.two_pi_pos
    have h' : ((m : ℝ) - ω) * (2 * Real.pi) = 0 := by rw [sub_mul, hm, sub_self]
    rcases mul_eq_zero.mp h' with h | h
    · linarith
    · linarith
  have hωabs : |ω| = c / r := hσabs 0
  have hge : 1 ≤ |ω| := by
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [hωm, Int.cast_zero, abs_zero] at hωabs
      exact hcr.ne hωabs
    rw [hωm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm0
  have hle : |ω| ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    set t := 2 * Real.pi / |ω| with htdef
    have hωpos : 0 < |ω| := by linarith
    have ht0 : 0 < t := div_pos Real.two_pi_pos hωpos
    have ht1 : t < 2 * Real.pi := div_lt_self Real.two_pi_pos hgt
    have hct : Real.cos (ω * t) = 1 := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos ht0, htdef, mul_div_cancel₀ _ hωpos.ne',
        Real.cos_two_pi]
    have hηt : η t = η 0 := by
      have := hparam t
      rw [rotation_eq_of_cos_eq_one hct] at this
      exact sub_left_injective this
    have := hη.curve.injOn ⟨ht0.le, ht1⟩ ⟨le_rfl, Real.two_pi_pos⟩ hηt
    exact ht0.ne' this
  have hω1 : |ω| = 1 := le_antisymm hle hge
  have hcr1 : c = r := by
    rw [hω1] at hωabs
    field_simp at hωabs
    linarith
  have hω : ω = 1 ∨ ω = -1 := (abs_eq zero_le_one).mp hω1
  refine ⟨ω, hω, hcr1, fun v => ?_, hparam⟩
  rw [hσ v, hσconst v]

/-- The second conjunct of `QS.ClosedFrenetCircle`. -/
theorem closedFrenetCircle_orbit (Γ : Set E3) (o e : E3) (r : ℝ) (hΓ : IsAxisCircle Γ o e r)
    (K : E3 → E3) (η : ℝ → E3) (c : ℝ) (hη : IsConstantSpeedOrbit Γ K η c) :
    c = r ∧ ∃! n : E3, (n = e ∨ n = -e) ∧ ∀ x ∈ Γ, K x = cross n (x - o) := by
  obtain ⟨ω, hω, hcr1, hvel, -⟩ := constantSpeedOrbit_core hΓ hη
  obtain ⟨he, hr, hΓeq⟩ := hΓ
  have hmem : ∀ v, inner ℝ (η v - o) e = 0 ∧ ‖η v - o‖ = r := by
    intro v
    have hv : η v ∈ Γ := hη.image ▸ Set.mem_range_self v
    rw [hΓeq] at hv
    exact hv
  have hK : ∀ x ∈ Γ, K x = cross (ω • e) (x - o) := by
    intro x hx
    rw [← hη.image] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [← hη.velocity v, hvel v, cross_smul_left']
  have hne : cross e (η 0 - o) ≠ 0 := by
    intro h0
    have := norm_cross_of_perp he (hmem 0).1
    rw [h0, norm_zero, (hmem 0).2] at this
    exact hr.ne this
  refine ⟨hcr1, ω • e, ⟨?_, hK⟩, ?_⟩
  · rcases hω with h | h
    · left; rw [h, one_smul]
    · right; rw [h, neg_one_smul]
  · rintro n ⟨hn, hKn⟩
    have hx0 : η 0 ∈ Γ := hη.image ▸ Set.mem_range_self 0
    have heq : cross n (η 0 - o) = cross (ω • e) (η 0 - o) := (hKn _ hx0).symm.trans (hK _ hx0)
    rcases hn with rfl | rfl <;> rcases hω with h | h <;>
      simp only [h, one_smul, neg_one_smul, cross_neg_left'] at heq ⊢
    · exfalso
      exact hne (by
        have : (2 : ℝ) • cross n (η 0 - o) = 0 := by rw [two_smul]; nth_rewrite 2 [heq]; simp
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero)
    · exfalso
      exact hne (by
        have : (2 : ℝ) • cross e (η 0 - o) = 0 := by rw [two_smul]; nth_rewrite 2 [← heq]; simp
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero)

end QS
