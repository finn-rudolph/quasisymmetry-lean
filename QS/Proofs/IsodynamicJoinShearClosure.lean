module

public import QS.Proofs.IsodynamicJoinShearAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QS.Proofs.IsodynamicJoinGeometryCubic
import QS.Proofs.IsodynamicJoinGeometryPlanar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The closure of the meridian in one variable.

The meridian curve of the join (`QS.IsodynamicJoin.meridian_curve`) solves `x' = 2q`,
`q' = c'(x)`, `z' = -U(x)` with `q² = c(x)`, `U = K - P x / 2`, and has bounded height. The
planar lemmas in the proof of `IsodynamicJoinGeometry` give an arc `t₁ < t₂` from `x = a` to
`x = b` with `q > 0` inside and equal heights `z(t₁) = z(t₂)` at its ends (`planar_arc`,
`planar_close`). So `∫_{t₁}^{t₂} U(x(t)) dt = 0`. On the arc,
`θ(t) = arccos((2x - a - b)/(b - a))` runs from `π` to `0`, `x = meridianX a b θ`, and
`θ' = -|P| √(x - x₀)`, because `c(x) = (P²/4)(x - x₀)(x - a)(b - x)` (Vieta, `cubic_vieta`).
The change of variables `t ↦ θ` (`integral_comp_mul_deriv''`, no improper integral) turns
`∫ U dt` into `closureIntegral / |P|`. -/

public section

namespace QS.JoinShear

open Set

/-- Vieta for the cubic at the join: three distinct roots `x₀, a, b` fix its lower coefficients
(`c(r) = -(P²/4)(r - x₀)(r - a)(r - b)`). -/
theorem cubic_vieta {F₀ A K P x₀ a b : ℝ} (hx₀a : x₀ < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b) :
    K * P - P ^ 2 / 4 * (x₀ + a + b) = 0 ∧
      F₀ - K ^ 2 + P ^ 2 / 4 * (x₀ * a + x₀ * b + a * b) = 0 ∧
      -A ^ 2 - P ^ 2 / 4 * (x₀ * a * b) = 0 := by
  have hE : ∀ r, cubic F₀ A K P r + P ^ 2 / 4 * ((r - x₀) * (r - a) * (r - b)) =
      (K * P - P ^ 2 / 4 * (x₀ + a + b)) * r ^ 2 +
        (F₀ - K ^ 2 + P ^ 2 / 4 * (x₀ * a + x₀ * b + a * b)) * r +
        (-A ^ 2 - P ^ 2 / 4 * (x₀ * a * b)) := by
    intro r; unfold cubic; ring
  generalize K * P - P ^ 2 / 4 * (x₀ + a + b) = α at hE ⊢
  generalize F₀ - K ^ 2 + P ^ 2 / 4 * (x₀ * a + x₀ * b + a * b) = β at hE ⊢
  generalize -A ^ 2 - P ^ 2 / 4 * (x₀ * a * b) = γ at hE ⊢
  have e0 : α * x₀ ^ 2 + β * x₀ + γ = 0 := by
    rw [← hE, (hroots x₀).2 (Or.inl rfl)]; ring
  have ea : α * a ^ 2 + β * a + γ = 0 := by
    rw [← hE, (hroots a).2 (Or.inr (Or.inl rfl))]; ring
  have eb : α * b ^ 2 + β * b + γ = 0 := by
    rw [← hE, (hroots b).2 (Or.inr (Or.inr rfl))]; ring
  have l1 : α * (x₀ + a) + β = 0 := by
    have : (x₀ - a) * (α * (x₀ + a) + β) = 0 := by linear_combination e0 - ea
    exact (mul_eq_zero.1 this).resolve_left (by intro h; linarith)
  have l2 : α * (a + b) + β = 0 := by
    have : (a - b) * (α * (a + b) + β) = 0 := by linear_combination ea - eb
    exact (mul_eq_zero.1 this).resolve_left (by intro h; linarith)
  have hα0 : α = 0 := by
    have : (x₀ - b) * α = 0 := by linear_combination l1 - l2
    exact (mul_eq_zero.1 this).resolve_left (by intro h; linarith)
  have hβ0 : β = 0 := by rw [hα0] at l1; linarith
  have hγ0 : γ = 0 := by rw [hα0, hβ0] at e0; linarith
  exact ⟨hα0, hβ0, hγ0⟩

/-- **The closure integral from the meridian ODE** (in the variable `t`). An orbit of
`x' = 2q`, `q' = c'(x)`, `z' = -U(x)` with `q² = c(x)`, `a ≤ x ≤ b` and bounded `z` forces
`closureIntegral K P x₀ a b = 0`. -/
theorem closureIntegral_of_curve {F₀ A K P x₀ a b : ℝ} (hP : P ≠ 0) (hx₀ : x₀ < 0)
    (ha : 0 < a) (hab : a < b)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    {xf qf zf : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt xf (2 * qf t) t)
    (hq : ∀ t, HasDerivAt qf
      (deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) (xf t)) t)
    (hz : ∀ t, HasDerivAt zf (-(K - P * xf t / 2)) t)
    (hE : ∀ t, qf t ^ 2 = xf t * F₀ - A ^ 2 - xf t * (K - P * xf t / 2) ^ 2)
    (hxab : ∀ t, a ≤ xf t ∧ xf t ≤ b)
    (hzb : BddAbove (Set.range zf) ∧ BddBelow (Set.range zf)) :
    closureIntegral K P x₀ a b = 0 := by
  obtain ⟨v1, v2, v3⟩ := cubic_vieta (by linarith) hab hroots
  have hP2 : 0 < P ^ 2 / 4 := by positivity
  have hfac : ∀ r, r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 =
      -(P ^ 2 / 4) * ((r - x₀) * (r - a) * (r - b)) := fun r => by
    linear_combination r ^ 2 * v1 + r * v2 + v3
  have hdc : ∀ r, deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) r =
      -(P ^ 2 / 4) * ((r - a) * (r - b) + (r - x₀) * (r - b) + (r - x₀) * (r - a)) := by
    intro r
    rw [QS.IsodynamicJoin.deriv_cubic]
    linear_combination (2 * r) * v1 + v2
  have hca : a * F₀ - A ^ 2 - a * (K - P * a / 2) ^ 2 = 0 := by rw [hfac]; ring
  have hcb : b * F₀ - A ^ 2 - b * (K - P * b / 2) ^ 2 = 0 := by rw [hfac]; ring
  have hpos : ∀ r, a < r → r < b → 0 < r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 := by
    intro r h1 h2
    rw [hfac]
    exact QS.IsodynamicJoin.pos_factor hP2 (by linarith) h1 h2
  have hda : 0 < deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) a := by
    rw [hdc]
    have h1 : 0 < (a - x₀) * (b - a) := mul_pos (by linarith) (by linarith)
    have e : (a - a) * (a - b) + (a - x₀) * (a - b) + (a - x₀) * (a - a) =
        -((a - x₀) * (b - a)) := by ring
    rw [e, neg_mul_neg]
    exact mul_pos hP2 h1
  have hdb : deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) b < 0 := by
    rw [hdc]
    have h1 : 0 < (b - x₀) * (b - a) := mul_pos (by linarith) (by linarith)
    have e : (b - a) * (b - b) + (b - x₀) * (b - b) + (b - x₀) * (b - a) =
        (b - x₀) * (b - a) := by ring
    rw [e, neg_mul]
    exact neg_neg_of_pos (mul_pos hP2 h1)
  have hcc : Continuous (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) := by fun_prop
  have hcc' : Continuous (deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)) := by
    rw [funext hdc]; fun_prop
  have hturn := QS.IsodynamicJoin.planar_turn_after
    (c := fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)
    hab hcc hcc' hca hcb hpos hda hdb hx hq hE hxab
  have hrefl : ∀ t₁, qf t₁ = 0 → ∀ s, xf (t₁ + s) = xf (t₁ - s) ∧ qf (t₁ + s) = -qf (t₁ - s) ∧
      zf (t₁ + s) + zf (t₁ - s) = 2 * zf t₁ := fun t₁ h0 s =>
    QS.IsodynamicJoin.planar_reflect ha hab.le hx hq hz hxab h0 s
  have hroot : ∀ r, a ≤ r → r ≤ b →
      (r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 = 0 ↔ r = a ∨ r = b) := by
    intro r h1 h2
    rw [← cubic_eq, hroots r]
    constructor
    · rintro (h | h | h)
      · exfalso; linarith
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  obtain ⟨t₁, t₂, h12, h1, h2, hxa, hxb, hqpos⟩ := QS.IsodynamicJoin.planar_arc
    (c := fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) hab hroot hda.ne' hdb.ne
    hx hq hE hxab hturn (fun t₁ h s => ⟨(hrefl t₁ h s).1, (hrefl t₁ h s).2.1⟩)
  obtain ⟨hz12, -⟩ := QS.IsodynamicJoin.planar_close hrefl hzb h12 h1 h2
  -- `∫ U dt = 0` over the arc
  have hxc : Continuous xf := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hUint : ∫ t in t₁..t₂, (K - P * xf t / 2) = 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := zf)
      (f' := fun t => -(K - P * xf t / 2)) (a := t₁) (b := t₂) (fun t _ => hz t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_neg, hz12, sub_self] at hint
    linarith
  -- `a < x < b` inside the arc
  have hmono : StrictMonoOn xf (Icc t₁ t₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂) hxc.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hx t).deriv]
    linarith [hqpos t ht.1 ht.2]
  have hin : ∀ t ∈ Ioo t₁ t₂, a < xf t ∧ xf t < b := by
    intro t ht
    have e1 := hmono ⟨le_rfl, h12.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have e2 := hmono ⟨ht.1.le, ht.2.le⟩ ⟨h12.le, le_rfl⟩ ht.2
    rw [hxa] at e1; rw [hxb] at e2
    exact ⟨e1, e2⟩
  -- the angle variable on the arc
  have hba : 0 < b - a := by linarith
  set u : ℝ → ℝ := fun t => (2 * xf t - a - b) / (b - a) with hu
  set θ : ℝ → ℝ := fun t => Real.arccos (u t) with hθ
  set θ' : ℝ → ℝ := fun t => -(|P| * Real.sqrt (xf t - x₀)) with hθ'
  have hPa : 0 < |P| := abs_pos.2 hP
  have hu1 : ∀ t, -1 ≤ u t ∧ u t ≤ 1 := by
    intro t
    have := hxab t
    simp only [hu]
    constructor
    · rw [le_div_iff₀ hba]; linarith
    · rw [div_le_iff₀ hba]; linarith
  have hxu : ∀ t, meridianX a b (θ t) = xf t := by
    intro t
    have hc : Real.cos (θ t) = u t := Real.cos_arccos (hu1 t).1 (hu1 t).2
    unfold meridianX
    rw [hc]
    simp only [hu]
    field_simp
    ring
  have hderθ : ∀ t ∈ Ioo t₁ t₂, HasDerivAt θ (θ' t) t := by
    intro t ht
    obtain ⟨hxa', hxb'⟩ := hin t ht
    have hq0 := hqpos t ht.1 ht.2
    have hlo : -1 < u t := by simp only [hu]; rw [lt_div_iff₀ hba]; linarith
    have hhi : u t < 1 := by simp only [hu]; rw [div_lt_iff₀ hba]; linarith
    have hu' : HasDerivAt u (2 * (2 * qf t) / (b - a)) t := by
      have := ((((hx t).const_mul 2).sub_const a).sub_const b).div_const (b - a)
      simpa only [hu] using this
    have harc := (Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp t hu'
    have h1u : 0 < 1 - u t ^ 2 := by nlinarith
    set D := Real.sqrt (1 - u t ^ 2) with hD
    have hDpos : 0 < D := Real.sqrt_pos.2 h1u
    set S := Real.sqrt (xf t - x₀) with hS
    have hSpos : 0 < S := Real.sqrt_pos.2 (by linarith)
    have hD2 : (b - a) ^ 2 * D ^ 2 = 4 * ((xf t - a) * (b - xf t)) := by
      rw [hD, Real.sq_sqrt h1u.le]
      simp only [hu]
      field_simp
      ring
    have hS2 : S ^ 2 = xf t - x₀ := by rw [hS, Real.sq_sqrt (by linarith)]
    have key : 2 * (2 * qf t) = (b - a) * D * (|P| * S) := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
      have hq2 := hE t
      rw [hfac] at hq2
      have hP2' : |P| ^ 2 = P ^ 2 := sq_abs P
      have : ((b - a) * D * (|P| * S)) ^ 2 = (b - a) ^ 2 * D ^ 2 * |P| ^ 2 * S ^ 2 := by ring
      rw [this, hD2, hP2', hS2]
      linear_combination 16 * hq2
    refine harc.congr_deriv ?_
    rw [key]
    simp only [hθ']
    field_simp
    rfl
  have hθc : Continuous θ := by
    simp only [hθ, hu]
    exact Real.continuous_arccos.comp (by fun_prop)
  have hθ'c : Continuous θ' := by simp only [hθ']; fun_prop
  -- the integrand in the angle variable
  have hmx : ∀ σ, a ≤ meridianX a b σ := by
    intro σ
    have := Real.neg_one_le_cos σ
    unfold meridianX
    nlinarith
  set g : ℝ → ℝ := fun σ =>
    (K - P * meridianX a b σ / 2) / (-(|P| * Real.sqrt (meridianX a b σ - x₀))) with hg
  have hgc : Continuous g := by
    simp only [hg]
    refine Continuous.div (by unfold meridianX; fun_prop) (by unfold meridianX; fun_prop) ?_
    intro σ
    have : 0 < Real.sqrt (meridianX a b σ - x₀) := Real.sqrt_pos.2 (by linarith [hmx σ])
    have : 0 < |P| * Real.sqrt (meridianX a b σ - x₀) := mul_pos hPa this
    linarith
  have hcv := intervalIntegral.integral_comp_mul_deriv'' (a := t₁) (b := t₂) (f := θ) (f' := θ')
    (g := g) hθc.continuousOn
    (fun t ht => by
      rw [min_eq_left h12.le, max_eq_right h12.le] at ht
      exact (hderθ t ht).hasDerivWithinAt)
    hθ'c.continuousOn hgc.continuousOn
  have hθ1 : θ t₁ = Real.pi := by
    simp only [hθ, hu, hxa]
    rw [show (2 * a - a - b) / (b - a) = -1 by field_simp; ring]
    exact Real.arccos_neg_one
  have hθ2 : θ t₂ = 0 := by
    simp only [hθ, hu, hxb]
    rw [show (2 * b - a - b) / (b - a) = 1 by field_simp; ring]
    exact Real.arccos_one
  rw [hθ1, hθ2, intervalIntegral.integral_symm 0 Real.pi] at hcv
  have hlhs : ∫ t in t₁..t₂, (g ∘ θ) t * θ' t = ∫ t in t₁..t₂, (K - P * xf t / 2) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hSpos : 0 < Real.sqrt (xf t - x₀) := Real.sqrt_pos.2 (by linarith [(hxab t).1])
    have hne : -(|P| * Real.sqrt (xf t - x₀)) ≠ 0 := by
      have := mul_pos hPa hSpos; linarith
    simp only [Function.comp_def, hg, hθ', hxu]
    exact div_mul_cancel₀ _ hne
  have hrhs : ∫ σ in (0 : ℝ)..Real.pi, g σ = -(|P|⁻¹ * closureIntegral K P x₀ a b) := by
    unfold closureIntegral
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [hg]
    have hSpos : 0 < Real.sqrt (meridianX a b σ - x₀) := Real.sqrt_pos.2 (by linarith [hmx σ])
    field_simp
  rw [hlhs, hUint, hrhs, neg_neg] at hcv
  have := mul_eq_zero.1 hcv.symm
  rcases this with h | h
  · exact absurd h (inv_ne_zero hPa.ne')
  · exact h

end QS.JoinShear
