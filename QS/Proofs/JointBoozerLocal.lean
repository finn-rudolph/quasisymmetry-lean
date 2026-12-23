module

public import QS.Proofs.JointBoozerFlow
public import QS.Proofs.JointBoozerFamily
public import QS.Proofs.JointBoozerCompose
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The local smooth family of joint charts (`JointBoozerAtlas`, part 1,
`statements/JointBoozerAtlas.md`), from the flow lemma `flow_smooth`.

Choose local origins and transport the cycles to obtain smooth families. In every joint chart
the flow of the frame field `W_a` (Boozer values `a ∈ ℝ²`) for time one is a translation of
the angles by `P⁻¹ a` (`hasDerivAt_chartFlow`). Hence the transport `G(t, a)` of a base point
`x_t ∈ S_t` for the Boozer values `a`, read in arbitrarily chosen charts of the leaves, is the
time-one flow of `(a, x) ↦ (0, W_a x)` and so is smooth (`contDiffAt_transport`). Its periods
`G(t, a) = x_t` form the lattice `Λ_t = P_t(2πℤ²)`. The inverse function theorem continues a
basis of `Λ_{t₀}` to smooth periods `a₁(t), a₂(t)`; by compactness of `[0,1]²` and local
injectivity of `G` near `(t₀, 0)` they stay a basis (`eventually_lattice`, `isUnit_of_frac`),
and `X_t u = G(t, (u₁ a₁(t) + u₂ a₂(t))/2π)` is a smooth family of joint charts
(`isJointChart_of_periods`). -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff Topology
open Filter

/-! ### The angle step of a chart -/

/-- The determinant of the row matrix of a chart. -/
noncomputable def rowDet (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3) : ℝ :=
  rowB B X (1, 0) * rowC B s X (0, 1) - rowB B X (0, 1) * rowC B s X (1, 0)

/-- The angle step realizing the Boozer values `a` in the chart `X`: the inverse row matrix. -/
noncomputable def angleStep (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  linAngles (rowC B s X (0, 1) / rowDet B s X) (-rowB B X (0, 1) / rowDet B s X)
    (-rowC B s X (1, 0) / rowDet B s X) (rowB B X (1, 0) / rowDet B s X)

section Step

variable {V S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}

theorem rowDet_ne_zero (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X) :
    rowDet B s X ≠ 0 :=
  chart_det_ne_zero hF hX (chart_rows hX).1 (chart_rows hX).2

theorem rows_angleStep (hΔ : rowDet B s X ≠ 0) (a : ℝ × ℝ) :
    rowB B X (1, 0) * (angleStep B s X a).1 + rowB B X (0, 1) * (angleStep B s X a).2 = a.1 ∧
      rowC B s X (1, 0) * (angleStep B s X a).1 + rowC B s X (0, 1) * (angleStep B s X a).2 =
        a.2 := by
  unfold rowDet at hΔ
  simp only [angleStep, linAngles_apply, rowDet]
  generalize rowB B X (1, 0) = b1 at *
  generalize rowB B X (0, 1) = b2 at *
  generalize rowC B s X (1, 0) = c1 at *
  generalize rowC B s X (0, 1) = c2 at *
  have key := mul_inv_cancel₀ hΔ
  constructor
  · linear_combination a.1 * key
  · linear_combination a.2 * key

theorem angleStep_columns (hΔ : rowDet B s X ≠ 0) :
    angleStep B s X (2 * Real.pi * rowB B X (1, 0), 2 * Real.pi * rowC B s X (1, 0)) =
      (2 * Real.pi, 0) ∧
    angleStep B s X (2 * Real.pi * rowB B X (0, 1), 2 * Real.pi * rowC B s X (0, 1)) =
      (0, 2 * Real.pi) := by
  unfold rowDet at hΔ
  simp only [angleStep, linAngles_apply, rowDet, Prod.mk.injEq]
  generalize rowB B X (1, 0) = b1 at *
  generalize rowB B X (0, 1) = b2 at *
  generalize rowC B s X (1, 0) = c1 at *
  generalize rowC B s X (0, 1) = c2 at *
  have key := mul_inv_cancel₀ hΔ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination (2 * Real.pi) * key
  · ring
  · ring
  · linear_combination (2 * Real.pi) * key

theorem angleStep_injective (hΔ : rowDet B s X ≠ 0) : Function.Injective (angleStep B s X) := by
  intro a b h
  have ha := rows_angleStep hΔ a
  have hb := rows_angleStep hΔ b
  rw [h] at ha
  ext
  · rw [← ha.1, ← hb.1]
  · rw [← ha.2, ← hb.2]

/-- The partial of a joint chart along the angle step of `a` is the frame field `W_a`. -/
theorem fderiv_angleStep (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    (u a : ℝ × ℝ) : fderiv ℝ X u (angleStep B s X a) = frameField B s a.1 a.2 (X u) := by
  rw [chart_fderiv hF hX (chart_rows hX).1 (chart_rows hX).2,
    (rows_angleStep (rowDet_ne_zero hF hX) a).1, (rows_angleStep (rowDet_ne_zero hF hX) a).2]

/-- The leaf flow in a chart: a straight line in the angles. -/
theorem hasDerivAt_chartFlow (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    (y a : ℝ × ℝ) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => ((a, X (y + τ • angleStep B s X a)) : (ℝ × ℝ) × E3))
      (frameVec B s (a, X (y + τ • angleStep B s X a))) τ := by
  have hl : HasDerivAt (fun τ : ℝ => y + τ • angleStep B s X a) (angleStep B s X a) τ := by
    simpa using ((hasDerivAt_id τ).smul_const (angleStep B s X a)).const_add y
  have h2 := ((chart_differentiable hX) _).hasFDerivAt.comp_hasDerivAt τ hl
  rw [fderiv_angleStep hF hX] at h2
  exact (hasDerivAt_const τ a).prodMk h2

/-- Periods in a chart: translating the angles by `angleStep c` fixes a point iff the step is
in `2πℤ²`. -/
theorem chart_step_eq_iff (hX : IsJointChart S B s X) (y p : ℝ × ℝ) :
    X (y + p) = X y ↔ (∃ m : ℤ, p.1 = m * (2 * Real.pi)) ∧ ∃ m : ℤ, p.2 = m * (2 * Real.pi) := by
  rw [hX.fibers]
  simp only [SameAngle, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]

theorem chart_step_add (hX : IsJointChart S B s X) (y p q : ℝ × ℝ)
    (hq : (∃ m : ℤ, q.1 = m * (2 * Real.pi)) ∧ ∃ m : ℤ, q.2 = m * (2 * Real.pi)) :
    X (y + (p + q)) = X (y + p) := by
  rw [← add_assoc]
  exact (chart_step_eq_iff hX (y + p) q).2 hq

end Step

/-! ### Transport of a base point, read in chosen charts -/

/-- `transport B s Y y (t, a)`: the point of the leaf `t` reached from the base point `Y t (y t)`
by the flow of `W_a` for time one. -/
noncomputable def transport (B : E3 → E3) (s : E3 → ℝ) (Y : ℝ → ℝ × ℝ → E3) (y : ℝ → ℝ × ℝ)
    (q : ℝ × (ℝ × ℝ)) : E3 :=
  Y q.1 (y q.1 + angleStep B s (Y q.1) q.2)

section Transport

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D₀ : Set ℝ} {Y : ℝ → ℝ × ℝ → E3}
  {y : ℝ → ℝ × ℝ} {x : ℝ → E3}

/-- The transport is smooth: near each point it is the time-one map of the smooth flow of
`(a, x) ↦ (0, W_a x)` (`flow_smooth`), by uniqueness of trajectories (`eq_of_ode`). -/
theorem contDiffAt_transport (hF : FrameHyp V B s) (hD₀ : IsOpen D₀)
    (hY : ∀ t ∈ D₀, IsJointChart (leaf V s t) B s (Y t)) (hx : ContDiffOn ℝ ∞ x D₀)
    (hy : ∀ t ∈ D₀, Y t (y t) = x t) {t₁ : ℝ} (ht₁ : t₁ ∈ D₀) (a₁ : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (transport B s Y y) (t₁, a₁) := by
  set Ω : Set ((ℝ × ℝ) × E3) := Set.univ ×ˢ V
  have hΩ : IsOpen Ω := isOpen_univ.prod hF.isOpen
  have hcurve : ∀ t ∈ D₀, ∀ a : ℝ × ℝ, ∀ τ : ℝ,
      HasDerivAt (fun τ : ℝ => ((a, Y t (y t + τ • angleStep B s (Y t) a)) : (ℝ × ℝ) × E3))
        (frameVec B s (a, Y t (y t + τ • angleStep B s (Y t) a))) τ ∧
      ((a, Y t (y t + τ • angleStep B s (Y t) a)) : (ℝ × ℝ) × E3) ∈ Ω :=
    fun t ht a τ => ⟨hasDerivAt_chartFlow hF (hY t ht) _ _ τ, trivial, (chart_mem (hY t ht) _).1⟩
  obtain ⟨N, hN, δ, hδ, φ, hφs, hφ⟩ := flow_smooth hΩ hF.contDiffOn_frameVec
    (x₀ := (a₁, x t₁)) zero_le_one
    (γ := fun τ : ℝ => ((a₁, Y t₁ (y t₁ + τ • angleStep B s (Y t₁) a₁)) : (ℝ × ℝ) × E3))
    (fun τ _ => ⟨(hcurve t₁ ht₁ a₁ τ).1.hasDerivWithinAt, (hcurve t₁ ht₁ a₁ τ).2⟩)
    (by simp [hy t₁ ht₁])
  have hxd : ContDiffAt ℝ ∞ x t₁ := hx.contDiffAt (hD₀.mem_nhds ht₁)
  have hev : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (t₁, a₁), q.1 ∈ D₀ ∧ (q.2, x q.1) ∈ N := by
    have h1 : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (t₁, a₁), q.1 ∈ D₀ :=
      continuousAt_fst.preimage_mem_nhds (hD₀.mem_nhds ht₁)
    have hc : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => (q.2, x q.1)) (t₁, a₁) :=
      continuousAt_snd.prodMk (hxd.continuousAt.comp continuousAt_fst)
    exact h1.and (hc.preimage_mem_nhds hN)
  have heq : (fun q : ℝ × (ℝ × ℝ) => (φ (1, (q.2, x q.1))).2) =ᶠ[𝓝 (t₁, a₁)]
      transport B s Y y := by
    filter_upwards [hev] with q hq
    obtain ⟨hq1, hq2⟩ := hq
    have hI : ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ ∈ Set.Ioo (-δ) (1 + δ) :=
      fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have := eq_of_ode (Ω := Ω) (W := frameVec B s) (fun z hz => hF.contDiffAt_frameVec hz.2)
      (f := fun τ => φ (τ, (q.2, x q.1)))
      (g := fun τ : ℝ =>
        ((q.2, Y q.1 (y q.1 + τ • angleStep B s (Y q.1) q.2)) : (ℝ × ℝ) × E3))
      (fun τ hτ => ⟨((hφ _ hq2).2 τ (hI τ hτ)).2, ((hφ _ hq2).2 τ (hI τ hτ)).1⟩)
      (fun τ _ => hcurve q.1 hq1 q.2 τ) (by simp [(hφ _ hq2).1, hy q.1 hq1])
    simp only [one_smul] at this
    rw [this]
    rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
  have hφc : ContDiffAt ℝ ∞ φ (1, (a₁, x t₁)) :=
    hφs.contDiffAt (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) hN)
  have hin : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => ((1 : ℝ), (q.2, x q.1))) (t₁, a₁) :=
    ContDiffAt.prodMk contDiffAt_const (contDiffAt_snd.prodMk (hxd.comp _ contDiffAt_fst))
  exact ContDiffAt.snd (ContDiffAt.comp (t₁, a₁) hφc hin)

theorem transport_mem (hY : ∀ t ∈ D₀, IsJointChart (leaf V s t) B s (Y t)) {t : ℝ} (ht : t ∈ D₀)
    (a : ℝ × ℝ) : transport B s Y y (t, a) ∈ leaf V s t :=
  chart_mem (hY t ht) _

theorem transport_zero (hy : ∀ t ∈ D₀, Y t (y t) = x t) {t : ℝ} (ht : t ∈ D₀) :
    transport B s Y y (t, 0) = x t := by
  simp [transport, hy t ht]

theorem hasFDerivAt_transport_slice (hY : ∀ t ∈ D₀, IsJointChart (leaf V s t) B s (Y t)) {t : ℝ}
    (ht : t ∈ D₀) (a : ℝ × ℝ) :
    HasFDerivAt (fun a => transport B s Y y (t, a))
      ((fderiv ℝ (Y t) (y t + angleStep B s (Y t) a)).comp (angleStep B s (Y t))) a :=
  ((chart_differentiable (hY t ht)) _).hasFDerivAt.comp a
    ((angleStep B s (Y t)).hasFDerivAt.const_add (y t))

theorem injective_fderiv_transport_slice (hF : FrameHyp V B s)
    (hY : ∀ t ∈ D₀, IsJointChart (leaf V s t) B s (Y t)) {t : ℝ} (ht : t ∈ D₀) (a : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (fun a => transport B s Y y (t, a)) a) := by
  rw [(hasFDerivAt_transport_slice hY ht a).fderiv]
  exact ((hY t ht).immersion _).comp (angleStep_injective (rowDet_ne_zero hF (hY t ht)))

/-- Periods of the transport, in the angles of the chosen chart. -/
theorem transport_eq_base_iff (hY : ∀ t ∈ D₀, IsJointChart (leaf V s t) B s (Y t))
    (hy : ∀ t ∈ D₀, Y t (y t) = x t) {t : ℝ} (ht : t ∈ D₀) (c : ℝ × ℝ) :
    transport B s Y y (t, c) = x t ↔
      (∃ m : ℤ, (angleStep B s (Y t) c).1 = m * (2 * Real.pi)) ∧
        ∃ m : ℤ, (angleStep B s (Y t) c).2 = m * (2 * Real.pi) := by
  rw [← hy t ht]
  exact chart_step_eq_iff (hY t ht) _ _

end Transport

/-! ### A smooth curve of base points, by the flow of `∇s/|∇s|²` -/

theorem exists_base_curve {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} (hF : FrameHyp V B s)
    {x₀ : E3} (hx₀ : x₀ ∈ V) :
    ∃ ε > 0, ∃ x : ℝ → E3, ContDiffOn ℝ ∞ x (Set.Ioo (s x₀ - ε) (s x₀ + ε)) ∧ x (s x₀) = x₀ ∧
      ∀ r ∈ Set.Ioo (s x₀ - ε) (s x₀ + ε), x r ∈ V ∧ s (x r) = r := by
  set W : E3 → E3 := fun z => (‖gradient s z‖ ^ 2)⁻¹ • gradient s z
  have hW : ContDiffOn ℝ ∞ W V := fun z hz => by
    have hg := contDiffAt_gradient (n := ∞) (hF.contDiffAt_label hz)
    exact (((hg.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.regular z hz)))).smul
      hg).contDiffWithinAt
  have hγ : ∀ τ ∈ Set.Icc (0 : ℝ) 0,
      HasDerivWithinAt (fun _ : ℝ => x₀) (W x₀) (Set.Icc 0 0) τ ∧ x₀ ∈ V := by
    intro τ hτ
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    refine ⟨HasFDerivWithinAt.of_not_accPt ?_, hx₀⟩
    rw [Set.Icc_self, accPt_iff_clusterPt, inf_principal]
    simp [ClusterPt]
  obtain ⟨N, hN, δ, hδ, φ, hφs, hφ⟩ := flow_smooth hF.isOpen hW le_rfl hγ rfl
  have hx₀N : x₀ ∈ N := mem_of_mem_nhds hN
  obtain ⟨hφ0, hφt⟩ := hφ x₀ hx₀N
  have hIoo : ∀ r ∈ Set.Ioo (s x₀ - δ) (s x₀ + δ), r - s x₀ ∈ Set.Ioo (-δ) (0 + δ) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  -- the label grows with unit speed along the flow
  have hlevel : ∀ τ ∈ Set.Ioo (-δ) (0 + δ), s (φ (τ, x₀)) = s x₀ + τ := by
    have hd : ∀ τ ∈ Set.Ioo (-δ) (0 + δ),
        HasDerivAt (fun τ => s (φ (τ, x₀)) - τ) 0 τ := by
      intro τ hτ
      obtain ⟨hmem, hder⟩ := hφt τ hτ
      have hsd : DifferentiableAt ℝ s (φ (τ, x₀)) :=
        (hF.contDiffAt_label hmem).differentiableAt (by simp)
      have h1 := hsd.hasFDerivAt.comp_hasDerivAt τ hder
      have e : fderiv ℝ s (φ (τ, x₀)) (W (φ (τ, x₀))) = 1 := by
        have hg := hF.regular _ hmem
        simp only [W]
        rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← gradient, inner_smul_right,
          real_inner_self_eq_norm_sq]
        exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hg))
      rw [e] at h1
      have h2 : HasDerivAt (fun τ => s (φ (τ, x₀)) - τ) (1 - 1) τ := h1.sub (hasDerivAt_id' τ)
      simpa using h2
    have hconst := fun τ (hτ : τ ∈ Set.Ioo (-δ) (0 + δ)) =>
      (isOpen_Ioo (a := -δ) (b := 0 + δ)).is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hd r hr).deriv) hτ (show (0 : ℝ) ∈ Set.Ioo (-δ) (0 + δ) from
          ⟨by linarith, by linarith⟩)
    intro τ hτ
    have := hconst τ hτ
    simp only [hφ0, sub_zero] at this
    linarith
  refine ⟨δ, hδ, fun r => φ (r - s x₀, x₀), ?_, by simp [hφ0], fun r hr => ?_⟩
  · refine hφs.comp (ContDiff.contDiffOn (by fun_prop)) ?_
    intro r hr
    exact ⟨hIoo r hr, hx₀N⟩
  · refine ⟨(hφt _ (hIoo r hr)).1, ?_⟩
    rw [hlevel _ (hIoo r hr)]
    ring

/-! ### Lattices: a basis of `ℤ²`-periods that admits no extra period is unimodular -/

theorem coeffs_eq_zero {c₁ c₂ : ℝ} {v w : ℝ × ℝ} (h : c₁ • v + c₂ • w = 0)
    (hdet : v.1 * w.2 - w.1 * v.2 ≠ 0) : c₁ = 0 ∧ c₂ = 0 := by
  have e1 : c₁ * v.1 + c₂ * w.1 = 0 := by simpa using congrArg Prod.fst h
  have e2 : c₁ * v.2 + c₂ * w.2 = 0 := by simpa using congrArg Prod.snd h
  constructor
  · have : c₁ * (v.1 * w.2 - w.1 * v.2) = 0 := by linear_combination w.2 * e1 - w.1 * e2
    exact (mul_eq_zero.1 this).resolve_right hdet
  · have : c₂ * (v.1 * w.2 - w.1 * v.2) = 0 := by linear_combination v.1 * e2 - v.2 * e1
    exact (mul_eq_zero.1 this).resolve_right hdet

theorem int_of_frac {k11 k12 k21 k22 : ℤ}
    (hmin : ∀ l₁ l₂ : ℝ, 0 ≤ l₁ → l₁ < 1 → 0 ≤ l₂ → l₂ < 1 →
      (∃ m : ℤ, k11 * l₁ + k21 * l₂ = m) → (∃ m : ℤ, k12 * l₁ + k22 * l₂ = m) →
        l₁ = 0 ∧ l₂ = 0)
    {l₁ l₂ : ℝ} (h1 : ∃ m : ℤ, k11 * l₁ + k21 * l₂ = m) (h2 : ∃ m : ℤ, k12 * l₁ + k22 * l₂ = m) :
    (∃ n : ℤ, l₁ = n) ∧ ∃ n : ℤ, l₂ = n := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  have := hmin (Int.fract l₁) (Int.fract l₂) (Int.fract_nonneg _) (Int.fract_lt_one _)
    (Int.fract_nonneg _) (Int.fract_lt_one _)
    ⟨m1 - (k11 * ⌊l₁⌋ + k21 * ⌊l₂⌋), by rw [Int.fract, Int.fract]; push_cast; linarith⟩
    ⟨m2 - (k12 * ⌊l₁⌋ + k22 * ⌊l₂⌋), by rw [Int.fract, Int.fract]; push_cast; linarith⟩
  rw [Int.fract, Int.fract] at this
  exact ⟨⟨⌊l₁⌋, by linarith [this.1]⟩, ⟨⌊l₂⌋, by linarith [this.2]⟩⟩

theorem isUnit_of_frac {k11 k12 k21 k22 : ℤ} (hdet : k11 * k22 - k21 * k12 ≠ 0)
    (hmin : ∀ l₁ l₂ : ℝ, 0 ≤ l₁ → l₁ < 1 → 0 ≤ l₂ → l₂ < 1 →
      (∃ m : ℤ, k11 * l₁ + k21 * l₂ = m) → (∃ m : ℤ, k12 * l₁ + k22 * l₂ = m) →
        l₁ = 0 ∧ l₂ = 0) :
    IsUnit (k11 * k22 - k21 * k12) := by
  set Δ := k11 * k22 - k21 * k12 with hΔ
  have hD : ((Δ : ℤ) : ℝ) = (k11 : ℝ) * k22 - k21 * k12 := by rw [hΔ]; push_cast; ring
  have hDr : ((Δ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdet
  have key : ((Δ : ℤ) : ℝ) * ((Δ : ℤ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hDr
  obtain ⟨⟨n1, e1⟩, ⟨n2, e2⟩⟩ := int_of_frac hmin (l₁ := k22 / (Δ : ℝ)) (l₂ := -k12 / (Δ : ℝ))
    ⟨1, by simp only [div_eq_mul_inv]; push_cast; linear_combination key - (Δ : ℝ)⁻¹ * hD⟩
    ⟨0, by simp only [div_eq_mul_inv]; push_cast; ring⟩
  obtain ⟨⟨n3, e3⟩, ⟨n4, e4⟩⟩ := int_of_frac hmin (l₁ := -k21 / (Δ : ℝ)) (l₂ := k11 / (Δ : ℝ))
    ⟨0, by simp only [div_eq_mul_inv]; push_cast; ring⟩
    ⟨1, by simp only [div_eq_mul_inv]; push_cast; linear_combination key - (Δ : ℝ)⁻¹ * hD⟩
  rw [div_eq_iff hDr] at e1 e2 e3 e4
  have g1 : k22 = n1 * Δ := by exact_mod_cast e1
  have g2 : -k12 = n2 * Δ := by exact_mod_cast e2
  have g3 : -k21 = n3 * Δ := by exact_mod_cast e3
  have g4 : k11 = n4 * Δ := by exact_mod_cast e4
  refine IsUnit.of_mul_eq_one (n4 * n1 - n3 * n2) ?_
  have : Δ * (Δ * (n4 * n1 - n3 * n2)) = Δ * 1 := by
    calc Δ * (Δ * (n4 * n1 - n3 * n2)) = (n4 * Δ) * (n1 * Δ) - (n3 * Δ) * (n2 * Δ) := by ring
      _ = k11 * k22 - (-k21) * (-k12) := by rw [g1, g2, g3, g4]
      _ = Δ * 1 := by rw [hΔ]; ring
  exact mul_left_cancel₀ hdet this

/-! ### A chart from two periods without extra periods -/

theorem isJointChart_of_periods {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart S B s X) (hΔ : rowDet B s X ≠ 0) {y₀ a₁ a₂ : ℝ × ℝ}
    (h1 : X (y₀ + angleStep B s X a₁) = X y₀) (h2 : X (y₀ + angleStep B s X a₂) = X y₀)
    (hdet : a₁.1 * a₂.2 - a₂.1 * a₁.2 ≠ 0)
    (hint : ∀ l ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      X (y₀ + angleStep B s X (l.1 • a₁ + l.2 • a₂)) = X y₀ →
        ∃ k₁ k₂ : ℤ, l = ((k₁ : ℝ), (k₂ : ℝ))) :
    IsJointChart S B s (fun u => X (y₀ + angleStep B s X
      ((u.1 / (2 * Real.pi)) • a₁ + (u.2 / (2 * Real.pi)) • a₂))) := by
  obtain ⟨⟨k11, hk11⟩, ⟨k12, hk12⟩⟩ := (chart_step_eq_iff hX y₀ _).1 h1
  obtain ⟨⟨k21, hk21⟩, ⟨k22, hk22⟩⟩ := (chart_step_eq_iff hX y₀ _).1 h2
  have hlin : ∀ l₁ l₂ : ℝ, angleStep B s X (l₁ • a₁ + l₂ • a₂) =
      ((k11 * l₁ + k21 * l₂) * (2 * Real.pi), (k12 * l₁ + k22 * l₂) * (2 * Real.pi)) := by
    intro l₁ l₂
    rw [map_add, map_smul, map_smul]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hk11, hk21]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hk12, hk22]; ring
  have hdetL : k11 * k22 - k21 * k12 ≠ 0 := by
    intro h0
    apply hdet
    have r1 := rows_angleStep hΔ a₁
    have r2 := rows_angleStep hΔ a₂
    rw [hk11, hk12] at r1
    rw [hk21, hk22] at r2
    have h0' : (k11 : ℝ) * k22 - k21 * k12 = 0 := by exact_mod_cast h0
    rw [← r1.1, ← r1.2, ← r2.1, ← r2.2]
    linear_combination (2 * Real.pi) ^ 2 *
      (rowB B X (1, 0) * rowC B s X (0, 1) - rowB B X (0, 1) * rowC B s X (1, 0)) * h0'
  set L : Matrix (Fin 2) (Fin 2) ℤ := !![k11, k21; k12, k22]
  have hL : IsUnit L.det := by
    rw [Matrix.det_fin_two_of]
    apply isUnit_of_frac hdetL
    intro l₁ l₂ hl1 hl1' hl2 hl2' ⟨m1, hm1⟩ ⟨m2, hm2⟩
    have hX0 : X (y₀ + angleStep B s X (l₁ • a₁ + l₂ • a₂)) = X y₀ := by
      rw [hlin]
      exact (chart_step_eq_iff hX y₀ _).2 ⟨⟨m1, by rw [hm1]⟩, ⟨m2, by rw [hm2]⟩⟩
    obtain ⟨n1, n2, hn⟩ := hint (l₁, l₂) ⟨⟨hl1, hl1'.le⟩, ⟨hl2, hl2'.le⟩⟩ hX0
    simp only [Prod.mk.injEq] at hn
    obtain ⟨e1, e2⟩ := hn
    rw [e1] at hl1 hl1'
    rw [e2] at hl2 hl2'
    have i1 : (0 : ℤ) ≤ n1 := by exact_mod_cast hl1
    have i1' : n1 < 1 := by exact_mod_cast hl1'
    have i2 : (0 : ℤ) ≤ n2 := by exact_mod_cast hl2
    have i2' : n2 < 1 := by exact_mod_cast hl2'
    have z1 : n1 = 0 := by omega
    have z2 : n2 = 0 := by omega
    rw [e1, e2, z1, z2]
    simp
  have hfun : (fun u : ℝ × ℝ => X (y₀ + angleStep B s X
      ((u.1 / (2 * Real.pi)) • a₁ + (u.2 / (2 * Real.pi)) • a₂))) =
      fun u => X (changeAngles L y₀ u) := by
    funext u
    congr 1
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [hlin]
    simp only [changeAngles, L, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    ext
    · simp only [Prod.fst_add]; field_simp; ring
    · simp only [Prod.snd_add]; field_simp; ring
  rw [hfun]
  exact isJointChart_changeAngles hX hL y₀

/-! ### Persistence of a basis of periods -/

/-- Two continuous periods that form a basis at `t₀` admit no extra period in the closed unit
parallelogram for `t` near `t₀`: away from the corners by continuity, near the corners by local
injectivity of the transport near `(t₀, 0)`. -/
theorem eventually_lattice {G : ℝ × (ℝ × ℝ) → E3} {x : ℝ → E3} {a₁ a₂ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hG : ∀ a, ContinuousAt G (t₀, a)) (hxc : ContinuousAt x t₀)
    (ha₁ : ContinuousAt a₁ t₀) (ha₂ : ContinuousAt a₂ t₀)
    (hper : ∀ᶠ t in 𝓝 t₀, ∀ a : ℝ × ℝ, ∀ k₁ k₂ : ℤ,
      G (t, a + ((k₁ : ℝ) • a₁ t + (k₂ : ℝ) • a₂ t)) = G (t, a))
    (hbase : ∀ᶠ t in 𝓝 t₀, G (t, 0) = x t)
    (hinj : ∃ U ∈ 𝓝 ((t₀, 0) : ℝ × (ℝ × ℝ)), Set.InjOn G U)
    (hdet : ∀ᶠ t in 𝓝 t₀, (a₁ t).1 * (a₂ t).2 - (a₂ t).1 * (a₁ t).2 ≠ 0)
    (h0 : ∀ l : ℝ × ℝ, G (t₀, l.1 • a₁ t₀ + l.2 • a₂ t₀) = x t₀ →
      ∃ k₁ k₂ : ℤ, l = ((k₁ : ℝ), (k₂ : ℝ))) :
    ∀ᶠ t in 𝓝 t₀, ∀ l ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      G (t, l.1 • a₁ t + l.2 • a₂ t) = x t → ∃ k₁ k₂ : ℤ, l = ((k₁ : ℝ), (k₂ : ℝ)) := by
  apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro l₀ _
  have hfst : Tendsto (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (𝓝 (t₀, l₀)) (𝓝 t₀) := continuousAt_fst
  by_cases hint : ∃ k₁ k₂ : ℤ, l₀ = ((k₁ : ℝ), (k₂ : ℝ))
  · obtain ⟨k₁, k₂, rfl⟩ := hint
    obtain ⟨U, hU, hUinj⟩ := hinj
    have hc : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
        ((z.1, (z.2.1 - (k₁ : ℝ)) • a₁ z.1 + (z.2.2 - (k₂ : ℝ)) • a₂ z.1) : ℝ × (ℝ × ℝ)))
        (t₀, ((k₁ : ℝ), (k₂ : ℝ))) := by
      apply continuousAt_fst.prodMk
      exact (((continuousAt_snd.fst).sub continuousAt_const).smul
        (ha₁.comp continuousAt_fst)).add
        (((continuousAt_snd.snd).sub continuousAt_const).smul (ha₂.comp continuousAt_fst))
    have hc0 : ((t₀, ((k₁ : ℝ) - k₁) • a₁ t₀ + ((k₂ : ℝ) - k₂) • a₂ t₀) : ℝ × (ℝ × ℝ)) =
        (t₀, 0) := by simp
    have hev1 : ∀ᶠ z in 𝓝 ((t₀, ((k₁ : ℝ), (k₂ : ℝ))) : ℝ × (ℝ × ℝ)),
        ((z.1, (z.2.1 - (k₁ : ℝ)) • a₁ z.1 + (z.2.2 - (k₂ : ℝ)) • a₂ z.1) : ℝ × (ℝ × ℝ)) ∈ U :=
      hc.preimage_mem_nhds (by rw [hc0]; exact hU)
    have hev2 : ∀ᶠ z in 𝓝 ((t₀, ((k₁ : ℝ), (k₂ : ℝ))) : ℝ × (ℝ × ℝ)),
        ((z.1, 0) : ℝ × (ℝ × ℝ)) ∈ U :=
      (continuousAt_fst.prodMk continuousAt_const).preimage_mem_nhds hU
    filter_upwards [hev1, hev2, hfst.eventually hper, hfst.eventually hbase,
      hfst.eventually hdet] with z h1 h2 h3 h4 h5
    intro hGz
    have e : G (z.1, (z.2.1 - (k₁ : ℝ)) • a₁ z.1 + (z.2.2 - (k₂ : ℝ)) • a₂ z.1) = G (z.1, 0) := by
      calc G (z.1, (z.2.1 - (k₁ : ℝ)) • a₁ z.1 + (z.2.2 - (k₂ : ℝ)) • a₂ z.1)
          = G (z.1, ((z.2.1 - (k₁ : ℝ)) • a₁ z.1 + (z.2.2 - (k₂ : ℝ)) • a₂ z.1) +
              ((k₁ : ℝ) • a₁ z.1 + (k₂ : ℝ) • a₂ z.1)) := (h3 _ k₁ k₂).symm
        _ = G (z.1, z.2.1 • a₁ z.1 + z.2.2 • a₂ z.1) := by
          congr 2
          simp only [sub_smul]
          abel
        _ = x z.1 := hGz
        _ = G (z.1, 0) := h4.symm
    have hz : (z.2.1 - (k₁ : ℝ)) • a₁ z.1 + (z.2.2 - (k₂ : ℝ)) • a₂ z.1 = 0 :=
      congrArg Prod.snd (hUinj h1 h2 e)
    obtain ⟨z1, z2⟩ := coeffs_eq_zero hz h5
    exact ⟨k₁, k₂, Prod.ext (by linarith) (by linarith)⟩
  · have hne : G (t₀, l₀.1 • a₁ t₀ + l₀.2 • a₂ t₀) - x t₀ ≠ 0 :=
      sub_ne_zero.2 (fun h => hint (h0 l₀ h))
    have hin : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
        ((z.1, z.2.1 • a₁ z.1 + z.2.2 • a₂ z.1) : ℝ × (ℝ × ℝ))) (t₀, l₀) :=
      continuousAt_fst.prodMk (((continuousAt_snd.fst).smul (ha₁.comp continuousAt_fst)).add
        ((continuousAt_snd.snd).smul (ha₂.comp continuousAt_fst)))
    have hc : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
        G (z.1, z.2.1 • a₁ z.1 + z.2.2 • a₂ z.1) - x z.1) (t₀, l₀) :=
      (ContinuousAt.comp (g := G) (f := fun z : ℝ × (ℝ × ℝ) =>
        ((z.1, z.2.1 • a₁ z.1 + z.2.2 • a₂ z.1) : ℝ × (ℝ × ℝ)))
        (hG (l₀.1 • a₁ t₀ + l₀.2 • a₂ t₀)) hin).sub
        (ContinuousAt.comp (g := x) (f := Prod.fst) hxc continuousAt_fst)
    filter_upwards [hc.eventually_ne hne] with z hz
    intro hGz
    exact absurd (sub_eq_zero.2 hGz) hz

/-! ### The local smooth family -/

/-- Part 1 of `JointBoozerAtlas` from `flow_smooth`. -/
theorem local_family_of_flow {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (hband : IsRegularBand V B p s I) (hjc : HasJointCharts V B s I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ D : Set ℝ, IsBandInterval I D ∧ t₀ ∈ D ∧
      ∃ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s D X := by
  have hF := frameHyp_of_band hband
  have hIo : IsOpen I := hband.label.interval_open
  choose! Y hY using hjc
  -- a smooth curve of base points through `Y t₀ 0`
  have hx₀ := chart_mem (hY t₀ ht₀) 0
  obtain ⟨ε₁, hε₁, x, hxs, hx0, hxV⟩ := exists_base_curve hF hx₀.1
  rw [hx₀.2] at hxs hx0 hxV
  set D₀ := Set.Ioo (t₀ - ε₁) (t₀ + ε₁) ∩ I with hD₀
  have hD₀o : IsOpen D₀ := isOpen_Ioo.inter hIo
  have ht₀D : t₀ ∈ D₀ := ⟨⟨by linarith, by linarith⟩, ht₀⟩
  have hY₀ : ∀ t ∈ D₀, IsJointChart (leaf V s t) B s (Y t) := fun t ht => hY t ht.2
  have hxD : ContDiffOn ℝ ∞ x D₀ := hxs.mono Set.inter_subset_left
  have hxlev : ∀ r ∈ D₀, s (x r) = r := fun r hr => (hxV r hr.1).2
  have hrange : ∀ t ∈ D₀, ∃ v, Y t v = x t := fun t ht => by
    have : x t ∈ Set.range (Y t) := by rw [(hY₀ t ht).range_eq]; exact hxV t ht.1
    exact this
  choose! y hy using hrange
  -- the transport and the inverse function theorem
  have hGs : ∀ t ∈ D₀, ∀ a, ContDiffAt ℝ ∞ (transport B s Y y) (t, a) :=
    fun t ht a => contDiffAt_transport hF hD₀o hY₀ hxD hy ht a
  have hLM : LevelMap s (transport B s Y y) (D₀ ×ˢ Set.univ) :=
    { isOpen := hD₀o.prod isOpen_univ
      smooth := fun q hq => hGs q.1 hq.1 q.2
      label := fun q hq =>
        (hF.contDiffAt_label (transport_mem (y := y) hY₀ hq.1 q.2).1).differentiableAt (by simp)
      level := fun q hq => (transport_mem (y := y) hY₀ hq.1 q.2).2
      slice := fun q hq => injective_fderiv_transport_slice hF hY₀ hq.1 q.2 }
  -- a basis of periods at `t₀`, continued smoothly
  have hΔ₀ := rowDet_ne_zero hF (hY t₀ ht₀)
  have hA := angleStep_columns hΔ₀
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hGA₁ : transport B s Y y
      (t₀, (2 * Real.pi * rowB B (Y t₀) (1, 0), 2 * Real.pi * rowC B s (Y t₀) (1, 0))) = x t₀ :=
    (transport_eq_base_iff hY₀ hy ht₀D _).2 (by rw [hA.1]; exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩)
  have hGA₂ : transport B s Y y
      (t₀, (2 * Real.pi * rowB B (Y t₀) (0, 1), 2 * Real.pi * rowC B s (Y t₀) (0, 1))) = x t₀ :=
    (transport_eq_base_iff hY₀ hy ht₀D _).2 (by rw [hA.2]; exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)
  obtain ⟨ε₂, hε₂, -, a₁, ha₁s, ha₁0, ha₁G⟩ :=
    hLM.exists_section hD₀o hxD hxlev ht₀D ⟨ht₀D, trivial⟩ hGA₁
  obtain ⟨ε₃, hε₃, -, a₂, ha₂s, ha₂0, ha₂G⟩ :=
    hLM.exists_section hD₀o hxD hxlev ht₀D ⟨ht₀D, trivial⟩ hGA₂
  have ha₁c : ContinuousAt a₁ t₀ :=
    (ha₁s.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousAt
  have ha₂c : ContinuousAt a₂ t₀ :=
    (ha₂s.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousAt
  have hdet0 : (a₁ t₀).1 * (a₂ t₀).2 - (a₂ t₀).1 * (a₁ t₀).2 ≠ 0 := by
    rw [ha₁0, ha₂0]
    have e : 2 * Real.pi * rowB B (Y t₀) (1, 0) * (2 * Real.pi * rowC B s (Y t₀) (0, 1)) -
        2 * Real.pi * rowB B (Y t₀) (0, 1) * (2 * Real.pi * rowC B s (Y t₀) (1, 0)) =
        (2 * Real.pi) ^ 2 * rowDet B s (Y t₀) := by unfold rowDet; ring
    simp only
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 hpi) hΔ₀
  have hdetc : ContinuousAt (fun t => (a₁ t).1 * (a₂ t).2 - (a₂ t).1 * (a₁ t).2) t₀ :=
    ((ha₁c.fst).mul (ha₂c.snd)).sub ((ha₂c.fst).mul (ha₁c.snd))
  have hdetev := hdetc.eventually_ne hdet0
  have hI₂ : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Ioo (t₀ - ε₂) (t₀ + ε₂) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hI₃ : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Ioo (t₀ - ε₃) (t₀ + ε₃) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hD₀ev : ∀ᶠ t in 𝓝 t₀, t ∈ D₀ := hD₀o.mem_nhds ht₀D
  have hper : ∀ᶠ t in 𝓝 t₀, ∀ a : ℝ × ℝ, ∀ k₁ k₂ : ℤ,
      transport B s Y y (t, a + ((k₁ : ℝ) • a₁ t + (k₂ : ℝ) • a₂ t)) =
        transport B s Y y (t, a) := by
    filter_upwards [hI₂, hI₃, hD₀ev] with t h2 h3 hD
    intro a k₁ k₂
    obtain ⟨⟨m11, e11⟩, ⟨m12, e12⟩⟩ := (transport_eq_base_iff hY₀ hy hD _).1 (ha₁G t h2)
    obtain ⟨⟨m21, e21⟩, ⟨m22, e22⟩⟩ := (transport_eq_base_iff hY₀ hy hD _).1 (ha₂G t h3)
    show Y t (y t + angleStep B s (Y t) (a + _)) = Y t (y t + angleStep B s (Y t) a)
    rw [map_add]
    apply chart_step_add (hY₀ t hD)
    rw [map_add, map_smul, map_smul]
    refine ⟨⟨k₁ * m11 + k₂ * m21, ?_⟩, ⟨k₁ * m12 + k₂ * m22, ?_⟩⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, e11, e21]; push_cast; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, e12, e22]; push_cast; ring
  have hbase : ∀ᶠ t in 𝓝 t₀, transport B s Y y (t, 0) = x t := by
    filter_upwards [hD₀ev] with t ht using transport_zero hy ht
  have h0 : ∀ l : ℝ × ℝ, transport B s Y y (t₀, l.1 • a₁ t₀ + l.2 • a₂ t₀) = x t₀ →
      ∃ k₁ k₂ : ℤ, l = ((k₁ : ℝ), (k₂ : ℝ)) := by
    intro l hl
    rw [ha₁0, ha₂0] at hl
    obtain ⟨⟨m1, e1⟩, ⟨m2, e2⟩⟩ := (transport_eq_base_iff hY₀ hy ht₀D _).1 hl
    rw [map_add, map_smul, map_smul, hA.1, hA.2] at e1 e2
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, zero_add] at e1 e2
    exact ⟨m1, m2, Prod.ext (mul_right_cancel₀ hpi e1) (mul_right_cancel₀ hpi e2)⟩
  have hlat := eventually_lattice (fun a => (hGs t₀ ht₀D a).continuousAt)
    (hxD.contDiffAt (hD₀o.mem_nhds ht₀D)).continuousAt ha₁c ha₂c hper hbase
    (hLM.exists_injOn ⟨ht₀D, trivial⟩) hdetev h0
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hlat.and (hdetev.and (hI₂.and (hI₃.and hD₀ev))))
  have hDp := fun t (ht : t ∈ Set.Ioo (t₀ - ε) (t₀ + ε)) =>
    hball t (by rw [Real.ball_eq_Ioo]; exact ht)
  refine ⟨Set.Ioo (t₀ - ε) (t₀ + ε),
    ⟨fun t ht => (hDp t ht).2.2.2.2.2, isOpen_Ioo, Set.ordConnected_Ioo,
      ⟨t₀, by constructor <;> linarith⟩⟩,
    ⟨by linarith, by linarith⟩,
    fun t u => transport B s Y y
      (t, (u.1 / (2 * Real.pi)) • a₁ t + (u.2 / (2 * Real.pi)) • a₂ t), ?_, ?_⟩
  · intro q hq
    obtain ⟨-, -, h2, h3, hD⟩ := hDp q.1 hq.1
    apply ContDiffAt.contDiffWithinAt
    have ha₁d : ContDiffAt ℝ ∞ a₁ q.1 := ha₁s.contDiffAt (Ioo_mem_nhds h2.1 h2.2)
    have ha₂d : ContDiffAt ℝ ∞ a₂ q.1 := ha₂s.contDiffAt (Ioo_mem_nhds h3.1 h3.2)
    have hin : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => ((q.1,
        (q.2.1 / (2 * Real.pi)) • a₁ q.1 + (q.2.2 / (2 * Real.pi)) • a₂ q.1) : ℝ × (ℝ × ℝ))) q :=
      contDiffAt_fst.prodMk
        (((contDiffAt_snd.fst.div_const _).smul (ha₁d.comp q contDiffAt_fst)).add
          ((contDiffAt_snd.snd.div_const _).smul (ha₂d.comp q contDiffAt_fst)))
    exact ContDiffAt.comp q (hGs q.1 hD _) hin
  · intro t ht
    obtain ⟨hl, hd, h2, h3, hD⟩ := hDp t ht
    exact isJointChart_of_periods (hY₀ t hD) (rowDet_ne_zero hF (hY₀ t hD)) (y₀ := y t)
      ((ha₁G t h2).trans (hy t hD).symm) ((ha₂G t h3).trans (hy t hD).symm) hd
      (fun l hlm hX => hl l hlm (hX.trans (hy t hD)))

end QS.JointBoozer
