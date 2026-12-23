module

public import QS.Proofs.JointBoozerFrame
public import QS.Proofs.FillingExampleBoozer
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Changes of joint chart on one compact regular leaf (`statements/JointBoozerAtlas.md`, part 2).
With the same marking, the two systems differ only by translation because their differentials
agree.

Route. In a joint chart every partial is the frame field with the constant Boozer values of the
chart (`chart_fderiv`). For two charts `X, Y` with row matrices `P_X, P_Y`, the map
`Z u = X (P_X⁻¹ P_Y u + d)` with `X d = Y 0` has the same differential law as `Y`; uniqueness for
the ODE along every ray (the frame field is Lipschitz on the compact leaf) gives `Y = Z`. The
period lattice makes `P_X⁻¹ P_Y` integral, and the same for the inverse change. -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff
open FillingExample (cross_add_right cross_smul_right)

/-- The pointwise hypotheses on field and label used by the chart changes. -/
structure FrameHyp (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) : Prop where
  isOpen : IsOpen V
  field : ContDiffOn ℝ ∞ B V
  label : ContDiffOn ℝ ∞ s V
  nonzero : ∀ x ∈ V, B x ≠ 0
  regular : ∀ x ∈ V, gradient s x ≠ 0
  tangent : ∀ x ∈ V, inner ℝ (B x) (gradient s x) = 0

theorem frameHyp_of_band {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (h : IsRegularBand V B p s I) : FrameHyp V B s :=
  ⟨h.label.isOpen, h.equilibrium.field_smooth, h.label.smooth, h.equilibrium.nonzero,
    h.label.regular, h.label.tangent⟩

namespace FrameHyp

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ}

theorem contDiffAt_field (hF : FrameHyp V B s) {x : E3} (hx : x ∈ V) : ContDiffAt ℝ ∞ B x :=
  hF.field.contDiffAt (hF.isOpen.mem_nhds hx)

theorem contDiffAt_label (hF : FrameHyp V B s) {x : E3} (hx : x ∈ V) : ContDiffAt ℝ ∞ s x :=
  hF.label.contDiffAt (hF.isOpen.mem_nhds hx)

theorem contDiffAt_frameField (hF : FrameHyp V B s) {x : E3} (hx : x ∈ V) (β γ : ℝ) :
    ContDiffAt ℝ 1 (frameField B s β γ) x :=
  JointBoozer.contDiffAt_frameField ((hF.contDiffAt_field hx).of_le (WithTop.coe_le_coe.2 le_top))
    ((hF.contDiffAt_label hx).of_le (WithTop.coe_le_coe.2 le_top)) (hF.nonzero x hx) β γ

theorem locallyLipschitzOn (hF : FrameHyp V B s) {S : Set E3} (hSV : S ⊆ V) (β γ : ℝ) :
    LocallyLipschitzOn S (frameField B s β γ) := by
  intro x hx
  obtain ⟨K, t, ht, hL⟩ := (hF.contDiffAt_frameField (hSV hx) β γ).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩

end FrameHyp

/-- Two differentiable maps into a compact part of the regular region with the same constant
Boozer coframe and the same value at the origin coincide. -/
theorem eq_of_frame {V S : Set E3} {B : E3 → E3} {s : E3 → ℝ} (hF : FrameHyp V B s)
    (hSV : S ⊆ V) (hS : IsCompact S) (P : ℝ × ℝ → ℝ × ℝ) {X Z : ℝ × ℝ → E3}
    (hXd : Differentiable ℝ X) (hZd : Differentiable ℝ Z)
    (hX : ∀ u v, fderiv ℝ X u v = frameField B s (P v).1 (P v).2 (X u))
    (hZ : ∀ u v, fderiv ℝ Z u v = frameField B s (P v).1 (P v).2 (Z u))
    (hXS : ∀ u, X u ∈ S) (hZS : ∀ u, Z u ∈ S) (h0 : X 0 = Z 0) : X = Z := by
  funext u
  obtain ⟨K, hK⟩ :=
    (hF.locallyLipschitzOn hSV (P u).1 (P u).2).exists_lipschitzOnWith_of_compact hS
  have hray : ∀ Y : ℝ × ℝ → E3, Differentiable ℝ Y →
      (∀ u' v, fderiv ℝ Y u' v = frameField B s (P v).1 (P v).2 (Y u')) → ∀ τ : ℝ,
      HasDerivAt (fun τ : ℝ => Y (τ • u)) (frameField B s (P u).1 (P u).2 (Y (τ • u))) τ := by
    intro Y hYd hY τ
    have hl : HasDerivAt (fun τ : ℝ => τ • u) u τ := by
      simpa using (hasDerivAt_id τ).smul_const u
    have := (hYd (τ • u)).hasFDerivAt.comp_hasDerivAt τ hl
    rw [hY] at this
    exact this
  have := ODE_solution_unique_univ (v := fun _ => frameField B s (P u).1 (P u).2)
    (s := fun _ => S) (K := K) (t₀ := 0) (fun _ => hK) (fun τ => ⟨hray X hXd hX τ, hXS _⟩)
    (fun τ => ⟨hray Z hZd hZ τ, hZS _⟩) (by simp [h0])
  simpa using congrFun this 1

/-! ### Facts on one joint chart -/

theorem leaf_subset (V : Set E3) (s : E3 → ℝ) (t : ℝ) : leaf V s t ⊆ V := fun _ hx => hx.1

section Chart

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}

theorem chart_mem (hX : IsJointChart (leaf V s t) B s X) (u : ℝ × ℝ) : X u ∈ leaf V s t := by
  rw [← hX.range_eq]; exact Set.mem_range_self u

theorem chart_differentiable (hX : IsJointChart (leaf V s t) B s X) : Differentiable ℝ X :=
  hX.contDiff.differentiable one_ne_zero

theorem chart_tangent (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    (u v : ℝ × ℝ) : inner ℝ (gradient s (X u)) (fderiv ℝ X u v) = 0 := by
  have hmem := chart_mem hX u
  have hsd : DifferentiableAt ℝ s (X u) :=
    (hF.contDiffAt_label hmem.1).differentiableAt (by simp)
  have hconst : s ∘ X = fun _ => t := funext fun u' => (chart_mem hX u').2
  have hcomp := fderiv_comp u hsd (chart_differentiable hX u)
  rw [hconst] at hcomp
  have := congrArg (fun L => L v) hcomp
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply] at this
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  exact this.symm

/-- Every partial of a joint chart is the frame field with the chart's constant values. -/
theorem chart_fderiv (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    {bθ bφ cθ cφ : ℝ} (h1 : HasBoozerCoefficients B s X (1, 0) bθ cθ)
    (h2 : HasBoozerCoefficients B s X (0, 1) bφ cφ) (u v : ℝ × ℝ) :
    fderiv ℝ X u v = frameField B s (bθ * v.1 + bφ * v.2) (cθ * v.1 + cφ * v.2) (X u) := by
  have hx := (chart_mem hX u).1
  rw [eq_frameField (hF.nonzero _ hx) (hF.tangent _ hx) (hF.regular _ hx) (chart_tangent hF hX u v)]
  obtain ⟨hb1, hc1⟩ := h1 u
  obtain ⟨hb2, hc2⟩ := h2 u
  have hL : fderiv ℝ X u v = v.1 • fderiv ℝ X u (1, 0) + v.2 • fderiv ℝ X u (0, 1) := by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp]
    rw [map_add, map_smul, map_smul]
  congr 1
  · rw [hL, inner_add_right, inner_smul_right, inner_smul_right, hb1, hb2]; ring
  · unfold cForm
    rw [hL, cross_add_right, cross_smul_right, cross_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, add_div, mul_div_assoc, mul_div_assoc, hc1, hc2]
    ring

theorem frameField_zero (B : E3 → E3) (s : E3 → ℝ) (x : E3) : frameField B s 0 0 x = 0 := by
  simp [frameField]

/-- The row matrix of a joint chart is invertible. -/
theorem chart_det_ne_zero (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    {bθ bφ cθ cφ : ℝ} (h1 : HasBoozerCoefficients B s X (1, 0) bθ cθ)
    (h2 : HasBoozerCoefficients B s X (0, 1) bφ cφ) : bθ * cφ - bφ * cθ ≠ 0 := by
  intro hdet
  have hz : ∀ v : ℝ × ℝ, bθ * v.1 + bφ * v.2 = 0 → cθ * v.1 + cφ * v.2 = 0 → v = 0 := by
    intro v e1 e2
    apply hX.immersion 0
    rw [map_zero, chart_fderiv hF hX h1 h2, e1, e2, frameField_zero]
  by_cases hb : bθ = 0 ∧ bφ = 0
  · by_cases hc : cθ = 0 ∧ cφ = 0
    · have := hz (1, 0) (by simp [hb.1]) (by simp [hc.1])
      simp [Prod.ext_iff] at this
    · have := hz (cφ, -cθ) (by linear_combination hdet) (by ring)
      apply hc
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at this
      exact ⟨this.2, this.1⟩
  · have := hz (bφ, -bθ) (by ring) (by linear_combination -hdet)
    apply hb
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at this
    exact ⟨this.2, this.1⟩

end Chart

/-! ### The affine change -/

/-- A real affine map of the angle plane. -/
def affAngles (a00 a01 a10 a11 : ℝ) (d u : ℝ × ℝ) : ℝ × ℝ :=
  (a00 * u.1 + a01 * u.2 + d.1, a10 * u.1 + a11 * u.2 + d.2)

/-- Its linear part. -/
noncomputable def linAngles (a00 a01 a10 a11 : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a00 • ContinuousLinearMap.fst ℝ ℝ ℝ + a01 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (a10 • ContinuousLinearMap.fst ℝ ℝ ℝ + a11 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem linAngles_apply (a00 a01 a10 a11 : ℝ) (v : ℝ × ℝ) :
    linAngles a00 a01 a10 a11 v = (a00 * v.1 + a01 * v.2, a10 * v.1 + a11 * v.2) := by
  simp [linAngles]

theorem hasFDerivAt_affAngles (a00 a01 a10 a11 : ℝ) (d u : ℝ × ℝ) :
    HasFDerivAt (affAngles a00 a01 a10 a11 d) (linAngles a00 a01 a10 a11) u := by
  have h := (linAngles a00 a01 a10 a11).hasFDerivAt (x := u)
  have := h.add_const d
  convert this using 1
  funext v
  ext <;> simp [affAngles, linAngles_apply]

theorem changeAngles_eq (L : Matrix (Fin 2) (Fin 2) ℤ) (d u : ℝ × ℝ) :
    changeAngles L d u = affAngles (L 0 0) (L 0 1) (L 1 0) (L 1 1) d u := rfl

theorem sameAngle_two_pi : SameAngle (2 * Real.pi) 0 := ⟨1, by simp⟩

theorem sameAngle_refl (u : ℝ) : SameAngle u u := ⟨0, by simp⟩

theorem int_of_sameAngle {a d : ℝ} (h : SameAngle (2 * Real.pi * a + d) d) : ∃ k : ℤ, a = k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have : 2 * Real.pi * a = 2 * Real.pi * k := by linarith
  exact mul_left_cancel₀ hpi this

section Change

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X Y : ℝ × ℝ → E3}

/-- The change of joint chart on one leaf, with the row relation `P_X L = P_Y`. -/
theorem chart_change (hF : FrameHyp V B s) (hcpt : IsCompact (leaf V s t))
    (hX : IsJointChart (leaf V s t) B s X) (hY : IsJointChart (leaf V s t) B s Y)
    {bθ bφ cθ cφ eθ eφ fθ fφ : ℝ}
    (hX1 : HasBoozerCoefficients B s X (1, 0) bθ cθ) (hX2 : HasBoozerCoefficients B s X (0, 1) bφ cφ)
    (hY1 : HasBoozerCoefficients B s Y (1, 0) eθ fθ) (hY2 : HasBoozerCoefficients B s Y (0, 1) eφ fφ) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℤ, ∃ d : ℝ × ℝ, (∀ u, Y u = X (changeAngles L d u)) ∧
      bθ * L 0 0 + bφ * L 1 0 = eθ ∧ bθ * L 0 1 + bφ * L 1 1 = eφ ∧
      cθ * L 0 0 + cφ * L 1 0 = fθ ∧ cθ * L 0 1 + cφ * L 1 1 = fφ := by
  have hΔ := chart_det_ne_zero hF hX hX1 hX2
  set Δ := bθ * cφ - bφ * cθ with hΔdef
  set a00 := (cφ * eθ - bφ * fθ) / Δ
  set a01 := (cφ * eφ - bφ * fφ) / Δ
  set a10 := (bθ * fθ - cθ * eθ) / Δ
  set a11 := (bθ * fφ - cθ * eφ) / Δ
  have r1 : bθ * a00 + bφ * a10 = eθ := by
    simp only [a00, a10]; field_simp; ring
  have r2 : bθ * a01 + bφ * a11 = eφ := by
    simp only [a01, a11]; field_simp; ring
  have r3 : cθ * a00 + cφ * a10 = fθ := by
    simp only [a00, a10]; field_simp; ring
  have r4 : cθ * a01 + cφ * a11 = fφ := by
    simp only [a01, a11]; field_simp; ring
  obtain ⟨d, hd⟩ : ∃ d, X d = Y 0 := by
    have := chart_mem hY 0
    rw [← hX.range_eq] at this
    exact this
  set Z : ℝ × ℝ → E3 := fun u => X (affAngles a00 a01 a10 a11 d u)
  have hZd : Differentiable ℝ Z := fun u =>
    ((chart_differentiable hX _).hasFDerivAt.comp u
      (hasFDerivAt_affAngles a00 a01 a10 a11 d u)).differentiableAt
  have hZ : ∀ u v, fderiv ℝ Z u v =
      frameField B s (eθ * v.1 + eφ * v.2) (fθ * v.1 + fφ * v.2) (Z u) := by
    intro u v
    have := ((chart_differentiable hX _).hasFDerivAt.comp u
      (hasFDerivAt_affAngles a00 a01 a10 a11 d u)).fderiv
    show fderiv ℝ (X ∘ affAngles a00 a01 a10 a11 d) u v = _
    rw [this]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, linAngles_apply]
    rw [chart_fderiv hF hX hX1 hX2]
    congr 1
    · linear_combination v.1 * r1 + v.2 * r2
    · linear_combination v.1 * r3 + v.2 * r4
  have hYZ : Y = Z := eq_of_frame hF (leaf_subset V s t) hcpt
    (fun v => (eθ * v.1 + eφ * v.2, fθ * v.1 + fφ * v.2)) (chart_differentiable hY) hZd
    (fun u v => chart_fderiv hF hY hY1 hY2 u v) hZ (chart_mem hY) (fun u => chart_mem hX _)
    (by simp [Z, affAngles, hd])
  -- integrality from the period lattice
  have hper : ∀ v : ℝ × ℝ, Y v = Y 0 → SameAngle (affAngles a00 a01 a10 a11 d v).1 d.1 ∧
      SameAngle (affAngles a00 a01 a10 a11 d v).2 d.2 := by
    intro v hv
    have : X (affAngles a00 a01 a10 a11 d v) = X d := by
      rw [hd, ← hv, hYZ]
    exact (hX.fibers _ _).1 this
  have e1 : Y (2 * Real.pi, 0) = Y 0 :=
    (hY.fibers _ _).2 ⟨sameAngle_two_pi, sameAngle_refl 0⟩
  have e2 : Y (0, 2 * Real.pi) = Y 0 :=
    (hY.fibers _ _).2 ⟨sameAngle_refl 0, sameAngle_two_pi⟩
  obtain ⟨p1, p2⟩ := hper _ e1
  obtain ⟨p3, p4⟩ := hper _ e2
  simp only [affAngles, mul_zero, add_zero, zero_add] at p1 p2 p3 p4
  obtain ⟨k00, hk00⟩ := int_of_sameAngle (by rwa [mul_comm a00] at p1)
  obtain ⟨k10, hk10⟩ := int_of_sameAngle (by rwa [mul_comm a10] at p2)
  obtain ⟨k01, hk01⟩ := int_of_sameAngle (by rwa [mul_comm a01] at p3)
  obtain ⟨k11, hk11⟩ := int_of_sameAngle (by rwa [mul_comm a11] at p4)
  refine ⟨!![k00, k01; k10, k11], d, ?_, ?_⟩
  · intro u
    rw [hYZ]
    simp only [Z, changeAngles_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      ← hk00, ← hk01, ← hk10, ← hk11]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, ← hk00, ← hk01, ← hk10, ← hk11]
    exact ⟨r1, r2, r3, r4⟩

/-- An integral matrix relating the rows of two joint charts of one leaf is unimodular. -/
theorem chart_change_isUnit (hF : FrameHyp V B s) (hcpt : IsCompact (leaf V s t))
    (hX : IsJointChart (leaf V s t) B s X) (hY : IsJointChart (leaf V s t) B s Y)
    {bθ bφ cθ cφ eθ eφ fθ fφ : ℝ}
    (hX1 : HasBoozerCoefficients B s X (1, 0) bθ cθ) (hX2 : HasBoozerCoefficients B s X (0, 1) bφ cφ)
    (hY1 : HasBoozerCoefficients B s Y (1, 0) eθ fθ) (hY2 : HasBoozerCoefficients B s Y (0, 1) eφ fφ)
    {L : Matrix (Fin 2) (Fin 2) ℤ}
    (r1 : bθ * L 0 0 + bφ * L 1 0 = eθ) (r2 : bθ * L 0 1 + bφ * L 1 1 = eφ)
    (r3 : cθ * L 0 0 + cφ * L 1 0 = fθ) (r4 : cθ * L 0 1 + cφ * L 1 1 = fφ) : IsUnit L.det := by
  obtain ⟨L', d', -, q1, q2, q3, q4⟩ := chart_change hF hcpt hY hX hY1 hY2 hX1 hX2
  have hΔ := chart_det_ne_zero hF hX hX1 hX2
  have hdet : ((L.det * L'.det : ℤ) : ℝ) = 1 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    push_cast
    apply mul_left_cancel₀ hΔ
    linear_combination ((L' 0 0 : ℝ) * L' 1 1 - L' 0 1 * L' 1 0) *
        ((cθ * L 0 1 + cφ * L 1 1) * r1 + eθ * r4 - (cθ * L 0 0 + cφ * L 1 0) * r2 - eφ * r3) +
      (fθ * L' 0 1 + fφ * L' 1 1) * q1 + bθ * q4 - (fθ * L' 0 0 + fφ * L' 1 0) * q2 - bφ * q3
  exact IsUnit.of_mul_eq_one _ (by exact_mod_cast hdet)

/-- Part 2 of `JointBoozerAtlas` on one leaf: any two joint charts differ by an integral affine
change of angles, `Y u = X (L u + d)`, with `det L = ±1`. -/
theorem leaf_change (hF : FrameHyp V B s) (hcpt : IsCompact (leaf V s t))
    (hX : IsJointChart (leaf V s t) B s X) (hY : IsJointChart (leaf V s t) B s Y) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit L.det ∧
      ∃ d : ℝ × ℝ, ∀ u : ℝ × ℝ, Y u = X (changeAngles L d u) := by
  obtain ⟨bθ, bφ, cθ, cφ, hX1, hX2⟩ := hX.coefficients
  obtain ⟨eθ, eφ, fθ, fφ, hY1, hY2⟩ := hY.coefficients
  obtain ⟨L, d, hL, r1, r2, r3, r4⟩ := chart_change hF hcpt hX hY hX1 hX2 hY1 hY2
  exact ⟨L, chart_change_isUnit hF hcpt hX hY hX1 hX2 hY1 hY2 r1 r2 r3 r4, d, hL⟩

end Change

end QS.JointBoozer
