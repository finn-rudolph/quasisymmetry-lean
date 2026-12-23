module

public import QS.Statements.RotationIsTranslation
import QS.Proofs.RotationIsTranslationLeaf
import QS.Proofs.JointBoozerFamily
import QS.Proofs.JointBoozerChange
import QS.Proofs.JointBoozerFrame
import QS.Proofs.RegularActionLeaf
import QS.Proofs.PropagateFlow
import QS.Proofs.PropagateFlat
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.ResonantBandFlow
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Rotations are translations in the joint charts (`statements/RotationIsTranslation.md`).

On each leaf `rot_local` gives one vector `κ_t` with `R(X_t u) = DX_t(u) κ_t`. Its two Boozer
values are those of `R` at `X_t 0`, so Cramer's rule with the rows of `X_t` writes it as the
continuous function `rotVec t`. The ODE `x' = R(x)` gives `T_v(X_t u) = X_t(u + v κ_t)`, and
`T_{2π} = id` with the fibres of the chart makes `κ_t` integral. A continuous integral
function on the interval is constant: `κ_t = (N, M)`. The pair is primitive since the rotation
through `2π / gcd` fixes no point of the band.

The proof uses frame uniqueness (`eq_of_frame` in `rot_chart`) to avoid lifting the flow to `ℝ²`. -/

namespace QS.RotTrans

open scoped ContDiff Topology
open Filter JointBoozer RegularAction

/-- The first Boozer value of the rotation field at the base point of the leaf `t`. -/
noncomputable def rotB (B : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (o e : E3) (t : ℝ) : ℝ :=
  inner ℝ (B (X t 0)) (rotationField o e (X t 0))

/-- The second Boozer value of the rotation field at the base point of the leaf `t`. -/
noncomputable def rotC (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (o e : E3) (t : ℝ) :
    ℝ :=
  cForm B s (X t 0) (rotationField o e (X t 0))

/-- The determinant of the rows of the chart `X_t`. -/
noncomputable def rowDet (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (t : ℝ) : ℝ :=
  rowB B (X t) (1, 0) * rowC B s (X t) (0, 1) - rowB B (X t) (0, 1) * rowC B s (X t) (1, 0)

/-- The rotation vector of the leaf `t`, by Cramer's rule. -/
noncomputable def rotVec (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (o e : E3) (t : ℝ) :
    ℝ × ℝ :=
  ((rotB B X o e t * rowC B s (X t) (0, 1) - rowB B (X t) (0, 1) * rotC B s X o e t) /
      rowDet B s X t,
    (rowB B (X t) (1, 0) * rotC B s X o e t - rowC B s (X t) (1, 0) * rotB B X o e t) /
      rowDet B s X t)

theorem cForm_comb (B : E3 → E3) (s : E3 → ℝ) (x w₁ w₂ : E3) (a b : ℝ) :
    cForm B s x (a • w₁ + b • w₂) = a * cForm B s x w₁ + b * cForm B s x w₂ := by
  unfold cForm
  rw [cross_add_right', cross_smul_right', cross_smul_right', inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

theorem map_comb (L : ℝ × ℝ →L[ℝ] E3) (κ : ℝ × ℝ) :
    L κ = κ.1 • L (1, 0) + κ.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- A pair `(N, M) ≠ 0` such that `v N, v M ∈ 2πℤ` only for `v ∈ 2πℤ` is primitive. -/
theorem coprime_of_period {M N : ℤ} (h0 : ((N : ℝ), (M : ℝ)) ≠ 0)
    (h : ∀ v : ℝ, SameAngle (v * N) 0 → SameAngle (v * M) 0 → SameAngle v 0) :
    Nat.Coprime M.natAbs N.natAbs := by
  have hgpos : 0 < Int.gcd M N := by
    rw [Int.gcd_pos_iff]
    by_contra hc
    push Not at hc
    apply h0
    rw [hc.1, hc.2]
    simp
  have hg : ((Int.gcd M N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  obtain ⟨a, ha⟩ := Int.gcd_dvd_right M N
  obtain ⟨b, hb⟩ := Int.gcd_dvd_left M N
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hmul : ∀ c : ℤ, 2 * Real.pi / (Int.gcd M N : ℕ) * (((Int.gcd M N : ℕ) : ℤ) * c : ℤ) - 0 =
      (c : ℝ) * (2 * Real.pi) := by
    intro c
    push_cast
    rw [sub_zero, show 2 * Real.pi / (Int.gcd M N : ℕ) * ((Int.gcd M N : ℕ) * (c : ℝ)) =
      c * (2 * Real.pi) * ((Int.gcd M N : ℕ) / (Int.gcd M N : ℕ)) by ring, div_self hg, mul_one]
  have hN : (N : ℝ) = (((Int.gcd M N : ℕ) : ℤ) * a : ℤ) := congrArg (fun z : ℤ => (z : ℝ)) ha
  have hM : (M : ℝ) = (((Int.gcd M N : ℕ) : ℤ) * b : ℤ) := congrArg (fun z : ℤ => (z : ℝ)) hb
  have hv := h (2 * Real.pi / (Int.gcd M N : ℕ)) ⟨a, by rw [hN]; exact hmul a⟩
    ⟨b, by rw [hM]; exact hmul b⟩
  obtain ⟨k, hk⟩ := hv
  rw [sub_zero, div_eq_iff hg] at hk
  have hkg : (k : ℝ) * (Int.gcd M N : ℕ) = 1 := by
    have : (2 * Real.pi) * ((k : ℝ) * (Int.gcd M N : ℕ)) = (2 * Real.pi) * 1 := by
      linear_combination -hk
    exact mul_left_cancel₀ hpi this
  have hkg' : k * ((Int.gcd M N : ℕ) : ℤ) = 1 := by exact_mod_cast hkg
  have h1 : ((Int.gcd M N : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_left (by positivity) hkg'
  have h2 : Int.gcd M N = 1 := by exact_mod_cast h1
  rw [Int.gcd_eq_natAbs] at h2
  exact h2

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {o e : E3}

section Global

variable (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X)

include hb hX in
theorem rowDet_ne_zero {t : ℝ} (ht : t ∈ I) : rowDet B s X t ≠ 0 := by
  have hXc := hX.chart t ht
  exact chart_det_ne_zero (frameHyp_of_band hb) hXc (chart_rows hXc).1 (chart_rows hXc).2

include hb hX in
/-- A constant description of the rotation field on the leaf is `rotVec t`. -/
theorem eq_rotVec {t : ℝ} (ht : t ∈ I) {κ : ℝ × ℝ}
    (hκ : ∀ u, rotationField o e (X t u) = fderiv ℝ (X t) u κ) : κ = rotVec B s X o e t := by
  have hΔ := rowDet_ne_zero hb hX ht
  have h0 := hκ 0
  rw [map_comb] at h0
  have h1 : rotB B X o e t = rowB B (X t) (1, 0) * κ.1 + rowB B (X t) (0, 1) * κ.2 := by
    simp only [rotB, rowB, h0, inner_add_right, real_inner_smul_right]; ring
  have h2 : rotC B s X o e t = rowC B s (X t) (1, 0) * κ.1 + rowC B s (X t) (0, 1) * κ.2 := by
    simp only [rotC, rowC, h0, cForm_comb]; ring
  unfold rotVec
  rw [h1, h2]
  unfold rowDet at hΔ ⊢
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [eq_div_iff hΔ] <;> ring

include hb hX in
theorem continuousOn_rotVec : ContinuousOn (rotVec B s X o e) I := by
  have hF := frameHyp_of_band hb
  have hIo := hb.label.interval_open
  have hm : Set.MapsTo (fun t => X t 0) I V := fun t ht => (chart_mem (hX.chart t ht) 0).1
  have hx := continuousOn_base hX 0
  have hB : ContinuousOn (fun t => B (X t 0)) I := hF.field.continuousOn.comp hx hm
  have hR : ContinuousOn (fun t => rotationField o e (X t 0)) I :=
    (contDiff_rotationField o e).continuous.comp_continuousOn hx
  have hg : ContinuousOn (fun t => gradient s (X t 0)) I := (continuousOn_gradient hF).comp hx hm
  have hrB : ContinuousOn (rotB B X o e) I := ContinuousOn.inner (𝕜 := ℝ) hB hR
  have hrC : ContinuousOn (rotC B s X o e) I := by
    have hcr : ContinuousOn (fun t => cross (B (X t 0)) (rotationField o e (X t 0))) I :=
      JointBoozer.continuous_cross.comp_continuousOn (hB.prodMk hR)
    exact (ContinuousOn.inner (𝕜 := ℝ) hg hcr).div (hg.norm.pow 2)
      fun t ht => pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.regular _ (hm ht)))
  have b1 := continuousOn_rowB hF hIo hX (1, 0)
  have b2 := continuousOn_rowB hF hIo hX (0, 1)
  have c1 := continuousOn_rowC hF hIo hX (1, 0)
  have c2 := continuousOn_rowC hF hIo hX (0, 1)
  have hD : ContinuousOn (rowDet B s X) I := (b1.mul c2).sub (b2.mul c1)
  have hD0 : ∀ t ∈ I, rowDet B s X t ≠ 0 := fun t ht => rowDet_ne_zero hb hX ht
  exact (((hrB.mul c2).sub (b2.mul hrC)).div hD hD0).prodMk
    (((b1.mul hrC).sub (c1.mul hrB)).div hD hD0)

include hX in
/-- The orbits of the rotation are straight lines in the chart (uniqueness for `x' = R(x)`). -/
theorem rot_orbit (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ I) {κ : ℝ × ℝ}
    (hκ : ∀ u, rotationField o e (X t u) = fderiv ℝ (X t) u κ) (u : ℝ × ℝ) (v : ℝ) :
    rotatePoint o e v (X t u) = X t (u + v • κ) := by
  have hXd := chart_differentiable (hX.chart t ht)
  have hg : ∀ r : ℝ, HasDerivAt (fun w : ℝ => X t (u + w • κ))
      (rotationField o e (X t (u + r • κ))) r := by
    intro r
    have hl : HasDerivAt (fun w : ℝ => u + w • κ) κ r := by
      simpa using ((hasDerivAt_id r).smul_const κ).const_add u
    rw [hκ]
    exact (hXd _).hasFDerivAt.comp_hasDerivAt r hl
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => rotatePoint o e w (X t u))
    (g := fun w => X t (u + w • κ))
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun r => ⟨hasDerivAt_rotatePoint he _ r, trivial⟩)
    (fun r => ⟨hg r, trivial⟩)
    (by simp only [rotatePoint_zero, zero_smul, add_zero])
  exact congrFun this v

include hX in
/-- `T_{2π} = id` makes the vector integral. -/
theorem rot_int (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ I) {κ : ℝ × ℝ}
    (hκ : ∀ u, rotationField o e (X t u) = fderiv ℝ (X t) u κ) :
    (∃ k : ℤ, κ.1 = k) ∧ ∃ k : ℤ, κ.2 = k := by
  have h := rot_orbit hX he ht hκ 0 (2 * Real.pi)
  rw [ResonantBand.rotatePoint_two_pi, zero_add] at h
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := ((hX.chart t ht).fibers _ _).1 h.symm
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hk₁ hk₂
  exact ⟨⟨k₁, mul_left_cancel₀ hpi (by linear_combination hk₁)⟩,
    ⟨k₂, mul_left_cancel₀ hpi (by linear_combination hk₂)⟩⟩

end Global

end QS.RotTrans

open QS QS.RotTrans QS.JointBoozer in
public theorem QS.RotationIsTranslation.proof : QS.RotationIsTranslation := by
  intro V B p s I hb X hX o e he hR
  have hIo := hb.label.interval_open
  have hIc : IsPreconnected I := hb.label.interval_connected.isPreconnected
  obtain ⟨t₀, ht₀⟩ := hb.label.interval_nonempty
  have hdesc : ∀ t ∈ I, ∀ u,
      rotationField o e (X t u) = fderiv ℝ (X t) u (rotVec B s X o e t) := by
    intro t ht
    obtain ⟨κ, hκ⟩ := rot_local hb hX he hR ht
    rw [← eq_rotVec hb hX ht hκ]
    exact hκ
  have hint : ∀ t ∈ I, (∃ k : ℤ, (rotVec B s X o e t).1 = k) ∧
      ∃ k : ℤ, (rotVec B s X o e t).2 = k :=
    fun t ht => rot_int hX he ht (hdesc t ht)
  have hc := continuousOn_rotVec hb hX (o := o) (e := e)
  obtain ⟨N, hN⟩ := (hint t₀ ht₀).1
  obtain ⟨M, hM⟩ := (hint t₀ ht₀).2
  have hconst : ∀ t ∈ I, rotVec B s X o e t = ((N : ℝ), (M : ℝ)) := by
    intro t ht
    have e1 := eq_of_int_valued hIo hIc (f := fun t => (rotVec B s X o e t).1) hc.fst
      (fun r hr => (hint r hr).1) ht₀ ht
    have e2 := eq_of_int_valued hIo hIc (f := fun t => (rotVec B s X o e t).2) hc.snd
      (fun r hr => (hint r hr).2) ht₀ ht
    exact Prod.ext (e1.trans hN) (e2.trans hM)
  have hK : ∀ t ∈ I, ∀ u,
      rotationField o e (X t u) = fderiv ℝ (X t) u ((N : ℝ), (M : ℝ)) :=
    fun t ht u => by rw [← hconst t ht]; exact hdesc t ht u
  have horb : ∀ t ∈ I, ∀ u (v : ℝ),
      rotatePoint o e v (X t u) = X t (u + v • ((N : ℝ), (M : ℝ))) :=
    fun t ht u v => rot_orbit hX he ht (hK t ht) u v
  have hoff : ∀ x ∈ V, rotationField o e x ≠ 0 := fun x hx => rotationField_ne_zero hb he hR hx
  have hfree : ∀ x ∈ V, ∀ v : ℝ, rotatePoint o e v x = x ↔ SameAngle v 0 := by
    intro x hx v
    constructor
    · intro h
      obtain ⟨n, hn⟩ :=
        (Real.cos_eq_one_iff v).1 (ResonantBand.cos_eq_one_of_rotatePoint_eq he (hoff x hx) h)
      exact ⟨n, by rw [sub_zero]; exact hn.symm⟩
    · rintro ⟨n, hn⟩
      rw [sub_zero] at hn
      subst hn
      have hs : Real.sin (n * (2 * Real.pi)) = 0 := by simpa using Real.sin_int_mul_two_pi_sub 0 n
      simp [rotatePoint, rotateVector, Real.cos_int_mul_two_pi, hs]
  have hbase := (chart_mem (hX.chart t₀ ht₀) 0).1
  have h0 : ((N : ℝ), (M : ℝ)) ≠ 0 := by
    intro hz
    apply hoff _ hbase
    rw [hK t₀ ht₀ 0, hz, map_zero]
  have hcop : Nat.Coprime M.natAbs N.natAbs := by
    apply coprime_of_period h0
    intro v hvN hvM
    have hfix : X t₀ (0 + v • ((N : ℝ), (M : ℝ))) = X t₀ 0 := by
      rw [(hX.chart t₀ ht₀).fibers]
      simp only [zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
        Prod.snd_zero]
      exact ⟨hvN, hvM⟩
    rw [← horb t₀ ht₀ 0 v] at hfix
    exact (hfree _ hbase v).1 hfix
  refine ⟨M, N, hX, hcop, ?_, ?_⟩
  · exact
      { smooth := (contDiff_rot_uncurry o e).contDiffOn
        generator_smooth := (contDiff_rotationField o e).contDiffOn
        nonzero := hoff
        image_eq := fun v => (hR v).1
        zero := fun x _ => rotatePoint_zero o e x
        add := fun x _ v w => rotatePoint_add he o v w x
        free := hfree
        velocity := fun x _ v => hasDerivAt_rotatePoint he x v }
  · intro t ht
    unfold HasAngularOrbit
    simp only [one_smul]
    exact fun u => ⟨hK t ht u, horb t ht u⟩
