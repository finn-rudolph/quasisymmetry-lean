module

public import QS.Proofs.AnalyticRigidityCurrent
public import QS.Defs.QuasisymmetricFilling
import QS.Lib.ConstantDirection
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The ratio defect (steps A4 and A5)

Write `F = |B|²`, and `Y = B / F`, `Y⊥ = (∇s × B) / F` for the frame
fields `W_(1,0)`, `W_(0,1)`. The slope `slope B s v` is the derivative of
`F` along the frame field `W_v = v₁ Y + v₂ Y⊥`. The ratio defect is the
determinant

  `E_v = Y(F) · W_v(Y⊥(F)) - Y⊥(F) · W_v(Y(F))`

of the row of slopes `(Y(F), Y⊥(F))` and its derivative along `W_v`. In
Boozer angles the slopes are, up to a constant change of basis, the partial
derivatives of `f = F ∘ X`, and `E_v` is the determinant of `df` and a
derivative of `df`. On a quasisymmetric surface `f` is constant in a fixed
direction `k`, so `df` and its derivatives all annihilate `k`, and every
`E_v` vanishes (step A4). The functions `curl B · ∇s` and `E_v` are
analytic where the field and the label are (step A5).
-/

@[expose] public section

namespace QS.Analytic

open JointBoozer
open scoped ContDiff

/-- The derivative of `|B|²` along the frame field `W_v`. -/
noncomputable def slope (B : E3 → E3) (s : E3 → ℝ) (v : ℝ × ℝ) (x : E3) : ℝ :=
  fderiv ℝ (fun y => ‖B y‖ ^ 2) x (frameField B s v.1 v.2 x)

/-- The ratio defect `E_v`: the determinant of the two slopes and their
derivatives along `W_v`. It vanishes when the ratio of the slopes does not
change in the direction `v`. -/
noncomputable def ratioDefect (B : E3 → E3) (s : E3 → ℝ) (v : ℝ × ℝ) (x : E3) : ℝ :=
  slope B s (1, 0) x * fderiv ℝ (slope B s (0, 1)) x (frameField B s v.1 v.2 x) -
    slope B s (0, 1) x * fderiv ℝ (slope B s (1, 0)) x (frameField B s v.1 v.2 x)

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}

/-- Regularity of a slope costs one derivative of field and label. -/
theorem contDiffAt_slope {x : E3} {n : WithTop ℕ∞} (hB : ContDiffAt ℝ (n + 1) B x)
    (hs : ContDiffAt ℝ (n + 1) s x) (h0 : B x ≠ 0) (v : ℝ × ℝ) :
    ContDiffAt ℝ n (slope B s v) x :=
  ((hB.norm_sq ℝ).fderiv_right le_rfl).clm_apply
    (contDiffAt_frameField (hB.of_le (by exact le_self_add)) hs h0 v.1 v.2)

/-- Step A5. The normal current `curl B · ∇s` is analytic where field and label are. -/
theorem analytic_current (hB : AnalyticOnNhd ℝ B V) (hs : AnalyticOnNhd ℝ s V) :
    AnalyticOnNhd ℝ (fun x => inner ℝ (curl B x) (gradient s x)) V := by
  intro x hx
  have hp (j i) : ContDiffAt ℝ ω (fun y => partialDeriv B y j i) x := by
    have hd := ((hB x hx).contDiffAt (n := ω)).fderiv_right (m := ω) le_top
    exact (contDiffAt_piLp 2).mp (hd.clm_apply
      (contDiffAt_const (c := EuclideanSpace.single j (1 : ℝ)))) i
  have hc : ContDiffAt ℝ ω (curl B) x := by
    refine (contDiffAt_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact (hp 1 2).sub (hp 2 1)
    · exact (hp 2 0).sub (hp 0 2)
    · exact (hp 0 1).sub (hp 1 0)
  exact (hc.inner ℝ (contDiffAt_gradient (hs x hx).contDiffAt)).analyticAt

/-- Step A5. Every ratio defect is analytic where field and label are and `B ≠ 0`. -/
theorem analytic_ratioDefect (hB : AnalyticOnNhd ℝ B V) (hs : AnalyticOnNhd ℝ s V)
    (h0 : ∀ x ∈ V, B x ≠ 0) (v : ℝ × ℝ) : AnalyticOnNhd ℝ (ratioDefect B s v) V := by
  intro x hx
  have hw := contDiffAt_frameField (n := ω) (hB x hx).contDiffAt
    (hs x hx).contDiffAt (h0 x hx) v.1 v.2
  have hg := contDiffAt_slope (n := ω) (hB x hx).contDiffAt (hs x hx).contDiffAt (h0 x hx)
  have hd (a) := ((hg a).fderiv_right (m := ω) le_top).clm_apply hw
  exact (((hg (1, 0)).mul (hd (0, 1))).sub ((hg (0, 1)).mul (hd (1, 0)))).analyticAt

/-- The derivative of a joint chart is a frame field, with Boozer values
depending on the angle direction through a constant invertible matrix `A`. -/
theorem chart_basis (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ u v,
      fderiv ℝ X u v = frameField B s (A v).1 (A v).2 (X u) := by
  obtain ⟨b, b', c, c', h₁, h₂⟩ := hX.coefficients
  let L := linAngles b b' c c'
  have he (u v) : fderiv ℝ X u v = frameField B s (L v).1 (L v).2 (X u) := by
    rw [chart_fderiv hF hX h₁ h₂, show L v = _ from linAngles_apply b b' c c' v]
  have hi : Function.Injective L := by
    intro v w h
    apply hX.immersion 0
    rw [he, he, h]
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩).toContinuousLinearEquiv, he⟩

/-- The derivative of `|B|² ∘ X` in the angle direction `a` is the slope for `A a`. -/
theorem chart_slope (hF : FrameHyp V B s)
    (hX : IsJointChart (leaf V s t) B s X) {A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hA : ∀ u v, fderiv ℝ X u v = frameField B s (A v).1 (A v).2 (X u)) (u a : ℝ × ℝ) :
    fderiv ℝ (fun z => ‖B (X z)‖ ^ 2) u a =
      slope B s (A a) (X u) := by
  have hd := ((hF.contDiffAt_field (chart_mem hX u).1).norm_sq ℝ).differentiableAt (by simp)
  unfold slope
  rw [show (fun z => ‖B (X z)‖ ^ 2) = (fun x => ‖B x‖ ^ 2) ∘ X from rfl,
    fderiv_comp u hd (chart_differentiable hX u), ContinuousLinearMap.comp_apply, hA]

/-- Expand the chart derivative in the two coordinate slopes. -/
private theorem derivative_in_chart (hF : FrameHyp V B s)
    (hX : IsJointChart (leaf V s t) B s X) {A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hA : ∀ u v, fderiv ℝ X u v = frameField B s (A v).1 (A v).2 (X u)) (u a : ℝ × ℝ) :
    fderiv ℝ (fun z => ‖B (X z)‖ ^ 2) u a =
      (A a).1 * slope B s (1, 0) (X u) + (A a).2 * slope B s (0, 1) (X u) := by
  have hw : frameField B s (A a).1 (A a).2 (X u) =
      (A a).1 • frameField B s 1 0 (X u) + (A a).2 • frameField B s 0 1 (X u) := by
    simp only [frameField, one_smul, zero_smul, add_zero, zero_add, smul_add]
    rw [smul_comm (A a).1, smul_comm (A a).2]
  rw [chart_slope hF hX hA]
  unfold slope
  rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Differentiate the slope identity once more, with fixed angle direction `a`. -/
private theorem second_in_chart (hF : FrameHyp V B s)
    (hX : IsJointChart (leaf V s t) B s X) {A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hA : ∀ u v, fderiv ℝ X u v = frameField B s (A v).1 (A v).2 (X u)) (u v a : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun z => ‖B (X z)‖ ^ 2)) u v a =
      (A a).1 * fderiv ℝ (slope B s (1, 0)) (X u) (frameField B s (A v).1 (A v).2 (X u)) +
      (A a).2 * fderiv ℝ (slope B s (0, 1)) (X u) (frameField B s (A v).1 (A v).2 (X u)) := by
  have hm := (chart_mem hX u).1
  have hg (b) := ((contDiffAt_slope (n := ∞) (hF.contDiffAt_field hm)
    (hF.contDiffAt_label hm) (hF.nonzero _ hm) b).differentiableAt
      (by simp)).hasFDerivAt.comp u (chart_differentiable hX u).hasFDerivAt
  have hf := ((hF.field.comp_contDiff (chart_contDiff hF hX)
    (fun z => (chart_mem hX z).1)).norm_sq ℝ)
  have hd := ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero u).hasFDerivAt
  have hl := hd.clm_apply (hasFDerivAt_const a u)
  have hr := ((hg (1, 0)).const_smul (A a).1).add ((hg (0, 1)).const_smul (A a).2)
  have e := congrArg (fun L => L v) (hl.unique (hr.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => derivative_in_chart hF hX hA z a)))
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, zero_add, smul_apply, smul_eq_mul, hA] using e

/-- In a joint chart the ratio defect is the determinant of the first
derivative of `f = |B|² ∘ X` and its derivative in a fixed direction. -/
theorem chart_defect (hF : FrameHyp V B s)
    (hX : IsJointChart (leaf V s t) B s X) {A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hA : ∀ u v, fderiv ℝ X u v = frameField B s (A v).1 (A v).2 (X u)) (u v a b : ℝ × ℝ) :
    let f := fun z => ‖B (X z)‖ ^ 2
    fderiv ℝ f u a * fderiv ℝ (fderiv ℝ f) u v b - fderiv ℝ f u b * fderiv ℝ (fderiv ℝ f) u v a =
      ((A a).1 * (A b).2 - (A a).2 * (A b).1) * ratioDefect B s (A v) (X u) := by
  dsimp only
  rw [derivative_in_chart hF hX hA, derivative_in_chart hF hX hA,
    second_in_chart hF hX hA, second_in_chart hF hX hA]
  unfold ratioDefect
  ring

/-- On a quasisymmetric surface some joint chart has a nonzero direction `k`
along which `|B|² ∘ X` is constant: the profile depends on `Mθ - Nφ` only. -/
theorem exists_chart_null (hF : FrameHyp V B s)
    (hQ : IsQuasisymmetricOn (leaf V s t) B s) :
    ∃ (X : ℝ × ℝ → E3) (k : ℝ × ℝ), IsJointChart (leaf V s t) B s X ∧ k ≠ 0 ∧
      ∀ u, fderiv ℝ (fun z => ‖B (X z)‖ ^ 2) u k = 0 := by
  obtain ⟨X, M, N, b, hX, hcop, -, -, hp⟩ := hQ
  let k := ((N : ℝ), (M : ℝ))
  have hk : k ≠ 0 := by
    intro he
    have hN : N = 0 := by simpa [k] using congrArg Prod.fst he
    have hM : M = 0 := by simpa [k] using congrArg Prod.snd he
    simp [hM, hN] at hcop
  let f := fun z => ‖B (X z)‖ ^ 2
  have hf : ContDiff ℝ ∞ f :=
    (hF.field.comp_contDiff (chart_contDiff hF hX) (fun z => (chart_mem hX z).1)).norm_sq ℝ
  have hdir (u) : fderiv ℝ f u k = 0 := by
    have hline : HasDerivAt (fun r : ℝ => u + r • k) k 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const k).const_add u
    have e : f ∘ (fun r : ℝ => u + r • k) = fun _ => f u := by
      funext r
      simp only [Function.comp_apply, f, hp, k, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      congr 2
      ring
    have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [e] at hd
    simpa using hd.unique (hasDerivAt_const 0 (f u))
  exact ⟨X, k, hX, hk, hdir⟩

/-- Step A4. On a quasisymmetric surface every ratio defect vanishes: the
differential of `|B|²` in angles and its derivatives share the null
direction `k`. -/
theorem ratioDefect_eq_zero (hF : FrameHyp V B s)
    (hQ : IsQuasisymmetricOn (leaf V s t) B s) (v : ℝ × ℝ) :
    ∀ x ∈ leaf V s t, ratioDefect B s v x = 0 := by
  obtain ⟨X, k, hX, hk, hdir⟩ := exists_chart_null hF hQ
  obtain ⟨A, hA⟩ := chart_basis hF hX
  have hf : ContDiff ℝ ∞ (fun z => ‖B (X z)‖ ^ 2) :=
    (hF.field.comp_contDiff (chart_contDiff hF hX) (fun z => (chart_mem hX z).1)).norm_sq ℝ
  rw [← hX.range_eq]
  rintro _ ⟨u, rfl⟩
  have hz (w : ℝ × ℝ) : ((A k).1 * w.2 - (A k).2 * w.1) * ratioDefect B s v (X u) = 0 := by
    have he := chart_defect hF hX hA u (A.symm v) k (A.symm w)
    have hz := hessian_zero_of_eventually (hf.of_le (by simp))
      (Filter.Eventually.of_forall hdir : ∀ᶠ z in nhds u,
        fderiv ℝ (fun y => ‖B (X y)‖ ^ 2) z k = 0) (A.symm v)
    simpa only [A.apply_symm_apply, hdir, hz, zero_mul, mul_zero, sub_zero] using he.symm
  by_contra hn
  apply hk
  apply A.injective
  rw [map_zero]
  exact Prod.ext (by simpa using (mul_eq_zero.mp (hz (0, 1))).resolve_right hn)
    (by simpa using (mul_eq_zero.mp (hz (1, 0))).resolve_right hn)

end QS.Analytic
