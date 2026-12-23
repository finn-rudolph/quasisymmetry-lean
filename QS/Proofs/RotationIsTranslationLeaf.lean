module

public import QS.Defs.FamilyTranslation
public import QS.Proofs.FamilyTranslationBasic
public import QS.Proofs.JointBoozerActionVector
import QS.Proofs.RegularActionLeaf
import QS.Proofs.PropagateFlow
import QS.Proofs.PropagateFlat
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.ProfileForceFreeRotation
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The action of a rotation on one leaf (`statements/RotationIsTranslation.md`).

A rotation `T_v` preserving `V`, `B` and every leaf (`IsRotationSymmetry V ∅ B s I o e`):

* `rot_mem`, `gradient_rot`: `s ∘ T_v = s` on `V`, hence `∇s ∘ T_v = Q_v ∇s`.
* `frameField_rot`: `Q_v W(β, γ) = W(β, γ) ∘ T_v` for the frame field `W` of `JointBoozerAtlas`.
* `rot_chart`: `T_v ∘ X_t` has the same constant coframe as `X_t`, so by frame uniqueness
  `eq_of_frame` it is `X_t(· + d)` for one `d` (no lifted flow on `ℝ²` is needed).
* `rot_local`: a smooth local lift `δ` of `v ↦ T_v(X_t 0)` near `v = 0` through the local
  inverse of `(t, u) ↦ X_t u` gives `T_v X_t(u) = X_t(u + δ(v))` for small `v`, so
  `R(X_t u) = DX_t(u) δ'(0)` with one vector for the whole leaf.
* `rotationField_ne_zero`: no point of `V` is on the axis. There `T_π` would fix `B` and `∇s`,
  which are then both parallel to `e`, against `B ⊥ ∇s`, `B ≠ 0`, `∇s ≠ 0`. -/

@[expose] public section

namespace QS.RotTrans

open scoped ContDiff Topology
open Filter JointBoozer RegularAction Translation

/-- The rotation is jointly smooth in the angle and the point. -/
theorem contDiff_rot_uncurry (o e : E3) : ContDiff ℝ ∞ (Function.uncurry (rotatePoint o e)) := by
  have : Function.uncurry (rotatePoint o e) = fun q : ℝ × E3 => rotatePoint o e q.1 q.2 := rfl
  rw [this]
  unfold rotatePoint rotateVector
  have hc : ContDiff ℝ ∞ fun y : E3 => cross e y := by
    have : (fun y : E3 => cross e y) = fun y => crossLeftCLM e y := by
      funext y; rw [crossLeftCLM_apply]
    rw [this]; exact (crossLeftCLM e).contDiff
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 - o := contDiff_snd.sub contDiff_const
  have hcos : ContDiff ℝ ∞ fun q : ℝ × E3 => Real.cos q.1 := Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ ∞ fun q : ℝ × E3 => Real.sin q.1 := Real.contDiff_sin.comp contDiff_fst
  exact contDiff_const.add (((hcos.smul h1).add (hsin.smul (hc.comp h1))).add
    (((contDiff_const.sub hcos).mul (h1.inner ℝ contDiff_const)).smul contDiff_const))

theorem contDiff_rotationField (o e : E3) : ContDiff ℝ ∞ (rotationField o e) := by
  have h : rotationField o e = fun y => crossLeftCLM e (y - o) :=
    funext (rotationField_eq_crossLeftCLM o e)
  rw [h]
  exact (crossLeftCLM e).contDiff.comp (contDiff_id.sub contDiff_const)

theorem rotateVector_neg_cancel {e : E3} (he : ‖e‖ = 1) (v : ℝ) (w : E3) :
    rotateVector e v (rotateVector e (-v) w) = w := by
  have h := rotatePoint_add he 0 v (-v) w
  simp only [add_neg_cancel, rotatePoint_zero] at h
  simpa [rotatePoint] using h.symm

/-- A vector fixed by the half turn is parallel to the axis. -/
theorem fixed_half {e w : E3} (h : rotateVector e Real.pi w = w) : w = inner ℝ w e • e := by
  have hc : ∀ i, w i = inner ℝ w e * e i := by
    intro i
    have := congrArg (fun z : E3 => z i) h
    simp only [ProfileForceFree.rotateVector_apply, Real.cos_pi, Real.sin_pi] at this
    linarith
  apply E3.ext3 <;> simp [hc]

/-- A point where the rotation field vanishes is fixed by every rotation. -/
theorem rotatePoint_eq_self {o e x : E3} (he : ‖e‖ = 1) (hx : rotationField o e x = 0) (v : ℝ) :
    rotatePoint o e v x = x := by
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => rotatePoint o e w x) (g := fun _ => x)
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨hasDerivAt_rotatePoint he x t, trivial⟩)
    (fun t => ⟨by rw [hx]; exact hasDerivAt_const t x, trivial⟩)
    (by simp only [rotatePoint_zero])
  exact congrFun this v

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {o e : E3}

section Symmetry

variable (hb : IsRegularBand V B p s I) (he : ‖e‖ = 1) (hR : IsRotationSymmetry V ∅ B s I o e)
include hb he hR

omit he in
/-- The rotations preserve `V` and the label. -/
theorem rot_mem {x : E3} (hx : x ∈ V) (v : ℝ) :
    rotatePoint o e v x ∈ V ∧ s (rotatePoint o e v x) = s x := by
  have h := (hR v).2.2 (s x) (mem_I hb hx)
  have hmem : rotatePoint o e v x ∈ rotatePoint o e v '' leaf (V \ ∅) s (s x) :=
    ⟨x, ⟨⟨hx, Set.notMem_empty x⟩, rfl⟩, rfl⟩
  rw [h] at hmem
  exact ⟨hmem.1.1, hmem.2⟩

/-- `∇s ∘ T_v = Q_v ∇s`. -/
theorem gradient_rot {x : E3} (hx : x ∈ V) (v : ℝ) :
    gradient s (rotatePoint o e v x) = rotateVector e v (gradient s x) := by
  have hV := hb.label.isOpen
  have hy := (rot_mem hb hR hx v).1
  have hsd : DifferentiableAt ℝ s (rotatePoint o e v x) :=
    (hb.label.smooth.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hev : (fun y => s (rotatePoint o e v y)) =ᶠ[𝓝 x] s :=
    eventually_of_mem (hV.mem_nhds hx) fun y hy => (rot_mem hb hR hy v).2
  have hc := fderiv_comp x hsd (hasFDerivAt_rotatePoint o e v x).differentiableAt
  rw [show (s ∘ rotatePoint o e v) = fun y => s (rotatePoint o e v y) from rfl, hev.fderiv_eq,
    (hasFDerivAt_rotatePoint o e v x).fderiv] at hc
  have key : ∀ w, inner ℝ (gradient s (rotatePoint o e v x)) (rotateVector e v w) =
      inner ℝ (gradient s x) w := by
    intro w
    have := congrArg (fun L => L w) hc
    simp only [ContinuousLinearMap.comp_apply, rotateCLM_apply] at this
    rw [← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient, this]
  apply ext_inner_right ℝ
  intro w'
  rw [← rotateVector_neg_cancel he v w', key, ProfileForceFree.inner_rotateVector he]

/-- The frame field rotates with the symmetry. -/
theorem frameField_rot {x : E3} (hx : x ∈ V) (v β γ : ℝ) :
    rotateVector e v (frameField B s β γ x) = frameField B s β γ (rotatePoint o e v x) := by
  unfold frameField
  rw [(hR v).2.1 x hx, gradient_rot hb he hR hx v, norm_rotateVector he]
  simp only [ProfileForceFree.rotateVector_smul, ProfileForceFree.rotateVector_add,
    ProfileForceFree.rotateVector_cross he]

/-- No point of the band lies on the axis. -/
theorem rotationField_ne_zero {x : E3} (hx : x ∈ V) : rotationField o e x ≠ 0 := by
  intro h0
  have hfix := rotatePoint_eq_self he h0 Real.pi
  have hB := (hR Real.pi).2.1 x hx
  rw [hfix] at hB
  have hg := gradient_rot hb he hR hx Real.pi
  rw [hfix] at hg
  have hB' := fixed_half hB.symm
  have hg' := fixed_half hg.symm
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have ht := hb.label.tangent x hx
  rw [hB', hg', real_inner_smul_left, real_inner_smul_right, hee, mul_one] at ht
  rcases mul_eq_zero.1 ht with h1 | h1
  · apply hb.equilibrium.nonzero x hx
    rw [hB', h1, zero_smul]
  · apply hb.label.regular x hx
    rw [hg', h1, zero_smul]

end Symmetry

section Chart

variable (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X) (he : ‖e‖ = 1)
  (hR : IsRotationSymmetry V ∅ B s I o e)
include hb hX he hR

/-- `T_v ∘ X_t = X_t(· + d)`: both have the constant coframe of `X_t`. -/
theorem rot_chart {t : ℝ} (ht : t ∈ I) (v : ℝ) :
    ∃ d : ℝ × ℝ, ∀ u, rotatePoint o e v (X t u) = X t (u + d) := by
  have hF := frameHyp_of_band hb
  have hXc := hX.chart t ht
  have hXd := chart_differentiable hXc
  have hYS : ∀ u, rotatePoint o e v (X t u) ∈ leaf V s t := fun u => by
    have h0 := chart_mem hXc u
    have hm := rot_mem hb hR h0.1 v
    exact ⟨hm.1, hm.2.trans h0.2⟩
  obtain ⟨d, hd⟩ : ∃ d, X t d = rotatePoint o e v (X t 0) := by
    have := hYS 0
    rw [← hXc.range_eq] at this
    exact this
  refine ⟨d, fun u => ?_⟩
  have hYd : Differentiable ℝ (fun u => rotatePoint o e v (X t u)) := fun u =>
    (hasFDerivAt_rotatePoint o e v (X t u)).differentiableAt.comp u (hXd u)
  have hZd : Differentiable ℝ (fun u => X t (u + d)) := fun u =>
    (hXd (u + d)).comp u (differentiableAt_id.add_const d)
  have hY : ∀ u w, fderiv ℝ (fun u => rotatePoint o e v (X t u)) u w =
      frameField B s (bval B (X t) w) (cval B s (X t) w) (rotatePoint o e v (X t u)) := by
    intro u w
    have := fderiv_comp u (hasFDerivAt_rotatePoint o e v (X t u)).differentiableAt (hXd u)
    rw [show (fun u => rotatePoint o e v (X t u)) = rotatePoint o e v ∘ X t from rfl, this,
      ContinuousLinearMap.comp_apply, fderiv_rotatePoint_apply, chart_fderiv_val hF hXc,
      frameField_rot hb he hR (chart_mem hXc u).1]
  have hZ : ∀ u w, fderiv ℝ (fun u => X t (u + d)) u w =
      frameField B s (bval B (X t) w) (cval B s (X t) w) (X t (u + d)) := by
    intro u w
    rw [fderiv_comp_add_right, chart_fderiv_val hF hXc]
  have heq := eq_of_frame hF (leaf_subset V s t) (hb.label.compact t ht)
    (fun w => (bval B (X t) w, cval B s (X t) w)) hYd hZd hY hZ hYS
    (fun u => chart_mem hXc _) (by simp only [zero_add]; exact hd.symm)
  exact congrFun heq u

/-- On each leaf the rotation field is one constant vector of the chart. -/
theorem rot_local {t : ℝ} (ht : t ∈ I) :
    ∃ κ : ℝ × ℝ, ∀ u, rotationField o e (X t u) = fderiv ℝ (X t) u κ := by
  have hF := frameHyp_of_band hb
  have hXc := hX.chart t ht
  have hL := levelMap_of_family hF hb.label.interval_open hX
  obtain ⟨U, hU, g, hg0, hg⟩ := hL.exists_local_inverse (q := (t, (0 : ℝ × ℝ))) ⟨ht, trivial⟩
  have hx0 : Function.uncurry X (t, 0) = X t 0 := rfl
  rw [hx0] at hU hg0
  have hcd0 : HasDerivAt (fun v => rotatePoint o e v (X t 0)) (rotationField o e (X t 0)) 0 := by
    have := hasDerivAt_rotatePoint he (o := o) (X t 0) 0
    rwa [rotatePoint_zero] at this
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), rotatePoint o e v (X t 0) ∈ U :=
    hcd0.continuousAt.preimage_mem_nhds (by rw [rotatePoint_zero]; exact hU)
  have hgd : DifferentiableAt ℝ g (X t 0) :=
    ((hg _ (mem_of_mem_nhds hU)).2.2).differentiableAt (by simp)
  have hl : HasFDerivAt g (fderiv ℝ g (X t 0)) (rotatePoint o e 0 (X t 0)) := by
    rw [rotatePoint_zero]; exact hgd.hasFDerivAt
  have hgc := hl.comp_hasDerivAt 0 hcd0
  have hδd := (hasFDerivAt_snd (p := g (rotatePoint o e 0 (X t 0)))).comp_hasDerivAt 0 hgc
  set δ : ℝ → ℝ × ℝ := fun v => (g (rotatePoint o e v (X t 0))).2 with hδ
  set κ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (fderiv ℝ g (X t 0) (rotationField o e (X t 0)))
    with hκ
  have hδ0 : δ 0 = 0 := by simp only [hδ, rotatePoint_zero, hg0]
  have hδX : ∀ᶠ v in 𝓝 (0 : ℝ), X t (δ v) = rotatePoint o e v (X t 0) := by
    filter_upwards [hev] with v hv
    obtain ⟨h1, h2, -⟩ := hg _ hv
    have hlev := hL.level _ h2
    rw [h1] at hlev
    have hsc : s (rotatePoint o e v (X t 0)) = t :=
      (rot_mem hb hR (chart_mem hXc 0).1 v).2.trans (chart_mem hXc 0).2
    have hq : g (rotatePoint o e v (X t 0)) = (t, δ v) := Prod.ext (hlev.symm.trans hsc) rfl
    have := h1
    rw [hq] at this
    exact this
  have hloc : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ u, rotatePoint o e v (X t u) = X t (u + δ v) := by
    filter_upwards [hδX] with v hv
    intro u
    obtain ⟨d, hd⟩ := rot_chart hb hX he hR ht v
    have h0 : X t d = X t (δ v) := by
      rw [hv]; have := hd 0; rw [zero_add] at this; exact this.symm
    rw [hd u, add_comm u d, chart_eq_add hXc h0 u, add_comm]
  refine ⟨κ, fun u => ?_⟩
  have h1 : HasDerivAt (fun v => rotatePoint o e v (X t u)) (rotationField o e (X t u)) 0 := by
    have := hasDerivAt_rotatePoint he (o := o) (X t u) 0
    rwa [rotatePoint_zero] at this
  have h2 : HasDerivAt (fun v => X t (u + δ v)) (fderiv ℝ (X t) u κ) 0 := by
    have hl' : HasDerivAt (fun v => u + δ v) κ 0 := hδd.const_add u
    have hX' : HasFDerivAt (X t) (fderiv ℝ (X t) u) (u + δ 0) := by
      rw [hδ0, add_zero]; exact (chart_differentiable hXc u).hasFDerivAt
    exact hX'.comp_hasDerivAt 0 hl'
  have h3 : (fun v => rotatePoint o e v (X t u)) =ᶠ[𝓝 0] fun v => X t (u + δ v) := by
    filter_upwards [hloc] with v hv
    exact hv u
  exact h1.unique (h2.congr_of_eventuallyEq h3)

end Chart

end QS.RotTrans
