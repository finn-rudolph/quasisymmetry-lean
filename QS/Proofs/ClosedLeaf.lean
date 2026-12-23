module

public import QS.Proofs.ClosedModes
public import QS.Proofs.ClosedData
import QS.Lib.Vector3
import QS.Lib.FrenetCross

/-! # The constants on a surface (step C1.4)

Let `C` be a compact connected level of a regular function `m` with
`B · ∇m = 0`, on which the current is tangent, so that `C` has Boozer
angles. Then `p` and `T` are constant on `C`. If a frame field `K = W_v`,
formed with `m` in place of the label, annihilates `F` on `C`, then it
annihilates every Fourier coefficient `c_n` on `C`. In a joint chart `K` and `Y` are constant
directions, so translation along `K` preserves `F` and commutes with the
flow, hence preserves the waveform.
-/

@[expose] public section

namespace QS.Analytic

open Set Filter Topology SmoothFlow OpenLine JointBoozer

variable {U Γ V : Set E3} {B : E3 → E3} {p s m T : E3 → ℝ} {φ : ℝ × E3 → E3}
    {X : ℝ × ℝ → E3} {t : ℝ} {x : E3}

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E}
    (hF : FrameHyp V B m) (hX : IsJointChart (leaf V m t) B m X)

include hX in
private theorem line_deriv {v k : ℝ × ℝ}
    (he : ∀ u, fderiv ℝ X u k = frameField B m v.1 v.2 (X u)) (u : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun a : ℝ => X (u + a • k))
      (frameField B m v.1 v.2 (X (u + r • k))) r := by
  have hd : HasDerivAt (fun a : ℝ => u + a • k) k r := by
    simpa using ((hasDerivAt_id' r).smul_const k).const_add u
  rw [← he]
  exact (chart_differentiable hX _).hasFDerivAt.comp_hasDerivAt r hd

include hX in
private theorem line_const_iff {v k : ℝ × ℝ}
    (he : ∀ u, fderiv ℝ X u k = frameField B m v.1 v.2 (X u))
    (hf : ∀ z ∈ leaf V m t, DifferentiableAt ℝ f z) :
    (∀ z ∈ leaf V m t, fderiv ℝ f z (frameField B m v.1 v.2 z) = 0) ↔
      ∀ u (r : ℝ), f (X (u + r • k)) = f (X u) := by
  have hd (u : ℝ × ℝ) (r : ℝ) := (hf _ (chart_mem hX _)).hasFDerivAt.comp_hasDerivAt r
    (line_deriv hX he u r)
  constructor
  · intro hz u r
    have H (a) := hd u a
    have H' (a) := (H a).deriv.trans (hz _ (chart_mem hX _))
    simpa using is_const_of_deriv_eq_zero (fun a => (H a).differentiableAt) H' r 0
  intro hc
  rw [← hX.range_eq]
  rintro _ ⟨u,rfl⟩
  have eq : f ∘ (fun r : ℝ => X (u + r • k)) = fun _ => f (X u) := funext (hc u)
  have H := hd u 0
  rw [eq] at H
  simpa using H.unique (hasDerivAt_const _ _)

include hF hX

/-- A function whose derivative vanishes on all frame fields of a surface
with a joint chart is constant on the surface. -/
theorem leaf_const (hf : ∀ z ∈ leaf V m t, DifferentiableAt ℝ f z)
    (hz : ∀ z ∈ leaf V m t, ∀ b c, fderiv ℝ f z (frameField B m b c z) = 0) :
    ∀ z ∈ leaf V m t, ∀ w ∈ leaf V m t, f z = f w := by
  obtain ⟨A,hA⟩ := chart_basis hF hX
  have hd (u) := (hf _ (chart_mem hX u)).comp u (chart_differentiable hX u)
  have he (u) : fderiv ℝ (f ∘ X) u = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_comp _ (hf _ (chart_mem hX u)) (chart_differentiable hX u),
      ContinuousLinearMap.comp_apply, hA, hz _ (chart_mem hX u), zero_apply]
  rw [← hX.range_eq]
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  exact is_const_of_fderiv_eq_zero hd he u v

/-- A function that is constant on a surface has zero derivative along its frame fields. -/
theorem leaf_zero (hf : ∀ z ∈ leaf V m t, DifferentiableAt ℝ f z)
    (hc : ∀ z ∈ leaf V m t, ∀ w ∈ leaf V m t, f z = f w) (b c : ℝ) :
    ∀ z ∈ leaf V m t, fderiv ℝ f z (frameField B m b c z) = 0 := by
  obtain ⟨A,hA⟩ := chart_basis hF hX
  exact (line_const_iff hX (k := A.symm (b,c)) (v := (b,c))
    (fun u => by rw [hA, A.apply_symm_apply]) hf).mpr
    (fun u r => hc _ (chart_mem hX _) _ (chart_mem hX _))

end Chart

/-- The period is constant on a surface with Boozer angles. -/
theorem Period.constant_leaf (hT : Period B U φ T) (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ B U) (sub : V ⊆ U) (hF : FrameHyp V B m)
    (hX : IsJointChart (leaf V m t) B m X) :
    ∀ z ∈ leaf V m t, ∀ w ∈ leaf V m t, T z = T w := by
  apply leaf_const hF hX (fun z hz => (hT.analytic z (sub hz.1)).differentiableAt)
  intro z hz b c
  rw [hT.deriv h ha (sub hz.1), fderiv_eq_inner_gradient, ← h.equilibrium.balance _ (sub hz.1),
    inner_cross_eq, cross_frameField (hF.nonzero _ hz.1) (hF.tangent _ hz.1),
    real_inner_smul_right, current_tangent hF hX _ hz, mul_zero, mul_zero]

/-- On a surface with a joint chart, a frame field that annihilates `F`
annihilates every `c_n`. -/
theorem Period.kill_chart (hT : Period B U φ T) (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ B U) (sub : V ⊆ U) (hF : FrameHyp V B m)
    (hX : IsJointChart (leaf V m t) B m X) (v : ℝ × ℝ)
    (hv : ∀ x ∈ leaf V m t, slope B m v x = 0) (n : ℤ) :
    ∀ x ∈ leaf V m t, fderiv ℝ (mode B φ T n) x (frameField B m v.1 v.2 x) = 0 := by
  obtain ⟨A,hA⟩ := chart_basis hF hX
  have hdir (w u : ℝ × ℝ) : fderiv ℝ X u (A.symm w) = frameField B m w.1 w.2 (X u) := by
    rw [hA, A.apply_symm_apply]
  have hf (u : ℝ × ℝ) (r : ℝ) : φ (r,X u) = X (u + r • A.symm (1,0)) := by
    refine hT.flow.unique (sub (chart_mem hX _).1) (γ := fun a => X (u + a • A.symm (1,0)))
      (fun a => sub (chart_mem hX _).1) (fun a => ?_) (by simp) r
    rw [Y_eq_frame B m]
    exact line_deriv hX (hdir (1,0)) u a
  have hc := (line_const_iff hX (hdir v) (f := F B)
    (fun z hz => (F_analytic ha z (sub hz.1)).differentiableAt)).mp hv
  apply (line_const_iff hX (hdir v)
    (fun z hz => (hT.mode_analytic ha n z (sub hz.1)).differentiableAt)).mpr
  intro u r
  have he := hT.constant_leaf h ha sub hF hX _ (chart_mem hX (u + r • A.symm v))
    _ (chart_mem hX u)
  have hw (a : ℝ) : waveform B φ T (a,X (u + r • A.symm v)) = waveform B φ T (a,X u) := by
    simp only [waveform, he, hf, add_right_comm u (r • A.symm v), hc]
  exact congrArg (fun f => UnitFourier.coeff f n) (funext hw)

/-- Step C1.4. On a compact connected level of `m` with tangent current, a
frame field `W_v` for `m` that annihilates `F` annihilates every `c_n`. -/
theorem Period.kill (hT : Period B U φ T) (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ B U) (sub : V ⊆ U) (hF : FrameHyp V B m)
    (hc : IsCompact (leaf V m t)) (hn : IsConnected (leaf V m t))
    (hj : ∀ z ∈ leaf V m t, inner ℝ (curl B z) (gradient m z) = 0)
    (v : ℝ × ℝ) (hv : ∀ x ∈ leaf V m t, slope B m v x = 0) (n : ℤ) :
    ∀ x ∈ leaf V m t, fderiv ℝ (mode B φ T n) x (frameField B m v.1 v.2 x) = 0 := by
  obtain ⟨X,hX⟩ := exists_jointChart_of_current hF
    (fun z hz => h.equilibrium.solenoidal _ (sub hz.1)) hj hc hn
  exact hT.kill_chart h ha sub hF hX v hv n

end QS.Analytic
