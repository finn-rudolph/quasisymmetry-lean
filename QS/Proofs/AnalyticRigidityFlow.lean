module

public import QS.Proofs.JointBoozerFlow
import QS.Lib.SmoothFlowBand
import QS.Lib.RadialFrame
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-! # The frame integrates to a map of the plane (step A7)

On a compact level on which the frame fields commute, fix a point `x` and
let `Y(u)` be the value at time one of the trajectory of `W_u` from `x`.
Then `DY(u) v = W_v(Y u)` for all `u, v`: `Y` is a frame map. Rescaling time
gives this identity for `v = u`. The commutation of the frame and
uniqueness for a linear equation give it in all directions
(`fderiv_of_radial`).
-/

@[expose] public section

namespace QS.Analytic

open JointBoozer SmoothFlow Set
open scoped ContDiff Topology

/-- A frame map of a surface `S`: a map of the plane into `S` whose derivative
in the direction `v` is the frame field `W_v`. It pulls the two Boozer
forms back to `du₁` and `du₂`. -/
structure IsFrameMap (S : Set E3) (B : E3 → E3) (s : E3 → ℝ) (Y : ℝ × ℝ → E3) : Prop where
  smooth : ContDiff ℝ 1 Y
  mem : ∀ u, Y u ∈ S
  deriv : ∀ u v, fderiv ℝ Y u v = frameField B s v.1 v.2 (Y u)

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {x : E3}

/-- The label has zero derivative along a frame trajectory. -/
private theorem solution_mem (hF : FrameHyp V B s) (hx : x ∈ leaf V s t)
    {u : ℝ × ℝ} {γ : ℝ → E3} {T : ℝ} (h0 : γ 0 = x)
    (hγ : IsSolIcc (frameField B s u.1 u.2) V T γ) :
    ∀ r ∈ Icc 0 T, γ r ∈ leaf V s t := by
  have hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt (s ∘ γ) 0 (Icc 0 T) r := by
    intro r hr
    obtain ⟨hd, hm⟩ := hγ r hr
    have H := ((hF.contDiffAt_label hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt r hd
    have hz := inner_gradient_frameField (hF.tangent _ hm) u.1 u.2
    rw [gradient, InnerProductSpace.toDual_symm_apply] at hz
    rw [hz] at H
    exact H
  intro r hr
  refine ⟨(hγ r hr).2, ?_⟩
  rcases eq_or_lt_of_le (hr.1.trans hr.2) with e | e
  · have : r = 0 := le_antisymm (hr.2.trans e.ge) hr.1
    rw [this, h0]
    exact hx.2
  have h := constant_of_derivWithin_zero
    (fun z hz => (hd z hz).differentiableWithinAt)
    (fun z hz => (hd z (Ico_subset_Icc_self hz)).derivWithin
      (uniqueDiffOn_Icc e _ (Ico_subset_Icc_self hz))) r hr
  simpa only [Function.comp_apply, h0, hx.2] using h

/-- A trajectory of a frame field from a point of a compact level exists up
to time two: it stays on the level, and solutions on a compact set extend
by a uniform time step. Two time units leave room to differentiate at one. -/
private theorem solution (hF : FrameHyp V B s) (hc : IsCompact (leaf V s t))
    (hx : x ∈ leaf V s t) (u : ℝ × ℝ) :
    ∃ γ, γ 0 = x ∧ IsSolIcc (frameField B s u.1 u.2) V 2 γ := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local hF.isOpen
    (fun _ hy => hF.contDiffAt_frameField hy u.1 u.2) hc (leaf_subset V s t)
  have key : ∀ n : ℕ, ∃ γ, γ 0 = x ∧ IsSolIcc (frameField B s u.1 u.2) V (n * ε) γ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨γ, h0, hγ⟩ := hloc x hx
      exact ⟨γ, h0, hγ.mono (by simpa using hε.le)⟩
    | succ n ih =>
      obtain ⟨γ, h0, hγ⟩ := ih
      have hn : 0 ≤ (n : ℝ) * ε := by positivity
      have hm := solution_mem hF hx (u := u) h0 hγ _ ⟨hn, le_rfl⟩
      obtain ⟨ψ, hp, hψ⟩ := hloc _ hm
      rw [Nat.cast_succ, add_mul, one_mul]
      refine ⟨_, ?_, hγ.concat (le_add_of_nonneg_right hε.le) (hψ.mono (by linarith)) hp⟩
      simp [hn, h0]
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / ε)
  obtain ⟨γ, h0, hγ⟩ := key n
  exact ⟨γ, h0, hγ.mono ((div_le_iff₀ hε).mp hn)⟩

/-- The frame field is homogeneous in its Boozer values. -/
theorem frame_smul (B : E3 → E3) (s : E3 → ℝ) (u : ℝ × ℝ) (r : ℝ) (x : E3) :
    frameField B s (r • u).1 (r • u).2 x = r • frameField B s u.1 u.2 x := by
  simp only [frameField, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, ← smul_add]
  rw [smul_comm]

/-- Regard the two frame values as constant components of the state vector. -/
private theorem smooth_endpoint (hF : FrameHyp V B s)
    (γ : ℝ × ℝ → ℝ → E3) (h0 : ∀ u, γ u 0 = x)
    (hγ : ∀ u, IsSolIcc (frameField B s u.1 u.2) V 2 (γ u)) :
    ContDiff ℝ ∞ (fun u => γ u 1) := by
  let Ω := (univ : Set (ℝ × ℝ)) ×ˢ V
  -- The initial condition (u, x) records both the frame values and the base point.
  have sol (u : ℝ × ℝ) : IsSolIcc (frameVec B s) Ω 1 (fun r => (u, γ u r)) := by
    intro r hr
    obtain ⟨hd, hm⟩ := (hγ u).mono (show (1 : ℝ) ≤ 2 by norm_num) r hr
    exact ⟨(hasDerivWithinAt_const _ _ u).prodMk hd, trivial, hm⟩
  let Φ := timeMap (frameVec B s) Ω 1
  have he (u) : γ u 1 = (Φ (u, x)).2 := by
    unfold Φ
    rw [timeMap_eq (Ω := Ω) (W := frameVec B s) (fun _ h => hF.contDiffAt_frameVec h.2) (sol u) zero_le_one
      (show (u, γ u 0) = (u, x) by rw [h0])]
  simp_rw [he]
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  have hd : ContDiffAt ℝ ∞ Φ (u, x) :=
    contDiffAt_timeMap (isOpen_univ.prod hF.isOpen) hF.contDiffOn_frameVec
      (T := fun _ => 1) contDiffAt_const (Filter.Eventually.of_forall fun _ => zero_le_one)
      (sol u) (show (u, γ u 0) = (u, x) by rw [h0])
  exact (hd.comp u (contDiffAt_id.prodMk contDiffAt_const)).snd

/-- The parameter r • u at time one gives the trajectory for u at time r. -/
private theorem radial (hF : FrameHyp V B s)
    (γ : ℝ × ℝ → ℝ → E3) (h0 : ∀ u, γ u 0 = x)
    (hγ : ∀ u, IsSolIcc (frameField B s u.1 u.2) V 2 (γ u))
    (hY : ContDiff ℝ ∞ (fun u => γ u 1)) (u : ℝ × ℝ) :
    fderiv ℝ (fun u => γ u 1) u u = frameField B s u.1 u.2 (γ u 1) := by
  have he : (fun r : ℝ => γ (r • u) 1) =ᶠ[𝓝 1] γ u := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 2 by norm_num)] with r hr
    have sol : IsSolIcc (frameField B s (r • u).1 (r • u).2) V 1
        (fun a => γ u (a * r)) := by
      have hm : MapsTo (fun a => a * r) (Icc 0 1) (Icc 0 2) := fun a ha =>
        ⟨mul_nonneg ha.1 hr.1, (mul_le_of_le_one_left hr.1 ha.2).trans hr.2⟩
      intro a ha
      obtain ⟨hd, hmem⟩ := hγ u _ (hm ha)
      refine ⟨?_, hmem⟩
      rw [frame_smul]
      simpa only [one_mul, Function.comp_def] using
        hd.scomp a ((hasDerivAt_id' a).mul_const r).hasDerivWithinAt hm
    have eq := ((hγ (r • u)).mono (by norm_num : (1 : ℝ) ≤ 2)).unique
      (fun _ hy => hF.contDiffAt_frameField hy _ _) sol (by simp [h0])
    simpa using eq (right_mem_Icc.mpr zero_le_one)
  have hl : HasDerivAt (fun r : ℝ => r • u) u 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const u
  have hd := (hY.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1 hl
  have hd' := (hγ u 1 (by constructor <;> norm_num)).1.hasDerivAt
    (Icc_mem_nhds (by norm_num) (by norm_num))
  simpa only [one_smul] using (hd.congr_of_eventuallyEq he.symm).unique hd'

/-- The frame field is additive in its Boozer values. -/
theorem frame_add (B : E3 → E3) (s : E3 → ℝ) (u v : ℝ × ℝ) (x : E3) :
    frameField B s (u + v).1 (u + v).2 x =
      frameField B s u.1 u.2 x + frameField B s v.1 v.2 x := by
  simp only [frameField, Prod.fst_add, Prod.snd_add, add_smul, smul_add]
  abel

/-- Step A7. If the frame fields commute along a compact level, there is a
frame map through each of its points. -/
theorem exists_frameMap_on (hF : FrameHyp V B s)
    (hcomm : ∀ x ∈ leaf V s t, ∀ v w : ℝ × ℝ,
      fderiv ℝ (frameField B s v.1 v.2) x (frameField B s w.1 w.2 x) =
      fderiv ℝ (frameField B s w.1 w.2) x (frameField B s v.1 v.2 x))
    (hc : IsCompact (leaf V s t)) (hx : x ∈ leaf V s t) :
    ∃ Y, IsFrameMap (leaf V s t) B s Y ∧ Y 0 = x := by
  choose γ h0 hγ using solution hF hc hx
  let Y (u : ℝ × ℝ) := γ u 1
  let W (u : ℝ × ℝ) := frameField B s u.1 u.2
  have hY := smooth_endpoint hF γ h0 hγ
  have hm (u) : Y u ∈ leaf V s t := solution_mem hF hx (u := u) (h0 u) (hγ u) 1
    (by constructor <;> norm_num)
  have hr := radial hF γ h0 hγ hY
  refine ⟨Y, ⟨hY.of_le (by simp), hm, ?_⟩, ?_⟩
  · exact fderiv_of_radial (W := W) hY
      (fun u q => hF.contDiffAt_frameField (hm q).1 _ _)
      (fun u v r y => by dsimp only [W]; rw [frame_add, frame_smul])
      (fun u r => funext (frame_smul B s u r))
      (fun q => hcomm _ (hm q)) hr
  · have hs : IsSolIcc (W 0) V 2 (fun _ => x) := by
      intro r _
      exact ⟨by simp only [W, Prod.fst_zero, Prod.snd_zero, frameField_zero]
                exact hasDerivWithinAt_const _ _ _, hx.1⟩
    exact (hγ 0).unique (fun _ hy => hF.contDiffAt_frameField hy _ _) hs (h0 0)
      (show (1 : ℝ) ∈ Icc 0 2 by constructor <;> norm_num)

/-- Step A7 with commutation on the whole regular region. -/
theorem exists_frameMap (hF : FrameHyp V B s)
    (hcomm : ∀ x ∈ V, ∀ v w : ℝ × ℝ, fderiv ℝ (frameField B s v.1 v.2) x (frameField B s w.1 w.2 x) =
      fderiv ℝ (frameField B s w.1 w.2) x (frameField B s v.1 v.2 x))
    (hc : IsCompact (leaf V s t)) (hx : x ∈ leaf V s t) :
    ∃ Y, IsFrameMap (leaf V s t) B s Y ∧ Y 0 = x :=
  exists_frameMap_on hF (fun z hz => hcomm z hz.1) hc hx

end QS.Analytic
