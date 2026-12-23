module

public import QS.Proofs.ZeroMomentExampleBalance
public import QS.Defs.CoreAction
public import QS.Defs.NormalJets
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.FillingExampleResonant
import QS.Proofs.FillingExampleGeometry
import QS.Proofs.RotationExampleAction
import QS.Proofs.RotationExampleOrbit
import QS.Proofs.RotationExampleFillings
import QS.Proofs.CoreExampleSolid
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Filling, core data and signature of the signed witness of `ZeroHessianMoments` from a signed
label (`IsSignedLabel`), a small solid (`SignedSolid`) and its leaf charts (`SignedCharts`).

The assembly follows `Axi.hasRankOneFilling_of` with the label `v` instead of the
primitive: the primitive is `Ψ = ε v²`, so the speed profile is `a(t) = 2 ε t`, `A = 1`. The
rotation and the core data come from `isRegularAngularAction_rot` and
`hasCoreData_rot_W`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample RotationExample CoreExample Real
open scoped ContDiff

namespace IsSignedLabel

variable {W₀ : Set E3} {v : E3 → ℝ} (h : IsSignedLabel W₀ v)
include h

theorem gradient_on_Γ {x : E3} (hx : x ∈ Γ) : gradient v x = 0 := by
  simp [gradient, h.critical x hx]

/-- The primitive Hessian vanishes on `Γ`. -/
theorem primitiveHessian_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) :
    primitiveHessian (prim ε v) x = 0 := by
  have hxW := h.axis hx
  have hWn := h.isOpen.mem_nhds hxW
  have hgs : ContDiffOn ℝ ∞ (gradient v) W₀ := h.gradient_smooth
  have hg : HasFDerivAt (gradient v) (fderiv ℝ (gradient v) x) x :=
    ((hgs.contDiffAt hWn).differentiableAt (by simp)).hasFDerivAt
  have hv := (h.differentiableAt hxW).hasFDerivAt
  have hall : HasFDerivAt (fun y => (2 * ε * v y) • gradient v y) _ x :=
    (hv.const_mul (2 * ε)).smul hg
  have heq : gradient (prim ε v) =ᶠ[nhds x] fun y => (2 * ε * v y) • gradient v y :=
    Filter.eventually_of_mem hWn fun y hy => h.gradient_prim ε hy
  unfold primitiveHessian
  rw [heq.fderiv_eq, hall.fderiv, h.value x hx, h.gradient_on_Γ hx, h.critical x hx]
  ext w
  simp

theorem primitiveRank_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) : primitiveRank (prim ε v) x = 0 := by
  unfold primitiveRank
  rw [h.primitiveHessian_on_Γ ε hx]
  simp

/-- Rank zero with sign `ε`. -/
theorem hasPrimitiveSignature {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    HasPrimitiveSignature Γ (cross north) (prim ε v) 0 ε where
  cases := Or.inl rfl
  sign := hε
  rank := fun x hx => h.primitiveRank_on_Γ ε hx
  symmetric := fun x hx u w => by simp [h.primitiveHessian_on_Γ ε hx]
  tangent := fun x hx => by simp [h.primitiveHessian_on_Γ ε hx]
  semidefinite := fun x hx w => by simp [h.primitiveHessian_on_Γ ε hx]
  definite := fun h2 => absurd h2 (by norm_num)

/-! ### Field identities off the core -/

theorem tangent (ε : ℝ) {x : E3} (hx : x ∈ W₀) :
    inner ℝ (rankOneField (prim ε v) x) (gradient v x) = 0 := by
  rw [h.field_eq ε hx, inner_smul_left, inner_add_left, cross_smul_right', inner_smul_left,
    inner_cross_self_right, h.inner_cross_north_gradient hx]
  simp

theorem gradient_eq_cross (ε : ℝ) {x : E3} (hx : x ∈ W₀) :
    gradient (prim ε v) x = cross (rankOneField (prim ε v) x) (cross north x) := by
  rw [cross_swap, h.cross_north_field ε hx, neg_neg, h.gradient_prim ε hx]

theorem actionPrimitive (ε : ℝ) :
    IsActionPrimitive W₀ (rankOneField (prim ε v)) (cross north) (prim ε v) where
  smooth := h.prim_smooth ε
  gradient_eq := fun x hx => h.gradient_eq_cross ε hx

theorem decomposition (ε : ℝ) {x : E3} (hx : x ∈ W₀) :
    strengthSq (rankOneField (prim ε v)) x • cross north x =
      (1 : ℝ) • rankOneField (prim ε v) x +
        (2 * ε * v x) • cross (gradient v x) (rankOneField (prim ε v) x) := by
  have h1 : cross (gradient (prim ε v) x) (rankOneField (prim ε v) x) =
      strengthSq (rankOneField (prim ε v)) x • cross north x - rankOneField (prim ε v) x := by
    rw [h.gradient_eq_cross ε hx, cross_cross_eq_left, real_inner_self_eq_norm_sq,
      real_inner_comm, h.pairing ε hx, one_smul]
    rfl
  rw [h.gradient_prim ε hx, cross_smul_left'] at h1
  rw [h1, one_smul]
  abel

omit h in
theorem hasRadialPrimitive (ε : ℝ) (V : Set E3) (I : Set ℝ) :
    HasRadialPrimitive V v I (prim ε v) (fun t => 2 * ε * t) := by
  refine ⟨fun t => ε * t ^ 2, (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn,
    fun t _ => ?_, fun x _ => rfl⟩
  have := (hasDerivAt_pow 2 t).const_mul ε
  convert this using 1
  norm_num; ring

/-! ### The filling and the core data -/

variable {W : Set E3} {b : ℝ}

omit h in
theorem sdiff_rot_mem (hg : SignedSolid v W b) (θ : ℝ) {x : E3} (hx : x ∈ W \ Γ) :
    rotatePoint 0 north θ x ∈ W \ Γ :=
  ⟨hg.rot_mem θ x hx.1, fun hc => hx.2 ((mem_Γ_rot_iff θ x).1 hc)⟩

theorem regularLabel (hW : W ⊆ W₀) (hg : SignedSolid v W b) (ε p₀ : ℝ) :
    IsRegularLabel (W \ Γ) (rankOneField (prim ε v)) (pres p₀ v) v (Set.Ioo 0 b) where
  isOpen := hg.isOpen.sdiff isClosed_Γ
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨b / 2, by linarith [hg.pos], by linarith [hg.pos]⟩
  image_eq := hg.image_eq
  smooth := h.smooth.mono fun x hx => hW hx.1
  regular := hg.regular
  tangent := fun x hx => h.tangent ε (hW hx.1)
  compact := hg.compact
  connected := hg.connected
  pressure := fun t _ x hx y hy => by
    show p₀ - 32 * v x ^ 3 / 3 = p₀ - 32 * v y ^ 3 / 3
    rw [hx.2, hy.2]

theorem extendedAction (hW : W ⊆ W₀) (hg : SignedSolid v W b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (p₀ : ℝ) (hch : SignedCharts v W b ε) :
    IsExtendedAngularAction W Γ (rankOneField (prim ε v)) v (Set.Ioo 0 b)
      (rotatePoint 0 north) (cross north) (prim ε v) (fun _ => 1) (fun t => 2 * ε * t) := by
  have hV : IsOpen (W \ Γ) := hg.isOpen.sdiff isClosed_Γ
  have heq := h.isEquilibrium hε p₀ hV fun x hx => hW hx.1
  have hreg : IsRegularAngularAction (W \ Γ) (rankOneField (prim ε v)) v (Set.Ioo 0 b)
      (rotatePoint 0 north) (cross north) (prim ε v) (fun _ => 1) (fun t => 2 * ε * t) :=
    isRegularAngularAction_rot (p := pres p₀ v) ⟨heq, h.regularLabel hW hg ε p₀⟩
      (fun θ x hx => sdiff_rot_mem hg θ hx) (fun x hx => h.q_ne (hW hx.1))
      (fun x hx θ => h.field_rot ε (hW hx.1) θ) (fun x hx θ => h.rot θ x (hW hx.1)) hch
      contDiffOn_const (contDiffOn_const.mul contDiffOn_id) (fun _ _ => Or.inl one_ne_zero)
      (actionPrimitive_mono (h.actionPrimitive ε) fun x hx => hW hx.1)
      (hasRadialPrimitive (v := v) ε _ _)
      (fun x hx => by
        show inner ℝ (rankOneField (prim ε v) x) (cross north x) = 1
        exact h.pairing ε (hW hx.1))
      (fun x hx => h.gradient_prim ε (hW hx.1))
      (fun x hx => h.decomposition ε (hW hx.1))
  exact {
    regular := hreg
    action := isFreeCircleAction_rot (fun θ x hx => hg.rot_mem θ x hx)
      (fun x hx => h.q_ne (hW hx))
    primitive := actionPrimitive_mono (h.actionPrimitive ε) hW }

theorem isAngularFilling (hW : W ⊆ W₀) (hg : SignedSolid v W b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (p₀ : ℝ) (hch : SignedCharts v W b ε) :
    IsAngularFilling W Γ (rankOneField (prim ε v)) (pres p₀ v) v (Set.Ioo 0 b) where
  solid := hg.solid
  equilibrium := h.isEquilibrium hε p₀ hg.isOpen hW
  axis := isMagneticAxis_W hg.axis fun x hx => h.field_on_Γ ε hx
  label := h.regularLabel hW hg ε p₀
  enclosed := hg.enclosed
  shrinking := hg.shrinking
  angular := fun t ht => by
    obtain ⟨X, M, N, c, -, hX, -, -⟩ := hch t ht
    exact ⟨X, M, N, c, hX⟩

theorem pres_on_Γ (p₀ : ℝ) {x : E3} (hx : x ∈ Γ) : pres p₀ v x = p₀ := by
  simp [pres, h.value x hx]

theorem fderiv_pres_on_Γ (p₀ : ℝ) {x : E3} (hx : x ∈ Γ) : fderiv ℝ (pres p₀ v) x = 0 := by
  apply fderiv_eq_zero_of_gradient
  rw [h.gradient_pres p₀ (h.axis hx), h.gradient_on_Γ hx, smul_zero, neg_zero]

theorem hasCoreData (hW : W ⊆ W₀) (hg : SignedSolid v W b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (p₀ : ℝ) (hch : SignedCharts v W b ε) :
    HasCoreData W Γ (rankOneField (prim ε v)) (pres p₀ v) v (Set.Ioo 0 b)
      (rotatePoint 0 north) (cross north) (prim ε v) (fun _ => 1) (fun t => 2 * ε * t) 1 1 0 :=
  hasCoreData_rot_W hg.axis (h.extendedAction hW hg hε p₀ hch)
    (h.isEquilibrium hε p₀ hg.isOpen hW) (fun x hx θ => h.field_rot ε (hW hx) θ)
    (fun x hx => h.field_on_Γ ε hx) p₀ (fun x hx => h.pres_on_Γ p₀ hx)
    (fun x hx => h.fderiv_pres_on_Γ p₀ hx) (fun x hx => h.prim_on_Γ ε hx)
    (fun x hx => h.gradient_prim_on_Γ ε hx)

end IsSignedLabel

end QS.ZeroMomentExample
