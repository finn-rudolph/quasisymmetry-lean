module

public import QS.Defs.CoreAction
public import QS.Defs.CoreRotation
public import QS.Defs.NormalJets
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.PropagateFlow
import QS.Proofs.PropagateFlat
import QS.Proofs.AngularAssemblyAxis
import QS.Proofs.CoreVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Transport of the binormal test around the core.

The value `e · H_x e` is shown to be the same at all core points.

Only `⟨∇Ψ, K⟩ = 0` (from `∇Ψ = B × K`), `dΨ = 0` on `Γ`, and `K = R`, `DK = DR` on `Γ` (orders
0 and 1 of the flat agreement) are used; neither `[K, B] = 0` nor `V` enters. With `P = dΨ`,
`Q = d²Ψ`, `T = d³Ψ`: differentiating `P(K) = 0` twice along `e` at a core point `z` gives
`T_z(e, e, R z) = 0`, since `P_z = 0` and `DK_z e = e × e = 0`. By the symmetry of `T_z`, the
derivative of `v ↦ Q_{ρ_v x}(e, e)` along the rotation orbit is `T_z(R z, e, e) = 0`. The
rotation orbit of a core point is the whole core (by `CoreActionExtension`, the flow of `K` on
`Γ` is the rotation there). -/

public section

namespace QS.CoreTrace

open Set Filter Topology
open scoped ContDiff
open QS.CoreVariation

section Calculus

variable {Ψ : E3 → ℝ} {V : Set E3}

/-- `⟨H_y a, b⟩ = d²Ψ_y(a, b)`. -/
theorem inner_primitiveHessian_eq {y : E3} (hf : ContDiffAt ℝ ∞ Ψ y) (a b : E3) :
    inner ℝ (primitiveHessian Ψ y a) b = fderiv ℝ (fderiv ℝ Ψ) y a b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (gradient Ψ) y := by
    have : gradient Ψ = fun z => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ Ψ z) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt.comp y hd
  have h1 : HasFDerivAt (fun z => inner ℝ (gradient Ψ z) b)
      ((innerSL ℝ b).comp (fderiv ℝ (gradient Ψ) y)) y := by
    have := (innerSL ℝ b).hasFDerivAt.comp y hg.hasFDerivAt
    convert this using 1
    funext z; simp
  have h2 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  have h3 : (fun z => inner ℝ (gradient Ψ z) b) = fun z => fderiv ℝ Ψ z b := by
    funext z; rw [fderiv_eq_inner_gradient]
  rw [h3] at h1
  have := congrArg (fun T => T a) (h1.unique h2)
  rw [primitiveHessian, real_inner_comm]
  simpa using this

/-- Derivative of `y ↦ Q y b c` for a differentiable `Q` with values in bilinear forms. -/
theorem hasFDerivAt_apply₂ {Q : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {T : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ}
    {z : E3} (hQ : HasFDerivAt Q T z) (b c : E3) :
    HasFDerivAt (fun y => Q y b c) (((T.flip b).flip c)) z := by
  have h1 := hQ.clm_apply (hasFDerivAt_const b z)
  have h2 := h1.clm_apply (hasFDerivAt_const c z)
  convert h2 using 1
  ext w
  simp

/-- A derivative of a function vanishing near the point is zero. -/
theorem hasFDerivAt_eq_zero_of_eventually {f : E3 → ℝ} {f' : E3 →L[ℝ] ℝ} {z : E3}
    (hf : HasFDerivAt f f' z) (hev : f =ᶠ[𝓝 z] fun _ => (0 : ℝ)) : f' = 0 :=
  hf.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev)

end Calculus

/-- Order one of flat agreement: `DK = DR` on the core. -/
theorem fderiv_eq_of_matches {Γ : Set E3} {K : E3 → E3} {o e : E3}
    (h : MatchesRotationToAllOrders Γ K o e) {x : E3} (hx : x ∈ Γ)
    (hK : DifferentiableAt ℝ K x) : fderiv ℝ K x = fderiv ℝ (rotationField o e) x := by
  have h1 := congrArg norm (h x hx 1)
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, norm_zero, norm_eq_zero,
    fderiv_sub hK (differentiableAt_rot o e x), sub_eq_zero] at h1
  exact h1

/-- Order zero of flat agreement: `K = R` on the core. -/
theorem eq_of_matches {Γ : Set E3} {K : E3 → E3} {o e : E3}
    (h : MatchesRotationToAllOrders Γ K o e) {x : E3} (hx : x ∈ Γ) :
    K x = rotationField o e x := by
  have h0 := congrArg norm (h x hx 0)
  rw [norm_iteratedFDeriv_zero, norm_zero, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h0
  exact h0

/-- The binormal entry `e · H_x e` of the primitive Hessian is the same at every core point. -/
theorem entry_eq {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (hcirc : IsAxisCircle Γ o e r) (hmatch : MatchesRotationToAllOrders Γ K o e)
    {x y : E3} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    inner ℝ e (primitiveHessian Ψ y e) = inner ℝ e (primitiveHessian Ψ x e) := by
  have hUo : IsOpen U := hF.equilibrium.isOpen
  have hΓU : Γ ⊆ U := hF.axis.1
  have hΨ : ContDiffOn ℝ ∞ Ψ U := hC.extended.primitive.smooth
  have hKs : ContDiffOn ℝ ∞ K U := hC.extended.action.generator_smooth
  set P : E3 → E3 →L[ℝ] ℝ := fderiv ℝ Ψ with hPdef
  set Q : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fderiv ℝ P with hQdef
  set T := fderiv ℝ Q with hTdef
  have hPs : ContDiffOn ℝ ∞ P U := hΨ.fderiv_of_isOpen hUo (by simp)
  have hQs : ContDiffOn ℝ ∞ Q U := hPs.fderiv_of_isOpen hUo (by simp)
  have hDKs : ContDiffOn ℝ ∞ (fderiv ℝ K) U := hKs.fderiv_of_isOpen hUo (by simp)
  have atU : ∀ {f : E3 → ℝ}, ContDiffOn ℝ ∞ f U → ∀ {z}, z ∈ U → ContDiffAt ℝ ∞ f z :=
    fun hf _ hz => hf.contDiffAt (hUo.mem_nhds hz)
  have dP : ∀ {z}, z ∈ U → HasFDerivAt P (Q z) z := fun hz =>
    ((hPs.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have dQ : ∀ {z}, z ∈ U → HasFDerivAt Q (T z) z := fun hz =>
    ((hQs.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have dK : ∀ {z}, z ∈ U → HasFDerivAt K (fderiv ℝ K z) z := fun hz =>
    ((hKs.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have dDK : ∀ {z}, z ∈ U → HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) z) z := fun hz =>
    ((hDKs.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  -- `P(K) = 0` on `U`.
  have hPK : ∀ z ∈ U, P z (K z) = 0 := fun z hz => by
    rw [hPdef, fderiv_eq_inner_gradient, hC.extended.primitive.gradient_eq z hz,
      inner_cross_self_right]
  -- Its derivative along `e`: `Q z e (K z) + P z (DK z e) = 0` on `U`.
  have hφ : ∀ z ∈ U, Q z e (K z) + P z (fderiv ℝ K z e) = 0 := fun z hz => by
    have h1 := (dP hz).clm_apply (dK hz)
    have hev : (fun y => P y (K y)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun y hy => hPK y hy
    have h2 := congrArg (fun L : E3 →L[ℝ] ℝ => L e) (hasFDerivAt_eq_zero_of_eventually h1 hev)
    simp only [add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.flip_apply, zero_apply] at h2
    linarith
  -- At a core point: `T z e e (R z) = 0`.
  have hTz : ∀ z ∈ Γ, T z e e (rotationField o e z) = 0 := fun z hz => by
    have hzU := hΓU hz
    have hc : HasFDerivAt (fun y => Q y e) ((T z).flip e) z := by
      have := (dQ hzU).clm_apply (hasFDerivAt_const e z)
      convert this using 1
      ext w
      simp
    have h1 := hc.clm_apply (dK hzU)
    have hu : HasFDerivAt (fun y => fderiv ℝ K y e) ((fderiv ℝ (fderiv ℝ K) z).flip e) z := by
      have := (dDK hzU).clm_apply (hasFDerivAt_const e z)
      convert this using 1; ext w; simp
    have h2 := (dP hzU).clm_apply hu
    have h3 := h1.add h2
    have hev : (fun y => Q y e (K y) + P y (fderiv ℝ K y e)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hzU) fun y hy => hφ y hy
    have h4 := congrArg (fun L : E3 →L[ℝ] ℝ => L e) (hasFDerivAt_eq_zero_of_eventually h3 hev)
    have hDK : fderiv ℝ K z e = 0 := by
      rw [fderiv_eq_of_matches hmatch hz (dK hzU).differentiableAt, fderiv_rot_apply,
        cross_self_eq_zero]
    have hP0 : P z = 0 := hC.critical z hz
    simp only [zero_apply,
      add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.flip_apply, hDK, map_zero, hP0, zero_add, add_zero] at h4
    rw [← eq_of_matches hmatch hz]
    exact h4
  -- Symmetry of the third derivative.
  have symQ : ∀ y ∈ U, ∀ a b : E3, Q y a b = Q y b a := fun y hy a b =>
    (atU hΨ hy).isSymmSndFDerivAt (by simp) a b
  have symT1 : ∀ z ∈ U, ∀ a b : E3, T z a b = T z b a := fun z hz a b =>
    (hPs.contDiffAt (hUo.mem_nhds hz)).isSymmSndFDerivAt (by simp) a b
  have symT2 : ∀ z ∈ U, ∀ a b c : E3, T z a b c = T z a c b := fun z hz a b c => by
    have h1 := hasFDerivAt_apply₂ (dQ hz) b c
    have h2 := hasFDerivAt_apply₂ (dQ hz) c b
    have hev : (fun y => Q y b c) =ᶠ[𝓝 z] fun y => Q y c b :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun y hy => symQ y hy b c
    have h3 := h1.unique (h2.congr_of_eventuallyEq hev)
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L a) h3
    simpa using this
  -- The core is the rotation orbit of `x`.
  have he : ‖e‖ = 1 := hcirc.1
  have hKΓ : Set.EqOn K (rotationField o e) Γ := fun z hz => eq_of_matches hmatch hz
  have memΓ : ∀ z ∈ Γ, ∀ w, Φ w z ∈ Γ := fun z hz w => hC.orbit z hz ▸ ⟨w, rfl⟩
  have flow := AngularAssembly.flow_eq_rotatePoint_on he
    (fun z hz => hC.extended.action.velocity z (hΓU hz))
    (fun z hz => hC.extended.action.zero z (hΓU hz)) memΓ hKΓ
  obtain ⟨v, hv⟩ : y ∈ Set.range (fun w => Φ w x) := by rw [hC.orbit x hx]; exact hy
  have hγΓ : ∀ w, rotatePoint o e w x ∈ Γ := fun w => flow x hx w ▸ memΓ x hx w
  -- `w ↦ Q_{ρ_w x}(e, e)` has zero derivative.
  have hd : ∀ w, HasDerivAt (fun w => Q (rotatePoint o e w x) e e) 0 w := by
    intro w
    have hz := hγΓ w
    have h1 := (hasFDerivAt_apply₂ (dQ (hΓU hz)) e e).comp_hasDerivAt w
      (hasDerivAt_rotatePoint he x w)
    refine h1.congr_deriv ?_
    show T (rotatePoint o e w x) (rotationField o e (rotatePoint o e w x)) e e = 0
    rw [symT1 _ (hΓU hz) (rotationField o e (rotatePoint o e w x)) e,
      symT2 _ (hΓU hz) e (rotationField o e (rotatePoint o e w x)) e, hTz _ hz]
  have hconst := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
    (fun w => (hd w).deriv) v 0
  have hv' : Φ v x = y := hv
  rw [rotatePoint_zero, ← flow x hx v, hv'] at hconst
  rw [real_inner_comm (primitiveHessian Ψ y e) e, inner_primitiveHessian_eq (atU hΨ (hΓU hy)),
    real_inner_comm (primitiveHessian Ψ x e) e, inner_primitiveHessian_eq (atU hΨ (hΓU hx))]
  exact hconst

/-- A nonzero binormal entry at one core point is nonzero at every core point. -/
theorem entry_ne_zero {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (hcirc : IsAxisCircle Γ o e r) (hmatch : MatchesRotationToAllOrders Γ K o e)
    {x₀ : E3} (hx₀ : x₀ ∈ Γ) (htest : inner ℝ e (primitiveHessian Ψ x₀ e) ≠ 0)
    {x : E3} (hx : x ∈ Γ) : inner ℝ e (primitiveHessian Ψ x e) ≠ 0 := by
  rw [entry_eq hF hC hcirc hmatch hx₀ hx]
  exact htest

end QS.CoreTrace
