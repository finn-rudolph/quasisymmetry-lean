module

public import QS.Defs.RankEstimates
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectFlow
import QS.Proofs.AxialStrengthCore
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankCubic
import QS.Proofs.PrimitiveRankZero
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Rank zero of `PrimitiveRanks`: identity linear transverse return.

The axis is the orbit `γ(t) = Φ_{ct}(γ 0)`, `c = F₀/A₀` (`axis_eq_orbit`: `Φ_{-ct}(γ t)` has
zero derivative since `B = c K` on `Γ` and `DΦ_v K = K ∘ Φ_v`). Along `Γ`, differentiating
`A B - F K = B × ∇Ψ` with `∇Ψ = D∇Ψ = dA = 0` gives `DB = c DK + (dF/F₀) B`
(`field_fderiv_core`). So `ξ(t) = DΦ_{ct}(γ 0) w + (t dF(w)/F₀) B(γ t)` solves the variational
equation (`hasDerivAt_fderiv_apply`, and `dF ∘ DΦ_v = dF` by invariance), and at the period
`Φ_{cL}` is the identity (`free`), so `ξ(L) - w` is a multiple of `B(γ 0)`. -/

public section

namespace QS

namespace PrimitiveRank

open scoped ContDiff
open Set Filter Topology

section Return

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

/-- `DΦ_v(y) K(y) = K(Φ_v y)`. -/
theorem fderiv_action_generator (hΦ : IsFreeCircleAction U Φ K) (hU : IsOpen U) {y : E3}
    (hy : y ∈ U) (v : ℝ) : fderiv ℝ (Φ v) y (K y) = K (Φ v y) := by
  have h1 := hΦ.hasDerivAt_comp hy (t := 0) (f := Φ v)
    (by rw [hΦ.zero y hy]; exact hΦ.differentiableAt_slice hU hy v)
  rw [hΦ.zero y hy] at h1
  have h2 : HasDerivAt (fun t => Φ (v + t) y) (K (Φ (v + 0) y)) 0 :=
    HasDerivAt.comp_const_add v 0 (hΦ.velocity y hy (v + 0))
  have heq : (fun t => Φ v (Φ t y)) = fun t => Φ (v + t) y :=
    funext fun t => hΦ.comp_apply hy v t
  rw [heq] at h1
  rw [add_zero] at h2
  exact h1.unique h2

/-- The axis is an orbit of the action, run at speed `F₀/A₀`. -/
theorem axis_eq_orbit (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {γ : ℝ → E3} {L : ℝ}
    (hγ : IsClosedCurve γ L) (hrange : Set.range γ = Γ) (hder : ∀ t, deriv γ t = B (γ t))
    (t : ℝ) : γ t = Φ (F₀ / A₀ * t) (γ 0) := by
  have hU := hF.equilibrium.isOpen
  have hΦ := hC.extended.action
  have hF₀ := hC.axial.positive
  have hA₀ := hC.pairing_pos
  set c := F₀ / A₀ with hc
  have hmem : ∀ t, γ t ∈ Γ := fun t => hrange ▸ ⟨t, rfl⟩
  have hmemU : ∀ t, γ t ∈ U := fun t => core_subset hF (hmem t)
  have hBK : ∀ y ∈ Γ, B y = c • K y := fun y hy => by
    rw [hC.generator y hy, smul_smul, show c * (A₀ / F₀) = 1 by rw [hc]; field_simp, one_smul]
  have hγd : ∀ t, HasDerivAt γ (B (γ t)) t := fun t => by
    rw [← hder t]
    exact (hγ.contDiff.differentiable one_ne_zero t).hasDerivAt
  have hζ : ∀ t, HasDerivAt (fun t => Function.uncurry Φ (-c * t, γ t)) 0 t := fun t => by
    have hd : DifferentiableAt ℝ (Function.uncurry Φ) (-c * t, γ t) :=
      (hΦ.contDiffAt_uncurry hU (hmemU t) (-c * t)).differentiableAt (by simp)
    have hin : HasDerivAt (fun t => (-c * t, γ t)) ((-c : ℝ), B (γ t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact h1.prodMk (hγd t)
    have h := hd.hasFDerivAt.comp_hasDerivAt t hin
    have hsplit : ((-c : ℝ), B (γ t)) = (-c) • ((1 : ℝ), (0 : E3)) + ((0 : ℝ), B (γ t)) :=
      Prod.ext (by simp) (by simp)
    rw [hsplit, map_add, map_smul, hΦ.fderiv_time_eq hU (hmemU t),
      ← hΦ.fderiv_slice_eq hU (hmemU t), hBK _ (hmem t), map_smul,
      fderiv_action_generator hΦ hU (hmemU t), neg_smul, neg_add_cancel] at h
    exact h
  have hconst : Function.uncurry Φ (-c * t, γ t) = γ 0 := by
    have := is_const_of_deriv_eq_zero (f := fun t => Function.uncurry Φ (-c * t, γ t))
      (fun t => (hζ t).differentiableAt) (fun t => (hζ t).deriv) t 0
    rw [this]
    simp [Function.uncurry, hΦ.zero _ (hmemU 0)]
  simp only [Function.uncurry] at hconst
  rw [← hconst, ← hΦ.add (γ t) (hmemU t), show c * t + -c * t = 0 by ring, hΦ.zero _ (hmemU t)]

/-- At rank zero the Hessian operator vanishes on the core. -/
theorem primitiveHessian_zero {σ : ℝ} (hS : HasPrimitiveSignature Γ K Ψ 0 σ) {x : E3}
    (hx : x ∈ Γ) (v : E3) : primitiveHessian Ψ x v = 0 := by
  have hr := hS.rank x hx
  unfold primitiveRank at hr
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr
  have := congrArg (fun f => f v) hr
  simpa using this

theorem line_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F}
    {y : E3} (hf : DifferentiableAt ℝ f y) (v : E3) :
    HasDerivAt (fun r : ℝ => f (y + r • v)) (fderiv ℝ f y v) 0 := by
  have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) hline

/-- Along the core at rank zero, `DB = (F₀/A₀) DK + (dF/F₀) B`. -/
theorem field_fderiv_core (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ 0 σ) {y : E3} (hy : y ∈ Γ) (v : E3) :
    fderiv ℝ B y v =
      (F₀ / A₀) • fderiv ℝ K y v + (fderiv ℝ (strengthSq B) y v / F₀) • B y := by
  have hU := hF.equilibrium.isOpen
  have hyU := core_subset hF hy
  have hΦ := hC.extended.action
  have hF₀ := hC.axial.positive
  have hA₀ := hC.pairing_pos
  have hBd : DifferentiableAt ℝ B y := Axial.differentiableAt_field hF hyU
  have hKd : DifferentiableAt ℝ K y := hΦ.differentiableAt_generator hU hyU
  have hFd : DifferentiableAt ℝ (strengthSq B) y :=
    ((contDiffOn_strengthSq hF).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
  have hAd : DifferentiableAt ℝ (angularPairing B K) y := by
    show DifferentiableAt ℝ (fun x => inner ℝ (B x) (K x)) y
    exact hBd.inner ℝ hKd
  have hGd : DifferentiableAt ℝ (gradient Ψ) y := primitive_gradient_differentiableAt hF hC hyU
  obtain ⟨-, hdA, hdΨ⟩ := core_fderiv hF hC hy
  -- both sides of `A B - F K = B × ∇Ψ` along the line `y + r v`
  have hl := ((line_hasDerivAt hAd v).smul (line_hasDerivAt hBd v)).sub
    ((line_hasDerivAt hFd v).smul (line_hasDerivAt hKd v))
  have hr := hasDerivAt_cross (line_hasDerivAt hBd v) (line_hasDerivAt hGd v)
  have hc : ContinuousAt (fun r : ℝ => y + r • v) 0 := by fun_prop
  have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), y + r • v ∈ U :=
    hc.eventually_mem (by simpa using hU.mem_nhds hyU)
  have hev : (fun r : ℝ => cross (B (y + r • v)) (gradient Ψ (y + r • v))) =ᶠ[𝓝 0]
      fun r => angularPairing B K (y + r • v) • B (y + r • v) -
        strengthSq B (y + r • v) • K (y + r • v) :=
    hmem.mono fun r hr => (field_combination hC hr).symm
  have heq := (hr.congr_of_eventuallyEq hev.symm).unique hl
  have hH : fderiv ℝ (gradient Ψ) y v = 0 := primitiveHessian_zero hS hy v
  simp only [zero_smul, add_zero] at heq
  rw [hH, PrimitiveRank.gradient_eq_zero_of_fderiv hdΨ, cross_zero_right, cross_zero_right,
    add_zero, hdA, zero_apply, zero_smul, add_zero,
    hC.pairing y hy, hC.axial.strength_eq y hy, hC.generator y hy] at heq
  have key : A₀ • fderiv ℝ B y v =
      F₀ • fderiv ℝ K y v + fderiv ℝ (strengthSq B) y v • ((A₀ / F₀) • B y) := by
    rw [eq_comm, sub_eq_zero] at heq
    rw [heq]
  calc fderiv ℝ B y v = A₀⁻¹ • (A₀ • fderiv ℝ B y v) := by
        rw [smul_smul, inv_mul_cancel₀ hA₀.ne', one_smul]
    _ = A₀⁻¹ • (F₀ • fderiv ℝ K y v + fderiv ℝ (strengthSq B) y v • ((A₀ / F₀) • B y)) := by
        rw [key]
    _ = (F₀ / A₀) • fderiv ℝ K y v + (fderiv ℝ (strengthSq B) y v / F₀) • B y := by
        rw [smul_add, smul_smul, smul_smul, smul_smul]
        congr 2
        · field_simp
        · field_simp

/-- `PrimitiveRanks` at rank zero: the linear magnetic return is the identity modulo the tangent. -/
theorem linearReturn_of (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {σ : ℝ}
    (hS : HasPrimitiveSignature Γ K Ψ 0 σ) : HasIdentityTransverseReturn Γ B := by
  intro γ L hγ hrange hder w
  have hU := hF.equilibrium.isOpen
  have hΦ := hC.extended.action
  have hmem : ∀ t, γ t ∈ Γ := fun t => hrange ▸ ⟨t, rfl⟩
  have hx₀U : γ 0 ∈ U := core_subset hF (hmem 0)
  have hγΦ : ∀ t, γ t = Φ (F₀ / A₀ * t) (γ 0) := axis_eq_orbit hF hC hγ hrange hder
  have hγL : γ L = γ 0 := by simpa using hγ.periodic 0
  set c := F₀ / A₀ with hc
  set dF := fderiv ℝ (strengthSq B) (γ 0) w with hdF
  refine ⟨fun t => fderiv ℝ (Φ (c * t)) (γ 0) w + (t * (dF / F₀)) • B (γ t), ?_,
    fun t => ?_, ?_⟩
  · simp [hΦ.fderiv_zero hU hx₀U w]
  · have hyΓ : Φ (c * t) (γ 0) ∈ Γ := by rw [← hγΦ t]; exact hmem t
    have hyU : Φ (c * t) (γ 0) ∈ U := core_subset hF hyΓ
    have hη : HasDerivAt (fun t => fderiv ℝ (Φ (c * t)) (γ 0) w)
        (c • fderiv ℝ K (Φ (c * t) (γ 0)) (fderiv ℝ (Φ (c * t)) (γ 0) w)) t := by
      have h1 := hΦ.hasDerivAt_fderiv_apply hU hx₀U w (c * t)
      have h2 : HasDerivAt (fun t : ℝ => c * t) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact h1.scomp t h2
    have hγd : HasDerivAt γ (B (γ t)) t := by
      rw [← hder t]
      exact (hγ.contDiff.differentiable one_ne_zero t).hasDerivAt
    have hBγ : HasDerivAt (fun t => B (γ t)) (fderiv ℝ B (γ t) (B (γ t))) t :=
      (Axial.differentiableAt_field hF (core_subset hF (hmem t))).hasFDerivAt.comp_hasDerivAt t hγd
    have hβ : HasDerivAt (fun t : ℝ => t * (dF / F₀)) (dF / F₀) t := by
      simpa using (hasDerivAt_id t).mul_const (dF / F₀)
    have hξ := hη.add (hβ.smul hBγ)
    have hFd : DifferentiableAt ℝ (strengthSq B) (Φ (c * t) (γ 0)) :=
      ((contDiffOn_strengthSq hF).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
    have hinv := hΦ.fderiv_invariant hU (fun y hy => hC.strength_invariant y hy (c * t)) hx₀U hFd w
    convert hξ using 1
    rw [map_add, map_smul, hγΦ t, field_fderiv_core hF hC hS hyΓ, hinv, ← hdF]
    abel
  · have hL : Φ (c * L) (γ 0) = γ 0 := by rw [← hγΦ L, hγL]
    have hsame := (hΦ.free (γ 0) hx₀U (c * L)).1 hL
    have hid : ∀ y ∈ U, Φ (c * L) y = y := fun y hy => (hΦ.free y hy (c * L)).2 hsame
    refine ⟨L * (dF / F₀), ?_⟩
    beta_reduce
    rw [IsFreeCircleAction.fderiv_eq_self hU hid hx₀U w, add_sub_cancel_left, hγL]

/-- `PrimitiveRanks` at rank zero, in the closed form of the assembly. -/
theorem zeroRankData :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
            ∀ σ : ℝ, HasPrimitiveSignature Γ K Ψ 0 σ → HasZeroRankData U Γ B p K Ψ :=
  fun _ _ _ _ _ _ hF _ _ _ _ _ _ _ _ hC _ hS =>
    { cubic := cubic_of hF hC hS
      estimates := zeroEstimates_of hF hC hS
      linear_return := linearReturn_of hF hC hS }

end Return

end PrimitiveRank

end QS
