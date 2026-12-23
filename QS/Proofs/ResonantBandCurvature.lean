module

public import QS.Defs.AngularAction
import QS.Proofs.ResonantBandPairing
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant

/-! Field lines on a resonant band are curved: `∇F ≠ 0` in `ResonantAzimuthal`.

The action preserves `F = |B|²` and has unit determinant, so a critical point of `F` stays
critical along its orbit. Where `dF = 0` and `dp = 0`, the curl identity
`⟨DB(B), w⟩ - ⟨DB(w), B⟩ = ⟨J × B, w⟩ = ⟨∇p, w⟩` and `⟨DB(w), B⟩ = dF(w)/2` give `DB(B) = 0`.
On the orbit `γ(v) = Φ_v x`, `γ' = K(γ) = (c/F₀) B(γ)` with `F₀ = F(x)`, so `B ∘ γ` is
constant, `γ` is affine with velocity `K x ≠ 0`, and `γ(2π) = x` is impossible. -/

public section

namespace QS.ResonantBand

open Filter Topology Set
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- A critical point of `F` stays critical along the action. -/
theorem fderiv_strength_flow_eq_zero (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    (hV : IsOpen V) (hB : ContDiffOn ℝ ∞ B V) {x : E3} (hx : x ∈ V)
    (h0 : fderiv ℝ (strengthSq B) x = 0) (v : ℝ) : fderiv ℝ (strengthSq B) (Φ v x) = 0 := by
  have hy : Φ v x ∈ V := hact.action.image_eq v ▸ mem_image_of_mem _ hx
  have hdet := hact.volume_invariant x hx v
  have hunit : IsUnit (fderiv ℝ (Φ v) x).toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  have hdiffΦ : DifferentiableAt ℝ (Φ v) x := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hdet
    simp at hdet
  have hdiffF : DifferentiableAt ℝ (strengthSq B) (Φ v x) := by
    have hBd : DifferentiableAt ℝ B (Φ v x) :=
      (hB.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
    exact DifferentiableAt.norm_sq (𝕜 := ℝ) hBd
  have hev : strengthSq B ∘ Φ v =ᶠ[𝓝 x] strengthSq B :=
    eventually_of_mem (hV.mem_nhds hx) fun y hy => hact.strength_invariant y hy v
  have hchain := (hdiffF.hasFDerivAt.comp x hdiffΦ.hasFDerivAt).fderiv
  rw [hev.fderiv_eq (𝕜 := ℝ), h0] at hchain
  obtain ⟨g, hg⟩ := hunit.exists_right_inv
  ext w
  have hw : fderiv ℝ (Φ v) x (g w) = w := by
    have := congrArg (fun T : E3 →ₗ[ℝ] E3 => T w) hg
    simpa using this
  rw [← hw]
  have := congrArg (fun T : E3 →L[ℝ] ℝ => T (g w)) hchain
  simpa using this.symm

/-- Where `dF = 0` and `dp = 0`, the field lines have zero acceleration: `DB(B) = 0`. -/
theorem fderiv_field_self_eq_zero (heq : IsEquilibrium V B p) {y : E3} (hy : y ∈ V)
    (hp : fderiv ℝ p y = 0) (hF : fderiv ℝ (strengthSq B) y = 0) :
    fderiv ℝ B y (B y) = 0 := by
  have hBd : DifferentiableAt ℝ B y :=
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hFd : ∀ w, fderiv ℝ (strengthSq B) y w = 2 * inner ℝ (B y) (fderiv ℝ B y w) := by
    intro w
    have h := hBd.hasFDerivAt.norm_sq
    rw [show strengthSq B = fun z => ‖B z‖ ^ 2 from rfl, h.fderiv]
    simp
  have hgp : gradient p y = 0 := by simp [gradient, hp]
  have key : ∀ w, inner ℝ (fderiv ℝ B y (B y)) w = 0 := by
    intro w
    have h1 := inner_fderiv_sub_inner_fderiv B y (B y) w
    rw [heq.balance y hy, hgp, inner_zero_left] at h1
    have h2 := hFd w
    rw [hF] at h2
    change (0 : ℝ) = 2 * inner ℝ (B y) (fderiv ℝ B y w) at h2
    rw [real_inner_comm] at h2
    linarith
  exact inner_self_eq_zero.mp (key _)

/-- On the band over an open interval of zero speed, `∇F ≠ 0` (equivalently `k > 0`). -/
theorem strengthGrad_ne_zero (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {x : E3} (hx : x ∈ V)
    (hxD : s x ∈ D) : gradient (strengthSq B) x ≠ 0 := by
  intro hg0
  have hlab := hband.label
  have heq := hband.equilibrium
  obtain ⟨c, hc, hAc⟩ := pairing_eq_const hband hleaves hact hD hzero
  have hF0 : fderiv ℝ (strengthSq B) x = 0 := by
    ext w
    rw [fderiv_eq_inner_gradient, hg0, inner_zero_left]
    rfl
  set γ : ℝ → E3 := fun v => Φ v x with hγdef
  have hmem : ∀ v, γ v ∈ V := fun v => hact.action.image_eq v ▸ mem_image_of_mem _ hx
  have hsD : ∀ v, s (γ v) ∈ D := fun v => by
    show s (Φ v x) ∈ D
    rw [hact.label_invariant x hx v]; exact hxD
  set F₀ := strengthSq B x with hF₀
  have hBx : B x ≠ 0 := heq.nonzero x hx
  have hF₀0 : F₀ ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hBx)
  have hFγ : ∀ v, strengthSq B (γ v) = F₀ := fun v => hact.strength_invariant x hx v
  -- `K = (c / F₀) B` along the orbit
  have hK : ∀ v, K (γ v) = (c / F₀) • B (γ v) := by
    intro v
    have h1 := strength_smul_generator hact (hmem v) (hzero _ (hsD v))
    rw [hAc _ (hsD v), hFγ v] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hF₀0, one_smul]
  -- the field is constant along the orbit
  have hacc : ∀ v, fderiv ℝ B (γ v) (B (γ v)) = 0 := fun v =>
    fderiv_field_self_eq_zero heq (hmem v)
      (fderiv_pressure_eq_zero hband hleaves hact (hmem v) (hzero _ (hsD v)))
      (fderiv_strength_flow_eq_zero hact hlab.isOpen heq.field_smooth hx hF0 v)
  have hu : ∀ v, HasDerivAt (fun w => B (γ w)) 0 v := by
    intro v
    have hBd : DifferentiableAt ℝ B (γ v) :=
      (heq.field_smooth.contDiffAt (hlab.isOpen.mem_nhds (hmem v))).differentiableAt (by simp)
    have h := hBd.hasFDerivAt.comp_hasDerivAt v (hact.action.velocity x hx v)
    rw [show K (Φ v x) = K (γ v) from rfl, hK v, map_smul, hacc v, smul_zero] at h
    exact h
  have hBconst : ∀ v, B (γ v) = B x := fun v =>
    (is_const_of_deriv_eq_zero (fun w => (hu w).differentiableAt) (fun w => (hu w).deriv) v 0).trans
      (by simp [hγdef, hact.action.zero x hx])
  -- the orbit is affine with velocity `K x`
  have hKx : ∀ v, K (γ v) = K x := by
    intro v
    have h0 := hK 0
    simp only [hγdef, hact.action.zero x hx] at h0
    rw [hK v, hBconst v, h0]
  have hh : ∀ v, HasDerivAt (fun w => γ w - w • K x) 0 v := by
    intro v
    have h := (hact.action.velocity x hx v).sub ((hasDerivAt_id v).smul_const (K x))
    rw [show K (Φ v x) = K (γ v) from rfl, hKx v, one_smul, sub_self] at h
    exact h
  have haff := is_const_of_deriv_eq_zero (fun w => (hh w).differentiableAt)
    (fun w => (hh w).deriv) (2 * Real.pi) 0
  have hper : Φ (2 * Real.pi) x = x := (hact.action.free x hx _).mpr ⟨1, by simp⟩
  have haff' : x - (2 * Real.pi) • K x = x := by
    have h := haff
    simp only [hγdef] at h
    rw [hper, hact.action.zero x hx, zero_smul, sub_zero] at h
    exact h
  have h2pi : (2 * Real.pi) • K x = 0 := sub_eq_self.mp haff'
  rcases smul_eq_zero.mp h2pi with h | h
  · exact Real.pi_pos.ne' (by linarith)
  · exact hact.action.nonzero x hx h

end QS.ResonantBand
