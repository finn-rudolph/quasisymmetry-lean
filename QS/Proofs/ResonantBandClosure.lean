module

public import QS.Proofs.ResonantBandFrenet
import QS.Proofs.ClosedFrenetCircle
import QS.Proofs.ResonantBandPairing
import QS.Proofs.ResonantBandCurvature
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Closure in `ResonantAzimuthal`.

Where `dp = 0`, `J × B = 0` gives `J = λ B` with `λ = ⟨J, B⟩/|B|²`, and `div J = 0` gives
`B λ = 0`. On the band `λ = curl T · T`. The field line through a point, reparametrized from
the action orbit, is a closed unit-speed curve with curvature `k` and torsion `τ`. If `x = 0`
and `2τ = λ` on the band (the output of the moment argument), then `k` and `τ` are constant
along it, and `ClosedFrenetCircle` gives `τ = 0`, hence `λ = 0`. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace Set
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- `λ = ⟨J, B⟩/|B|²` with `J = curl B`. -/
def twistB (B : E3 → E3) (y : E3) : ℝ := inner ℝ (curl B y) (B y) / strengthSq B y

/-- Where `dp = 0`: `J = λ B`. -/
theorem curl_eq_twistB_smul (heq : IsEquilibrium V B p) {y : E3} (hy : y ∈ V)
    (hp : fderiv ℝ p y = 0) : curl B y = twistB B y • B y := by
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hgp : gradient p y = 0 := by simp [gradient, hp]
  have hc : cross (curl B y) (B y) = 0 := by rw [heq.balance y hy, hgp]
  have h := cross_cross_eq (B y) (curl B y) (B y)
  rw [hc, cross_zero_right, real_inner_self_eq_norm_sq] at h
  have h2 : ‖B y‖ ^ 2 • curl B y = inner ℝ (B y) (curl B y) • B y := (sub_eq_zero.mp h.symm)
  have hq : ‖B y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hB0
  calc curl B y = (‖B y‖ ^ 2)⁻¹ • (‖B y‖ ^ 2 • curl B y) := by
        rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
    _ = twistB B y • B y := by
        rw [h2, smul_smul, twistB, strengthSq_apply, real_inner_comm, div_eq_inv_mul]

theorem differentiableAt_twistB (heq : IsEquilibrium V B p) {y : E3} (hy : y ∈ V) :
    DifferentiableAt ℝ (twistB B) y := by
  have hB : DifferentiableAt ℝ B y :=
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hC : DifferentiableAt ℝ (curl B) y :=
    ((contDiffOn_curl heq.field_smooth heq.isOpen).contDiffAt
      (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hF0 : ‖B y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (heq.nonzero y hy))
  have h1 : DifferentiableAt ℝ (fun z => inner ℝ (curl B z) (B z)) y := hC.inner ℝ hB
  have h2 : DifferentiableAt ℝ (fun z => ‖B z‖ ^ 2) y := hB.norm_sq ℝ
  have h3 := h1.mul (h2.inv hF0)
  convert h3 using 1
  funext z
  rw [twistB, div_eq_mul_inv, strengthSq_apply]
  rfl

/-- `B λ = 0` on the band over `D` (from `div J = 0`). -/
theorem fderiv_twistB_field (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {y : E3} (hy : y ∈ V)
    (hyD : s y ∈ D) : fderiv ℝ (twistB B) y (B y) = 0 := by
  have heq := hband.equilibrium
  have hlab := hband.label
  have hW : IsOpen {z | z ∈ V ∧ s z ∈ D} :=
    hlab.smooth.continuousOn.isOpen_inter_preimage hlab.isOpen hD.2.1
  have hBd : DifferentiableAt ℝ B y :=
    (heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hev : curl B =ᶠ[𝓝 y] fun z => twistB B z • B z :=
    eventually_of_mem (hW.mem_nhds ⟨hy, hyD⟩) fun z hz =>
      curl_eq_twistB_smul heq hz.1 (fderiv_pressure_eq_zero hband hleaves hact hz.1 (hzero _ hz.2))
  have hdiv : divergence (curl B) y = 0 :=
    divergence_curl_eq_zero ((heq.field_smooth.contDiffAt (heq.isOpen.mem_nhds hy)).of_le
      (by simp))
  rw [divergence_congr hev, divergence_smul (differentiableAt_twistB heq hy) hBd,
    heq.solenoidal y hy, mul_zero, add_zero] at hdiv
  exact hdiv

/-- On the band, `λ = curl T · T`. -/
theorem frenetTwist_eq (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {y : E3} (hy : y ∈ V)
    (hyD : s y ∈ D) : frenetTwist (unitField B) y = twistB B y := by
  have heq := hband.equilibrium
  have h := frenetHyp_band hband hleaves hact hD hzero
  have hyW : y ∈ {z | z ∈ V ∧ s z ∈ D} := ⟨hy, hyD⟩
  have hB0 : ‖B y‖ ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero y hy)
  have hk0 : ‖gradient (logStrength B) y‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved y hyW)
  set κ := gradient (logStrength B) y with hκ
  set N := ‖κ‖⁻¹ • κ with hN
  set L := cross (unitField B y) N with hL
  have htn : ‖unitField B y‖ = 1 := h.unit y hyW
  have hNn : ‖N‖ = 1 := by rw [hN, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0]
  have htN : inner ℝ (unitField B y) N = 0 := by
    rw [hN, inner_smul_right, h.orth y hyW, mul_zero]
  have hNL : cross N L = unitField B y := by
    rw [hL, cross_cross_eq, real_inner_self_eq_norm_sq, hNn, one_pow, one_smul,
      real_inner_comm, htN, zero_smul, sub_zero]
  have hBt : B y = ‖B y‖ • unitField B y := by
    rw [unitField_apply, smul_smul, mul_inv_cancel₀ hB0, one_smul]
  have hBN : inner ℝ (B y) N = 0 := by rw [hBt, inner_smul_left, htN, mul_zero]
  have hBL : inner ℝ (B y) L = 0 := by
    rw [hBt, inner_smul_left, hL, real_inner_comm, inner_cross_self_left, mul_zero]
  have h1 := inner_fderiv_sub_inner_fderiv (unitField B) y N L
  have h2 := inner_fderiv_sub_inner_fderiv B y N L
  rw [inner_cross_eq, hNL] at h1 h2
  rw [frenetTwist_apply, ← h1, fderiv_unitField_apply heq hy N, fderiv_unitField_apply heq hy L]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hBL, hBN, mul_zero, add_zero]
  rw [← mul_sub, h2, unitField_apply, inner_smul_right, twistB, strengthSq_apply]
  field_simp

/-- **Closure.** If `x = 0` and `2τ = λ` on the band over `D`, then `τ = λ = 0` there. -/
theorem closure_of_moment (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0)
    (hmom : ∀ y ∈ V, s y ∈ D → frenetRate (unitField B) (logStrength B) y = 0 ∧
      2 * frenetTorsion (unitField B) (logStrength B) y = frenetTwist (unitField B) y)
    {x0 : E3} (hx0 : x0 ∈ V) (hx0D : s x0 ∈ D) :
    frenetTorsion (unitField B) (logStrength B) x0 = 0 ∧ frenetTwist (unitField B) x0 = 0 := by
  have heq := hband.equilibrium
  have h := frenetHyp_band hband hleaves hact hD hzero
  obtain ⟨c, hc, hAc⟩ := pairing_eq_const hband hleaves hact hD hzero
  set W := {z | z ∈ V ∧ s z ∈ D} with hWdef
  set T := unitField B with hTdef
  set κ := gradient (logStrength B) with hκdef
  -- the orbit stays in the band over `D`, with constant strength
  have horb : ∀ v, Φ v x0 ∈ W := fun v =>
    ⟨hact.action.image_eq v ▸ mem_image_of_mem _ hx0, by
      rw [hact.label_invariant x0 hx0 v]; exact hx0D⟩
  have hForb : ∀ v, ‖B (Φ v x0)‖ = ‖B x0‖ := fun v => by
    have h1 := hact.strength_invariant x0 hx0 v
    rw [strengthSq_apply, strengthSq_apply] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  have hK : ∀ y ∈ W, K y = (c / strengthSq B y) • B y := fun y hy => by
    have hF0 : strengthSq B y ≠ 0 := by
      rw [strengthSq_apply]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (heq.nonzero y hy.1))
    have h1 := strength_smul_generator hact hy.1 (hzero _ hy.2)
    rw [hAc _ hy.2] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hF0, one_smul]
  set m := ‖B x0‖ with hm
  have hm0 : m ≠ 0 := norm_ne_zero_iff.mpr (heq.nonzero x0 hx0)
  set μ := m / c with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hm0 hc
  set γ : ℝ → E3 := fun u => Φ (μ * u) x0 with hγ
  have hγW : ∀ u, γ u ∈ W := fun u => horb _
  have hγ0 : γ 0 = x0 := by
    show Φ (μ * 0) x0 = x0
    rw [mul_zero, hact.action.zero x0 hx0]
  -- `γ' = T ∘ γ`
  have hγd : ∀ u, HasDerivAt γ (T (γ u)) u := by
    intro u
    have h1 : HasDerivAt γ ((μ * 1) • K (Φ (μ * u) x0)) u :=
      (hact.action.velocity x0 hx0 (μ * u)).scomp u ((hasDerivAt_id' u).const_mul μ)
    refine h1.congr_deriv ?_
    show (μ * 1) • K (Φ (μ * u) x0) = unitField B (Φ (μ * u) x0)
    rw [hK _ (horb _), unitField_apply, strengthSq_apply, hForb, smul_smul]
    congr 1
    rw [hμ]
    field_simp
  have hdγ : deriv γ = fun u => T (γ u) := funext fun u => (hγd u).deriv
  -- `γ'' = κ ∘ γ`
  have hγdd : ∀ u, HasDerivAt (fun u => T (γ u)) (κ (γ u)) u := by
    intro u
    have h1 := (h.hasFDerivAt_T' (hγW u)).comp_hasDerivAt u (hγd u)
    rw [h.along _ (hγW u)] at h1
    exact h1
  have hdd : ∀ u, deriv (deriv γ) u = κ (γ u) := fun u => by rw [hdγ]; exact (hγdd u).deriv
  -- `κ ∘ γ` and its derivative
  have hκγ : ∀ u, HasDerivAt (fun u => κ (γ u)) (fderiv ℝ κ (γ u) (T (γ u))) u := fun u =>
    (h.hasFDerivAt_κ' (hγW u)).comp_hasDerivAt u (hγd u)
  -- `k` is constant along `γ` (`x = 0`)
  have hksq : ∀ u, ‖κ (γ u)‖ ^ 2 = ‖κ x0‖ ^ 2 := by
    have hd : ∀ u, HasDerivAt (fun u => ‖κ (γ u)‖ ^ 2) 0 u := by
      intro u
      have h1 := (hκγ u).norm_sq
      have hx := (hmom _ (hγW u).1 (hγW u).2).1
      have hk0 : ‖κ (γ u)‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved _ (hγW u))
      rw [frenetRate_apply, div_eq_zero_iff] at hx
      rcases hx with hx | hx
      · rw [show inner ℝ (κ (γ u)) (fderiv ℝ κ (γ u) (T (γ u))) = 0 from hx, mul_zero] at h1
        exact h1
      · exact absurd hx (pow_ne_zero 2 hk0)
    intro u
    have h1 := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
      (fun w => (hd w).deriv) u 0
    rw [h1, hγ0]
  have hk : ∀ u, ‖κ (γ u)‖ = ‖κ x0‖ := fun u =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hksq u)
  have hk0 : ‖κ x0‖ ≠ 0 := norm_ne_zero_iff.mpr (h.curved _ ⟨hx0, hx0D⟩)
  -- Frenet data of `γ`
  have hcurv : ∀ u, Frenet.curvature γ u = ‖κ x0‖ := fun u => by
    rw [Frenet.curvature, hdd, hk]
  have hnormal : Frenet.normal γ = fun u => ‖κ x0‖⁻¹ • κ (γ u) := funext fun u => by
    rw [Frenet.normal, hcurv, hdd]
  have htors_pt : ∀ u, Frenet.torsion γ u = frenetTorsion T (logStrength B) (γ u) := fun u => by
    have h1 : HasDerivAt (fun u => ‖κ x0‖⁻¹ • κ (γ u))
        (‖κ x0‖⁻¹ • fderiv ℝ κ (γ u) (T (γ u))) u := (hκγ u).const_smul (‖κ x0‖⁻¹)
    rw [Frenet.torsion, Frenet.binormal, hnormal, h1.deriv, hdγ, frenetTorsion_apply]
    beta_reduce
    rw [← hκdef, hk, cross_smul_right', inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp
  -- `τ` is constant along `γ` (`2τ = λ` and `B λ = 0`)
  have hlamγ : ∀ u, HasDerivAt (fun u => twistB B (γ u)) 0 u := by
    intro u
    have h1 := (differentiableAt_twistB heq (hγW u).1).hasFDerivAt.comp_hasDerivAt u (hγd u)
    rw [hTdef, unitField_apply, map_smul,
      fderiv_twistB_field hband hleaves hact hD hzero (hγW u).1 (hγW u).2, smul_zero] at h1
    exact h1
  have hτpt : ∀ y ∈ V, s y ∈ D →
      frenetTorsion T (logStrength B) y = twistB B y / 2 := fun y hy hyD => by
    have h1 := (hmom y hy hyD).2
    rw [frenetTwist_eq hband hleaves hact hD hzero hy hyD] at h1
    linarith
  have htors : ∀ u, Frenet.torsion γ u = frenetTorsion T (logStrength B) x0 := fun u => by
    rw [htors_pt, hτpt _ (hγW u).1 (hγW u).2, hτpt _ hx0 hx0D]
    have h1 : twistB B (γ u) = twistB B (γ 0) :=
      is_const_of_deriv_eq_zero (fun w => (hlamγ w).differentiableAt)
        (fun w => (hlamγ w).deriv) u 0
    rw [h1, hγ0]
  -- periodicity
  set P := 2 * Real.pi / |μ| with hP
  have hP0 : 0 < P := div_pos Real.two_pi_pos (abs_pos.mpr hμ0)
  have hμP : SameAngle (μ * P) 0 := by
    rcases abs_cases μ with ⟨hab, -⟩ | ⟨hab, -⟩
    · refine ⟨1, ?_⟩
      rw [hP, hab]
      field_simp
      ring
    · refine ⟨-1, ?_⟩
      rw [hP, hab]
      field_simp
      push_cast
      ring
  have hper : Function.Periodic γ P := fun u => by
    show Φ (μ * (u + P)) x0 = Φ (μ * u) x0
    rw [mul_add, hact.action.add x0 hx0, (hact.action.free x0 hx0 _).mpr hμP]
  -- smoothness
  have hsmooth : ContDiff ℝ 3 γ := by
    have h1 : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.mpr fun u => by
      have hU : univ ×ˢ V ∈ 𝓝 (μ * u, x0) :=
        (isOpen_univ.prod heq.isOpen).mem_nhds ⟨trivial, hx0⟩
      exact (hact.action.smooth.contDiffAt hU).comp (f := fun u : ℝ => (μ * u, x0)) u
        (by fun_prop)
    exact h1.of_le (by simp)
  have hdata : HasConstantFrenetData γ P ‖κ x0‖ (frenetTorsion T (logStrength B) x0) :=
    { period_pos := hP0
      periodic := hper
      regularity := hsmooth
      unit_speed := fun u => by rw [hdγ]; exact h.unit _ (hγW u)
      curvature_pos := norm_pos_iff.mpr (h.curved _ ⟨hx0, hx0D⟩)
      curvature_eq := hcurv
      torsion_eq := htors }
  have hτ0 := (ClosedFrenetCircle.proof.1 γ P _ _ hdata).1
  refine ⟨hτ0, ?_⟩
  have h1 := (hmom x0 hx0 hx0D).2
  rw [← h1, hτ0, mul_zero]

end

end QS.ResonantBand
