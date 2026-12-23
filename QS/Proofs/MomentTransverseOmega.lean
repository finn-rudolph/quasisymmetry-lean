module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentTraceCore
public import QS.Proofs.ZeroMomentTraceCurrent
import QS.Proofs.ZeroMomentTraceCalculus
import QS.Proofs.ZeroMomentTraceField
import QS.Proofs.ZeroMomentFields
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The right side of the trace identity as a spatial function, and its transverse derivative
on the core.

With `β = D_B B`, `ζ = ⟨β, B⟩` and a fixed oriented orthonormal frame `(t, n, t × n)`:
* `lapAccel B t n = Σ_u D²ζ(u, u)`, `sqFrame B t n = tr (DB)² + Σ_u |DB u|²` (`Φ`),
  `cubeFrame B t n = Σ_u ⟨DB DB u, DB u⟩` (`Φ₃`) and
  `omegaFrame B t n = d(tr (DB)²)(B) + d(Σ_u |DB u|²)(B) + 2 Φ₃` (`Ω`).
* `lapAccel_eq`: on `U`, `Σ_u D²ζ(u, u) = Ω + ⟨β, ΔB⟩` (`laplacian_accel_field`).
* `fderiv_lapAccel_param`: at `η l`, `d(Σ_u D²ζ(u, u))(v) = dΩ(v) - d(Vλ)(v) - 3k⟨N, v⟩Vλ`.
  The quartic forcing gives the left side. We compute `dΩ` here.
* `fderiv_apply_field_curve` (pure calculus): if `η' = B(η)`, then for a curve of vectors `v`,
  `d(z ↦ dQ(z)(B z))(v) = (dQ(v))' - dQ(v') + dQ(DB v)` at `η l`, by the symmetry of `D²Q`.
* `fderiv_omegaFrame_curve`: hence `dΩ(v) = (dΦ(v))' - dΦ(v') + dΦ(DB v) + 2 dΦ₃(v)` at `η l`.
* `fderiv_traceSq_apply`, `fderiv_frobFrame_apply`, `fderiv_cubeFrame_apply`: `dΦ(v)`,
  `dΦ₃(v)` as frame sums of `DB` and `D = D²B(v, ·)`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-- `Σ_u ⟨DB DB u, DB u⟩` over the fixed frame `(t, n, t × n)`. -/
@[expose] noncomputable def cubeFrame (B : E3 → E3) (t n : E3) (z : E3) : ℝ :=
  inner ℝ (fderiv ℝ B z (fderiv ℝ B z t)) (fderiv ℝ B z t) +
    inner ℝ (fderiv ℝ B z (fderiv ℝ B z n)) (fderiv ℝ B z n) +
    inner ℝ (fderiv ℝ B z (fderiv ℝ B z (cross t n))) (fderiv ℝ B z (cross t n))

/-- `Φ = tr (DB)² + Σ_u |DB u|²`. -/
@[expose] noncomputable def sqFrame (B : E3 → E3) (t n : E3) (z : E3) : ℝ :=
  traceSq B z + frobFrame B t n z

/-- `Ω = d(tr (DB)²)(B) + d(Σ_u |DB u|²)(B) + 2 Σ_u ⟨DB DB u, DB u⟩`, the right side of
`laplacian_accel_field` without `⟨β, ΔB⟩`. -/
@[expose] noncomputable def omegaFrame (B : E3 → E3) (t n : E3) (z : E3) : ℝ :=
  fderiv ℝ (traceSq B) z (B z) + fderiv ℝ (frobFrame B t n) z (B z) + 2 * cubeFrame B t n z

/-- `Σ_u D²ζ(u, u)` for `ζ = ⟨D_B B, B⟩` over the fixed frame. -/
@[expose] noncomputable def lapAccel (B : E3 → E3) (t n : E3) (z : E3) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z t t +
    fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z n n +
    fderiv ℝ (fderiv ℝ (fun y => inner ℝ (fieldAccel B y) (B y))) z (cross t n) (cross t n)

/-! ### Pure calculus -/

/-- The transverse derivative of `z ↦ dQ(z)(B z)` along an integral curve `η' = B(η)`:
`D²Q(v, B) + dQ(DB v) = (dQ(v))' - dQ(v') + dQ(DB v)`. -/
theorem fderiv_apply_field_curve {Q : E3 → ℝ} {B : E3 → E3} {η v : ℝ → E3} {l : ℝ}
    (hQ : ContDiffAt ℝ ∞ Q (η l)) (hB : DifferentiableAt ℝ B (η l))
    (hη : HasDerivAt η (B (η l)) l) (hv : DifferentiableAt ℝ v l) :
    fderiv ℝ (fun z => fderiv ℝ Q z (B z)) (η l) (v l) =
      deriv (fun l => fderiv ℝ Q (η l) (v l)) l - fderiv ℝ Q (η l) (deriv v l) +
        fderiv ℝ Q (η l) (fderiv ℝ B (η l) (v l)) := by
  have hQ2 : DifferentiableAt ℝ (fderiv ℝ Q) (η l) :=
    (hQ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 := hQ2.hasFDerivAt.clm_apply hB.hasFDerivAt
  have h2 : HasDerivAt (fun l => fderiv ℝ Q (η l) (v l))
      (fderiv ℝ (fderiv ℝ Q) (η l) (B (η l)) (v l) + fderiv ℝ Q (η l) (deriv v l)) l :=
    (hQ2.hasFDerivAt.comp_hasDerivAt l hη).clm_apply hv.hasDerivAt
  rw [h1.fderiv, h2.deriv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [hQ.isSymmSndFDerivAt (by simp) (v l) (B (η l))]
  ring

/-- The derivative of `Σ_u ⟨DB DB u, DB u⟩`-type terms: `d⟨M(M a), M a⟩(v)` for `M = DB`. -/
theorem fderiv_inner_comp_apply {G : E3 → E3 →L[ℝ] E3} {z : E3} (hG : DifferentiableAt ℝ G z)
    (a v : E3) :
    fderiv ℝ (fun y => inner ℝ (G y (G y a)) (G y a)) z v =
      inner ℝ (fderiv ℝ G z v (G z a)) (G z a) + inner ℝ (G z (fderiv ℝ G z v a)) (G z a) +
        inner ℝ (G z (G z a)) (fderiv ℝ G z v a) := by
  have ha : HasFDerivAt (fun y => G y a) ((fderiv ℝ G z).flip a) z := by
    have := hG.hasFDerivAt.clm_apply (hasFDerivAt_const a z)
    simpa using this
  have hga := hG.hasFDerivAt.clm_apply ha
  have h := hga.inner ℝ ha
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
  rw [inner_add_left]
  ring

/-- `d|M a|²(v) = 2⟨D a, M a⟩` for `M = DB`, `D = D²B(v, ·)`. -/
theorem fderiv_inner_self_apply {G : E3 → E3 →L[ℝ] E3} {z : E3} (hG : DifferentiableAt ℝ G z)
    (a v : E3) :
    fderiv ℝ (fun y => inner ℝ (G y a) (G y a)) z v = 2 * inner ℝ (fderiv ℝ G z v a) (G z a) := by
  rw [fderiv_inner_apply ℝ (differentiableAt_apply_const hG a) (differentiableAt_apply_const hG a),
    fderiv_apply_const hG, real_inner_comm (G z a)]
  ring

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-! ### Smoothness on `U` -/

section Equilibrium

variable (hE : IsEquilibrium U B p)
include hE

theorem contDiffOn_fderiv_field : ContDiffOn ℝ ∞ (fderiv ℝ B) U :=
  hE.field_smooth.fderiv_of_isOpen hE.isOpen (by simp)

theorem contDiffOn_traceSq : ContDiffOn ℝ ∞ (traceSq B) U := by
  have hD := contDiffOn_fderiv_field hE
  exact traceCLM.contDiff.comp_contDiffOn (hD.clm_comp hD)

theorem contDiffOn_frobFrame (t n : E3) : ContDiffOn ℝ ∞ (frobFrame B t n) U := by
  have hD := contDiffOn_fderiv_field hE
  have h : ∀ u : E3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ B z u) U :=
    fun u => hD.clm_apply contDiffOn_const
  exact (((h t).inner ℝ (h t)).add ((h n).inner ℝ (h n))).add
    ((h (cross t n)).inner ℝ (h (cross t n)))

theorem contDiffOn_cubeFrame (t n : E3) : ContDiffOn ℝ ∞ (cubeFrame B t n) U := by
  have hD := contDiffOn_fderiv_field hE
  have h : ∀ u : E3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ B z u) U :=
    fun u => hD.clm_apply contDiffOn_const
  have h2 : ∀ u : E3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ B z (fderiv ℝ B z u)) U :=
    fun u => hD.clm_apply (h u)
  exact (((h2 t).inner ℝ (h t)).add ((h2 n).inner ℝ (h n))).add
    ((h2 (cross t n)).inner ℝ (h (cross t n)))

theorem contDiffOn_sqFrame (t n : E3) : ContDiffOn ℝ ∞ (sqFrame B t n) U :=
  (contDiffOn_traceSq hE).add (contDiffOn_frobFrame hE t n)

theorem contDiffOn_omegaFrame (t n : E3) : ContDiffOn ℝ ∞ (omegaFrame B t n) U := by
  have h1 := ((contDiffOn_traceSq hE).fderiv_of_isOpen hE.isOpen (m := ∞) (by simp)).clm_apply
    hE.field_smooth
  have h2 := ((contDiffOn_frobFrame hE t n).fderiv_of_isOpen hE.isOpen (m := ∞)
    (by simp)).clm_apply hE.field_smooth
  exact (h1.add h2).add (contDiffOn_const.mul (contDiffOn_cubeFrame hE t n))

theorem contDiffOn_inner_accel_laplacianFrame (t n : E3) :
    ContDiffOn ℝ ∞ (fun z => inner ℝ (fieldAccel B z) (laplacianFrame B t n z)) U := by
  have hD2 := (contDiffOn_fderiv_field hE).fderiv_of_isOpen hE.isOpen (m := ∞) (by simp)
  have h : ∀ u : E3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fderiv ℝ B) z u u) U :=
    fun u => (hD2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact (contDiffOn_fieldAccel hE).inner ℝ (((h t).add (h n)).add (h (cross t n)))

/-- `laplacian_accel_field`: `Σ_u D²ζ(u, u) = Ω + ⟨β, ΔB⟩` on `U`. -/
theorem lapAccel_eq {z : E3} (hz : z ∈ U) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) :
    lapAccel B t n z = omegaFrame B t n z + inner ℝ (fieldAccel B z) (laplacianFrame B t n z) :=
  laplacian_accel_field hE hz ht hn htn

/-- Near a point of `U`, `Ω = (z ↦ dΦ(z)(B z)) + 2 Φ₃`. -/
theorem omegaFrame_eventuallyEq {z : E3} (hz : z ∈ U) (t n : E3) :
    omegaFrame B t n =ᶠ[𝓝 z]
      fun y => fderiv ℝ (sqFrame B t n) y (B y) + 2 * cubeFrame B t n y := by
  filter_upwards [hE.isOpen.mem_nhds hz] with y hy
  have h1 : DifferentiableAt ℝ (traceSq B) y :=
    ((contDiffOn_traceSq hE).contDiffAt (hE.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (frobFrame B t n) y :=
    ((contDiffOn_frobFrame hE t n).contDiffAt (hE.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have e : sqFrame B t n = fun y => traceSq B y + frobFrame B t n y := rfl
  rw [omegaFrame, e, fderiv_fun_add h1 h2, ContinuousLinearMap.add_apply]

/-- `dΦ(v) = Σ_u ⟨D M u, u⟩ + Σ_u ⟨M D u, u⟩ + 2 Σ_u ⟨D u, M u⟩` in the frame, with `M = DB(z)`,
`D = D²B(z)(v)`. -/
theorem fderiv_sqFrame_apply {z : E3} (hz : z ∈ U) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) (v : E3) :
    fderiv ℝ (sqFrame B t n) z v =
      (inner ℝ (fderiv ℝ (fderiv ℝ B) z v (fderiv ℝ B z t)) t +
        inner ℝ (fderiv ℝ (fderiv ℝ B) z v (fderiv ℝ B z n)) n +
        inner ℝ (fderiv ℝ (fderiv ℝ B) z v (fderiv ℝ B z (cross t n))) (cross t n)) +
      (inner ℝ (fderiv ℝ B z (fderiv ℝ (fderiv ℝ B) z v t)) t +
        inner ℝ (fderiv ℝ B z (fderiv ℝ (fderiv ℝ B) z v n)) n +
        inner ℝ (fderiv ℝ B z (fderiv ℝ (fderiv ℝ B) z v (cross t n))) (cross t n)) +
      2 * (inner ℝ (fderiv ℝ (fderiv ℝ B) z v t) (fderiv ℝ B z t) +
        inner ℝ (fderiv ℝ (fderiv ℝ B) z v n) (fderiv ℝ B z n) +
        inner ℝ (fderiv ℝ (fderiv ℝ B) z v (cross t n)) (fderiv ℝ B z (cross t n))) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    ((contDiffOn_fderiv_field hE).contDiffAt (hE.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hcomp := hD.hasFDerivAt.clm_comp hD.hasFDerivAt
  have htr : HasFDerivAt (traceSq B) _ z := traceCLM.hasFDerivAt.comp z hcomp
  have hfr : HasFDerivAt (frobFrame B t n) (fderiv ℝ (frobFrame B t n) z) z :=
    (((contDiffOn_frobFrame hE t n).contDiffAt (hE.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have e : sqFrame B t n = fun y => traceSq B y + frobFrame B t n y := rfl
  rw [e, (htr.fun_add hfr).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, map_add]
  rw [traceCLM_frame ht hn htn, traceCLM_frame ht hn htn]
  have hfr' : fderiv ℝ (frobFrame B t n) z v =
      2 * inner ℝ (fderiv ℝ (fderiv ℝ B) z v t) (fderiv ℝ B z t) +
        2 * inner ℝ (fderiv ℝ (fderiv ℝ B) z v n) (fderiv ℝ B z n) +
        2 * inner ℝ (fderiv ℝ (fderiv ℝ B) z v (cross t n)) (fderiv ℝ B z (cross t n)) := by
    have hi : ∀ u : E3,
        DifferentiableAt ℝ (fun y => inner ℝ (fderiv ℝ B y u) (fderiv ℝ B y u)) z :=
      fun u => (differentiableAt_apply_const hD u).inner ℝ (differentiableAt_apply_const hD u)
    unfold frobFrame
    rw [fderiv_fun_add ((hi _).fun_add (hi _)) (hi _), fderiv_fun_add (hi _) (hi _),
      ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
      fderiv_inner_self_apply hD, fderiv_inner_self_apply hD, fderiv_inner_self_apply hD]
  rw [hfr']
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  ring

/-- `dΦ₃(v) = Σ_u (⟨D M u, M u⟩ + ⟨M D u, M u⟩ + ⟨M M u, D u⟩)`. -/
theorem fderiv_cubeFrame_apply {z : E3} (hz : z ∈ U) (t n v : E3) :
    fderiv ℝ (cubeFrame B t n) z v =
      (inner ℝ (fderiv ℝ (fderiv ℝ B) z v (fderiv ℝ B z t)) (fderiv ℝ B z t) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ (fderiv ℝ B) z v t)) (fderiv ℝ B z t) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ B z t)) (fderiv ℝ (fderiv ℝ B) z v t)) +
      (inner ℝ (fderiv ℝ (fderiv ℝ B) z v (fderiv ℝ B z n)) (fderiv ℝ B z n) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ (fderiv ℝ B) z v n)) (fderiv ℝ B z n) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ B z n)) (fderiv ℝ (fderiv ℝ B) z v n)) +
      (inner ℝ (fderiv ℝ (fderiv ℝ B) z v (fderiv ℝ B z (cross t n))) (fderiv ℝ B z (cross t n)) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ (fderiv ℝ B) z v (cross t n)))
            (fderiv ℝ B z (cross t n)) +
          inner ℝ (fderiv ℝ B z (fderiv ℝ B z (cross t n)))
            (fderiv ℝ (fderiv ℝ B) z v (cross t n))) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    ((contDiffOn_fderiv_field hE).contDiffAt (hE.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hi : ∀ u : E3, DifferentiableAt ℝ
      (fun y => inner ℝ (fderiv ℝ B y (fderiv ℝ B y u)) (fderiv ℝ B y u)) z :=
    fun u => (hD.clm_apply (differentiableAt_apply_const hD u)).inner ℝ
      (differentiableAt_apply_const hD u)
  unfold cubeFrame
  rw [fderiv_fun_add ((hi _).fun_add (hi _)) (hi _), fderiv_fun_add (hi _) (hi _),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    fderiv_inner_comp_apply hD, fderiv_inner_comp_apply hD, fderiv_inner_comp_apply hD]

end Equilibrium

/-! ### On the core -/

section Core

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P)
include H hη

/-- The transverse derivative of `Ω` along a curve of vectors `v` at `η l`:
`dΩ(v) = (dΦ(v))' - dΦ(v') + dΦ(DB v) + 2 dΦ₃(v)`. -/
theorem fderiv_omegaFrame_curve (t n : E3) {v : ℝ → E3} {l : ℝ} (hv : DifferentiableAt ℝ v l) :
    fderiv ℝ (omegaFrame B t n) (η l) (v l) =
      deriv (fun l => fderiv ℝ (sqFrame B t n) (η l) (v l)) l -
        fderiv ℝ (sqFrame B t n) (η l) (deriv v l) +
        fderiv ℝ (sqFrame B t n) (η l) (fderiv ℝ B (η l) (v l)) +
        2 * fderiv ℝ (cubeFrame B t n) (η l) (v l) := by
  have hE := H.equilibrium
  have hxU := H.subset (hη.mem l)
  have hQ : ContDiffAt ℝ ∞ (sqFrame B t n) (η l) :=
    (contDiffOn_sqFrame hE t n).contDiffAt (hE.isOpen.mem_nhds hxU)
  have hB := hE.differentiableAt_field hxU
  have hQ2 : DifferentiableAt ℝ (fderiv ℝ (sqFrame B t n)) (η l) :=
    (hQ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hC : DifferentiableAt ℝ (cubeFrame B t n) (η l) :=
    ((contDiffOn_cubeFrame hE t n).contDiffAt (hE.isOpen.mem_nhds hxU)).differentiableAt
      (by simp)
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ (sqFrame B t n) y (B y)) (η l) :=
    hQ2.clm_apply hB
  rw [(omegaFrame_eventuallyEq hE hxU t n).fderiv_eq, fderiv_fun_add h1 (hC.const_mul 2),
    ContinuousLinearMap.add_apply, fderiv_const_mul hC, ContinuousLinearMap.smul_apply,
    smul_eq_mul, fderiv_apply_field_curve hQ hB (hη.hasDerivAt l) hv]

/-- The derivative of the trace identity at `η l`:
`d(Σ_u D²ζ(u, u))(v) = dΩ(v) - d(Vλ)(v) - 3 Vλ k ⟨N, v⟩`. Part (a) is the left side. -/
theorem fderiv_lapAccel_param (l : ℝ) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) (v : E3) :
    fderiv ℝ (lapAccel B t n) (η l) v =
      fderiv ℝ (omegaFrame B t n) (η l) v - fderiv ℝ (Moments.Vlambda B) (η l) v -
        3 * Moments.Vlambda B (η l) * (Frenet.curvature η l * inner ℝ (Frenet.normal η l) v) := by
  have hE := H.equilibrium
  have hxU := H.subset (hη.mem l)
  have hO : DifferentiableAt ℝ (omegaFrame B t n) (η l) :=
    ((contDiffOn_omegaFrame hE t n).contDiffAt (hE.isOpen.mem_nhds hxU)).differentiableAt
      (by simp)
  have hI : DifferentiableAt ℝ (fun z => inner ℝ (fieldAccel B z) (laplacianFrame B t n z))
      (η l) :=
    ((contDiffOn_inner_accel_laplacianFrame hE t n).contDiffAt
      (hE.isOpen.mem_nhds hxU)).differentiableAt (by simp)
  have he : lapAccel B t n =ᶠ[𝓝 (η l)] fun z => omegaFrame B t n z +
      inner ℝ (fieldAccel B z) (laplacianFrame B t n z) := by
    filter_upwards [hE.isOpen.mem_nhds hxU] with z hz
    exact lapAccel_eq hE hz ht hn htn
  rw [he.fderiv_eq, fderiv_fun_add hO hI, ContinuousLinearMap.add_apply,
    fderiv_inner_accel_laplacianFrame_param H hη l ht hn htn v]
  ring

end Core

end QS.ZeroMoment
