module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.ZeroMomentFrame
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-! General calculus and frame algebra for the trace identity.

Nothing here concerns `B`; the tools serve `trace_core` and the two moment equations.
* `traceCLM`, `curlCLM`: the trace and the curl of a linear map `E3 →L E3` as continuous linear
  maps, so that `divergence X = traceCLM ∘ DX` and `curl X = curlCLM ∘ DX`
  (`divergence_eq_traceCLM`, `curl_eq_curlCLM`) and their derivatives are `traceCLM (D²X v)` and
  `curlCLM (D²X v)` (`hasFDerivAt_divergence`, `hasFDerivAt_curl`).
* Frame forms in an oriented orthonormal frame `(t, n, t × n)`: `traceCLM_frame`,
  `inner_curlCLM_frame`, `frobenius_frame` (`Σ ⟨M u, M u⟩ = tr (M* M)`), and `frame_table`.
* `fderiv_fderiv_inner`: `D²⟨a, b⟩(u, v) = ⟨D²a(u, v), b⟩ + ⟨Da v, Db u⟩ + ⟨Da u, Db v⟩ +
  ⟨a, D²b(u, v)⟩`.
* `inner_fderiv_fderiv_symm`: if `Dβ` is self-adjoint near `x` (e.g. `β` a gradient), then
  `⟨D²β(u, u), c⟩ = ⟨D²β(c, u), u⟩`, the symmetry of a third derivative. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-! ### Trace and curl of a linear map -/

/-- The trace `M (EuclideanSpace.single 0 1) 0 + M (EuclideanSpace.single 1 1) 1 + M (EuclideanSpace.single 2 1) 2`. -/
@[expose] noncomputable def traceCLM : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M (EuclideanSpace.single 0 1) 0 + M (EuclideanSpace.single 1 1) 1 + M (EuclideanSpace.single 2 1) 2
      map_add' := fun M N => by simp only [add_apply, PiLp.add_apply]; ring
      map_smul' := fun c M => by
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }

theorem traceCLM_apply (M : E3 →L[ℝ] E3) : traceCLM M = M (EuclideanSpace.single 0 1) 0 + M (EuclideanSpace.single 1 1) 1 + M (EuclideanSpace.single 2 1) 2 := rfl

/-- The curl `(M (EuclideanSpace.single 1 1) 2 - M (EuclideanSpace.single 2 1) 1, M (EuclideanSpace.single 2 1) 0 - M (EuclideanSpace.single 0 1) 2, M (EuclideanSpace.single 0 1) 1 - M (EuclideanSpace.single 1 1) 0)` of a linear map. -/
@[expose] noncomputable def curlCLM : (E3 →L[ℝ] E3) →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => !₂[M (EuclideanSpace.single 1 1) 2 - M (EuclideanSpace.single 2 1) 1, M (EuclideanSpace.single 2 1) 0 - M (EuclideanSpace.single 0 1) 2, M (EuclideanSpace.single 0 1) 1 - M (EuclideanSpace.single 1 1) 0]
      map_add' := fun M N => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c M => by
        ext i
        fin_cases i <;> simp <;> ring }

theorem curlCLM_apply (M : E3 →L[ℝ] E3) :
    curlCLM M = !₂[M (EuclideanSpace.single 1 1) 2 - M (EuclideanSpace.single 2 1) 1, M (EuclideanSpace.single 2 1) 0 - M (EuclideanSpace.single 0 1) 2, M (EuclideanSpace.single 0 1) 1 - M (EuclideanSpace.single 1 1) 0] := rfl

theorem divergence_eq_traceCLM (X : E3 → E3) :
    divergence X = fun z => traceCLM (fderiv ℝ X z) := by
  funext z
  rw [traceCLM_apply, divergence_eq_sum3]
  rfl

theorem curl_eq_curlCLM (X : E3 → E3) : curl X = fun z => curlCLM (fderiv ℝ X z) := by
  funext z
  rfl

theorem hasFDerivAt_divergence {X : E3 → E3} {x : E3} (hX : DifferentiableAt ℝ (fderiv ℝ X) x) :
    HasFDerivAt (divergence X) (traceCLM.comp (fderiv ℝ (fderiv ℝ X) x)) x := by
  rw [divergence_eq_traceCLM]
  exact traceCLM.hasFDerivAt.comp x hX.hasFDerivAt

theorem hasFDerivAt_curl {X : E3 → E3} {x : E3} (hX : DifferentiableAt ℝ (fderiv ℝ X) x) :
    HasFDerivAt (curl X) (curlCLM.comp (fderiv ℝ (fderiv ℝ X) x)) x := by
  rw [curl_eq_curlCLM]
  exact curlCLM.hasFDerivAt.comp x hX.hasFDerivAt

/-! ### An oriented orthonormal frame -/

section Frame

variable {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0)
include ht hn htn

/-- The inner products of the frame `(t, n, t × n)`. -/
theorem frame_table :
    inner ℝ t t = 1 ∧ inner ℝ n n = 1 ∧ inner ℝ (cross t n) (cross t n) = 1 ∧
    inner ℝ t n = 0 ∧ inner ℝ n t = 0 ∧ inner ℝ t (cross t n) = 0 ∧
    inner ℝ (cross t n) t = 0 ∧ inner ℝ n (cross t n) = 0 ∧ inner ℝ (cross t n) n = 0 := by
  have h1 : inner ℝ t t = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have h2 : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h7 : inner ℝ (cross t n) t = (0 : ℝ) := inner_cross_self_left t n
  have h9 : inner ℝ (cross t n) n = (0 : ℝ) := inner_cross_self_right t n
  have h3 : inner ℝ (cross t n) (cross t n) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_cross_sq_eq, ht, hn, htn]
    norm_num
  refine ⟨h1, h2, h3, htn, ?_, ?_, h7, ?_, h9⟩
  · rw [real_inner_comm]; exact htn
  · rw [real_inner_comm]; exact h7
  · rw [real_inner_comm]; exact h9

/-- The trace in the frame. -/
theorem traceCLM_frame (M : E3 →L[ℝ] E3) :
    traceCLM M = inner ℝ (M t) t + inner ℝ (M n) n + inner ℝ (M (cross t n)) (cross t n) := by
  rw [traceCLM_apply, trace_frame M ht hn htn]

omit ht in
/-- The axial component of the curl in the frame. -/
theorem inner_curlCLM_frame (M : E3 →L[ℝ] E3) :
    inner ℝ (curlCLM M) t = inner ℝ (M n) (cross t n) - inner ℝ (M (cross t n)) n := by
  rw [← curl_frame M hn htn, inner_eq_sum3, curlCLM_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- The squared Frobenius norm in the frame is `tr (M* M)`. -/
theorem frobenius_frame (M : E3 →L[ℝ] E3) :
    inner ℝ (M t) (M t) + inner ℝ (M n) (M n) + inner ℝ (M (cross t n)) (M (cross t n)) =
      traceCLM ((ContinuousLinearMap.adjoint M).comp M) := by
  rw [traceCLM_frame ht hn htn]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

end Frame

theorem frobenius_frame_eq (M : E3 →L[ℝ] E3) {t n t' n' : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) (ht' : ‖t'‖ = 1) (hn' : ‖n'‖ = 1) (htn' : inner ℝ t' n' = 0) :
    inner ℝ (M t) (M t) + inner ℝ (M n) (M n) + inner ℝ (M (cross t n)) (M (cross t n)) =
      inner ℝ (M t') (M t') + inner ℝ (M n') (M n') +
        inner ℝ (M (cross t' n')) (M (cross t' n')) := by
  rw [frobenius_frame ht hn htn, frobenius_frame ht' hn' htn']

/-! ### Derivatives of applications and inner products -/

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `z ↦ G z a` is `w ↦ DG(x) w a`. -/
theorem fderiv_apply_const {G : E3 → E3 →L[ℝ] F} {x : E3} (hG : DifferentiableAt ℝ G x)
    (a w : E3) : fderiv ℝ (fun z => G z a) x w = fderiv ℝ G x w a := by
  rw [fderiv_clm_apply hG (differentiableAt_const a)]
  simp

theorem differentiableAt_apply_const {G : E3 → E3 →L[ℝ] F} {x : E3}
    (hG : DifferentiableAt ℝ G x) (a : E3) : DifferentiableAt ℝ (fun z => G z a) x :=
  hG.clm_apply (differentiableAt_const a)

/-- The derivative of `z ↦ ⟨G z a, c⟩` is `w ↦ ⟨DG(x) w a, c⟩`. -/
theorem fderiv_inner_apply_const {G : E3 → E3 →L[ℝ] E3} {x : E3} (hG : DifferentiableAt ℝ G x)
    (a c w : E3) :
    fderiv ℝ (fun z => inner ℝ (G z a) c) x w = inner ℝ (fderiv ℝ G x w a) c := by
  rw [fderiv_inner_apply ℝ (differentiableAt_apply_const hG a) (differentiableAt_const c),
    fderiv_apply_const hG]
  simp

end Calculus

/-- The second derivative of an inner product of two `C²` maps. -/
theorem fderiv_fderiv_inner {a b : E3 → E3} {x : E3} (ha : ContDiffAt ℝ 2 a x)
    (hb : ContDiffAt ℝ 2 b x) (u v : E3) :
    fderiv ℝ (fderiv ℝ (fun z => inner ℝ (a z) (b z))) x u v =
      inner ℝ (fderiv ℝ (fderiv ℝ a) x u v) (b x) + inner ℝ (fderiv ℝ a x v) (fderiv ℝ b x u) +
        inner ℝ (fderiv ℝ a x u) (fderiv ℝ b x v) +
        inner ℝ (a x) (fderiv ℝ (fderiv ℝ b) x u v) := by
  have ha' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ a z :=
    (ha.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hb' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ b z :=
    (hb.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hda : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdb : DifferentiableAt ℝ (fderiv ℝ b) x :=
    (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hab : ContDiffAt ℝ 2 (fun z => inner ℝ (a z) (b z)) x := ha.inner ℝ hb
  have hdab : DifferentiableAt ℝ (fderiv ℝ (fun z => inner ℝ (a z) (b z))) x :=
    (hab.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun z => fderiv ℝ (fun z => inner ℝ (a z) (b z)) z v) =ᶠ[𝓝 x]
      fun z => inner ℝ (a z) (fderiv ℝ b z v) + inner ℝ (fderiv ℝ a z v) (b z) := by
    filter_upwards [ha', hb'] with z hza hzb
    exact fderiv_inner_apply ℝ hza hzb v
  rw [← fderiv_apply_const hdab v u, he.fderiv_eq]
  have hav := differentiableAt_apply_const hda v
  have hbv := differentiableAt_apply_const hdb v
  have hax := ha.differentiableAt (by norm_num)
  have hbx := hb.differentiableAt (by norm_num)
  rw [fderiv_fun_add (hax.inner ℝ hbv) (hav.inner ℝ hbx), ContinuousLinearMap.add_apply,
    fderiv_inner_apply ℝ hax hbv, fderiv_inner_apply ℝ hav hbx, fderiv_apply_const hda,
    fderiv_apply_const hdb]
  ring

/-- Symmetry of a third derivative: if `Dβ(z)` is self-adjoint for `z` near `x` (as for a
gradient), then `⟨D²β(u, u), c⟩ = ⟨D²β(c, u), u⟩`. -/
theorem inner_fderiv_fderiv_symm {β : E3 → E3} {x : E3} (hβ : ContDiffAt ℝ ∞ β x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ a c : E3,
      inner ℝ (fderiv ℝ β z a) c = inner ℝ (fderiv ℝ β z c) a) (u c : E3) :
    inner ℝ (fderiv ℝ (fderiv ℝ β) x u u) c = inner ℝ (fderiv ℝ (fderiv ℝ β) x c u) u := by
  have hD : DifferentiableAt ℝ (fderiv ℝ β) x :=
    (hβ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have he : (fun z => inner ℝ (fderiv ℝ β z u) c) =ᶠ[𝓝 x]
      fun z => inner ℝ (fderiv ℝ β z c) u := hs.mono fun z hz => hz u c
  have h1 := congrArg (fun L : E3 →L[ℝ] ℝ => L u) he.fderiv_eq
  rw [fderiv_inner_apply_const hD, fderiv_inner_apply_const hD] at h1
  rw [h1, hβ.isSymmSndFDerivAt (by simp) u c]

end QS.ZeroMoment
