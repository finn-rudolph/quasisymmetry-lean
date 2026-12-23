module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentTraceCore
import QS.Proofs.ZeroMomentTraceCalculus
import QS.Proofs.ZeroMomentTraceField
import QS.Proofs.ZeroMomentCurve
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFields
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The trace identity on the core, `4E' = Vλ`.

For a one-turn magnetic parametrization `η` of the unit-strength core and the frame
`(T, N, L)` of `η` at a fixed `l`, put `Q = tr (DB)² + Σ_u |DB u|²` (`traceSq`, `frobFrame`).
* `traceSq_param`, `frobFrame_param`: along the whole core, in the moving frame at `l'`
  (`traceCLM_frame`, `frobenius_frame_eq`) and with the matrix of `DB` there,
  `Q(η l') = 4E(l') + 3w(l')`, where `E = x² + y² + w/4`, `w = k²`, `x = k'/k`,
  `y = τ - λ₀/2`.
* `fderiv_trace_param` (`ZeroMomentTraceCore`): `dQ(B) = 6k²x + Vλ` at `η l`.
* `trace_identity`: since `w' = 2k k' = 2k²x`, `4E' = dQ(B) - 3w' = Vλ`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

section Curve

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include H hη hlam

/-- `tr (DB)² = 2w + 2x² - 2τ(λ₀ - τ)` along the core. -/
theorem traceSq_param (l : ℝ) :
    traceSq B (η l) = 2 * Frenet.curvature η l ^ 2 + 2 * xf η l ^ 2 -
      2 * Frenet.torsion η l * (lam - Frenet.torsion η l) := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  rw [← (frame_sums_param H hη hlam l).1, traceSq,
    traceCLM_frame (hu l) (Frenet3.norm_normal hk l) (Frenet3.inner_tangent_normal hs hu hk l),
    ← Frenet3.binormal_eq]
  rfl

/-- `Σ_u |DB u|² = 2w + 2x² + τ² + (λ₀ - τ)²` along the core, for any fixed frame `(t, n)`. -/
theorem frobFrame_param {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0)
    (l : ℝ) :
    frobFrame B t n (η l) = 2 * Frenet.curvature η l ^ 2 + 2 * xf η l ^ 2 +
      Frenet.torsion η l ^ 2 + (lam - Frenet.torsion η l) ^ 2 := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  rw [← (frame_sums_param H hη hlam l).2.1, frobFrame,
    frobenius_frame_eq (fderiv ℝ B (η l)) ht hn htn (hu l) (Frenet3.norm_normal hk l)
      (Frenet3.inner_tangent_normal hs hu hk l), ← Frenet3.binormal_eq]

/-- The trace identity on the core, `4E' = Vλ` along `η`, for `E = x² + y² + w/4`. -/
theorem trace_identity (l : ℝ) :
    4 * deriv (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4) l =
      Moments.Vlambda B (η l) := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  have hxU := H.subset hx
  have hBz : ContDiffAt ℝ ∞ B (η l) := contDiffAt_of_on hE hE.field_smooth hxU
  have hdD : DifferentiableAt ℝ (fderiv ℝ B) (η l) :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  set t := deriv η l with ht_def
  set n := Frenet.normal η l with hn_def
  have ht : ‖t‖ = 1 := hu l
  have hn : ‖n‖ = 1 := Frenet3.norm_normal hk l
  have htn : inner ℝ t n = 0 := Frenet3.inner_tangent_normal hs hu hk l
  -- `Q = tr (DB)² + Σ_u |DB u|²` along the core
  have hQ : ∀ l', traceSq B (η l') + frobFrame B t n (η l') =
      4 * (Moments.r (xf η) (yf η lam) l' + wf η l' / 4) + 3 * wf η l' := by
    intro l'
    rw [traceSq_param H hη hlam l', frobFrame_param H hη hlam ht hn htn l']
    simp only [Moments.r, wf, yf]
    ring
  -- differentiability
  have hd1 : DifferentiableAt ℝ (traceSq B) (η l) :=
    traceCLM.differentiableAt.comp (η l) (hdD.clm_comp hdD)
  have hdu : ∀ u : E3, DifferentiableAt ℝ (fun z => fderiv ℝ B z u) (η l) :=
    fun u => differentiableAt_apply_const hdD u
  have hi : ∀ u : E3,
      DifferentiableAt ℝ (fun z => inner ℝ (fderiv ℝ B z u) (fderiv ℝ B z u)) (η l) :=
    fun u => (hdu u).inner ℝ (hdu u)
  have hd2 : DifferentiableAt ℝ (frobFrame B t n) (η l) :=
    ((hi t).fun_add (hi n)).fun_add (hi (cross t n))
  have hQd : HasFDerivAt (fun z => traceSq B z + frobFrame B t n z)
      (fderiv ℝ (traceSq B) (η l) + fderiv ℝ (frobFrame B t n) (η l)) (η l) :=
    hd1.hasFDerivAt.fun_add hd2.hasFDerivAt
  have hder := hQd.comp_hasDerivAt l (hη.hasDerivAt l)
  simp only [add_apply] at hder
  rw [fderiv_trace_param H hη hlam l] at hder
  -- `w' = 2kk'`
  have hkd : HasDerivAt (Frenet.curvature η) (deriv (Frenet.curvature η) l) l :=
    ((contDiff_curvature hs hk).differentiable (by simp) l).hasDerivAt
  have hw : HasDerivAt (wf η)
      (2 * Frenet.curvature η l * deriv (Frenet.curvature η) l) l := by
    have h := hkd.pow 2
    have e : wf η = Frenet.curvature η ^ 2 := by
      funext y
      simp [wf]
    rw [e]
    convert h using 1
    norm_num
  -- `E = (Q - 3w)/4`
  have hEq : (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4) =
      fun l' => ((traceSq B (η l') + frobFrame B t n (η l')) - 3 * wf η l') / 4 := by
    funext l'
    rw [hQ l']
    ring
  have hEd : HasDerivAt (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4)
      ((6 * Frenet.curvature η l ^ 2 * xf η l + Moments.Vlambda B (η l) -
        3 * (2 * Frenet.curvature η l * deriv (Frenet.curvature η) l)) / 4) l := by
    rw [hEq]
    exact (hder.sub (hw.const_mul 3)).div_const 4
  rw [hEd.deriv]
  have hk0 := (hk l).ne'
  simp only [xf]
  field_simp
  ring

end Curve

end QS.ZeroMoment
