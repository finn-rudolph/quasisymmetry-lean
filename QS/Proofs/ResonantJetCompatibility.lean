module

public import QS.Proofs.ResonantJetTransverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination

/-! Differential compatibility in `ResonantAzimuthal`. Commutation on `K` gives
the two binormal variations. Jacobi for `T,V,K` then couples them to the
variation of twist. The calculation uses the unscaled `K`. -/

public section

namespace QS.ResonantBand.JetFrame

open InnerProductSpace Filter Topology VectorField
open scoped ContDiff

variable {W : Set E3} {T K V : E3 → E3} {w x τ l : E3 → ℝ}
  (j : JetFrame W T K V w x τ l) {z : E3}

include j

theorem bSmooth : ContDiffOn ℝ ∞ (coefB T x τ) W :=
  (j.primeSmooth j.τSmooth).neg.sub ((contDiffOn_const.mul j.xSmooth).mul j.τSmooth)

theorem qSmooth : ContDiffOn ℝ ∞ (coefQ T x τ) W :=
  ((j.primeSmooth j.xSmooth).add (j.xSmooth.pow 2)).sub (j.τSmooth.pow 2)

theorem hSmooth : ContDiffOn ℝ ∞ (coefH T w x τ l) W :=
  (((j.wSmooth.sub (j.primeSmooth j.xSmooth)).add (j.xSmooth.pow 2)).add
    (contDiffOn_const.mul (j.τSmooth.pow 2))).sub ((contDiffOn_const.mul j.lSmooth).mul j.τSmooth)

private theorem w_deriv (hz : z ∈ W) (U : E3 → E3) :
    D U w z = 2 * inner ℝ (K z) (fderiv ℝ K z (U z)) := by
  rw [D, j.wEq, (j.dk hz).hasFDerivAt.norm_sq.fderiv]
  simp

theorem tw (hz : z ∈ W) : D T w z = 2 * w z * x z := by
  have hkt : inner ℝ (K z) (T z) = 0 := by rw [real_inner_comm, j.orth z hz]
  rw [j.w_deriv hz, j.tK z hz]
  simp only [inner_add_right, inner_smul_right, hkt, j.k_dot_k, j.k_dot_v]
  ring

theorem vw (hz : z ∈ W) : D V w z = 2 * w z * coefB T x τ z := by
  have hkt : inner ℝ (K z) (T z) = 0 := by rw [real_inner_comm, j.orth z hz]
  rw [j.w_deriv hz, j.vK z hz]
  simp only [inner_add_right, inner_smul_right, hkt, j.k_dot_k, j.k_dot_v]
  ring

/-- The two transverse components of `∇_V ∇_T K = ∇_T ∇_V K`.
Neither needs an assumption on twist. -/
theorem binormal (hz : z ∈ W) :
    D V x z = D T (coefB T x τ) z ∧
    D V τ z = D T (coefQ T x τ) z + w z * x z := by
  have e := j.commute hz j.kSmooth
  have left := j.diff₃ hz V (F := fun u => fderiv ℝ K u (T u))
    (j.diff j.wSmooth hz).fun_neg (j.diff j.xSmooth hz) (j.diff j.τSmooth hz) j.tK
  have right := j.diff₃ hz T (F := fun u => fderiv ℝ K u (V u))
    ((j.diff j.wSmooth hz).fun_mul (j.diff j.τSmooth hz))
    (j.diff j.bSmooth hz) (j.diff j.qSmooth hz) j.vK
  rw [left, right, j.vT z hz, j.vK z hz, j.vV z hz, j.tT z hz, j.tK z hz, j.tV z hz] at e
  constructor
  · have ek := congrArg (fun u => inner ℝ u (K z)) e
    have hvk : inner ℝ (V z) (K z) = 0 := by rw [real_inner_comm, j.k_dot_v]
    simp only [inner_add_left, real_inner_smul_left, j.k_dot_k, j.orth z hz, hvk] at ek
    apply mul_right_cancel₀ (j.wNe z hz)
    linear_combination ek
  · have ev := congrArg (fun u => inner ℝ u (V z)) e
    simp only [inner_add_left, real_inner_smul_left, j.v_dot_v hz, j.t_dot_v, j.k_dot_v] at ev
    apply mul_right_cancel₀ (j.wNe z hz)
    linear_combination ev

private theorem jacobi (hz : z ∈ W) :
    lieBracket ℝ T (lieBracket ℝ V K) z = lieBracket ℝ V (lieBracket ℝ T K) z := by
  have htv : lieBracket ℝ T V =ᶠ[𝓝 z] (0 : E3 → E3) :=
    eventually_of_mem (j.isOpen.mem_nhds hz) fun _ hu => j.tv_zero hu
  have hk : K =ᶠ[𝓝 z] K := EventuallyEq.rfl
  have hw := j.isOpen.mem_nhds hz
  rw [leibniz_identity_lieBracket (by simp) (j.tSmooth.contDiffAt hw)
    (j.vSmooth.contDiffAt hw) (j.kSmooth.contDiffAt hw),
    htv.lieBracket_vectorField_eq hk, lieBracket_zero_left, Pi.zero_apply, zero_add]

/-- The `V` component of Jacobi with `K` unscaled. -/
theorem twist_variation (hl : ∀ u ∈ W, D T l u = 0) (hz : z ∈ W) :
    D V l z = 2 * D V τ z - 2 * coefB T x τ z * (2 * τ z - l z) +
      2 * x z * (coefQ T x τ z - coefH T w x τ l z) -
      (D T (coefQ T x τ) z - D T (coefH T w x τ l) z) := by
  have e := j.jacobi hz
  have left := j.bracket₃ hz T (F := lieBracket ℝ V K)
    ((j.diff j.wSmooth hz).fun_mul (j.diff j.lSmooth hz))
    ((j.diff j.bSmooth hz).const_mul 2)
    ((j.diff j.qSmooth hz).fun_sub (j.diff j.hSmooth hz)) (j.vk_bracket hl)
  have right := j.bracket₃ hz V (F := lieBracket ℝ T K)
    (j.diff j.wSmooth hz).fun_neg ((j.diff j.xSmooth hz).const_mul 2)
    (((j.diff j.τSmooth hz).const_mul 2).fun_sub (j.diff j.lSmooth hz)) j.tk_bracket
  rw [left, right, lieBracket_self, lieBracket_self, Pi.zero_apply, j.tv_zero hz, j.vt_zero hz,
    j.tk_bracket z hz, j.vk_bracket hl z hz] at e
  have ev := congrArg (fun u => inner ℝ u (V z)) e
  simp only [inner_add_left, real_inner_smul_left, j.v_dot_v hz, j.t_dot_v, j.k_dot_v,
    inner_zero_left, mul_zero, zero_add, add_zero] at ev
  have dc : D V (fun u => 2 * τ u - l u) z = 2 * D V τ z - D V l z := by
    rw [D, fderiv_fun_sub ((j.diff j.τSmooth hz).const_mul 2) (j.diff j.lSmooth hz),
      ((j.diff j.τSmooth hz).hasFDerivAt.const_mul 2).fderiv]
    rfl
  have dd : D T (fun u => coefQ T x τ u - coefH T w x τ l u) z =
      D T (coefQ T x τ) z - D T (coefH T w x τ l) z := by
    rw [D, fderiv_fun_sub (j.diff j.qSmooth hz) (j.diff j.hSmooth hz)]
    rfl
  rw [dc, dd] at ev
  apply mul_right_cancel₀ (j.wNe z hz)
  linear_combination ev

end QS.ResonantBand.JetFrame
