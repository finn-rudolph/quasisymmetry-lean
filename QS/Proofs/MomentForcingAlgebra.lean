module

public import QS.Defs.Space
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import QS.Proofs.ZeroMomentTraceCalculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.LinearCombination

/-! Algebra of a symmetric real 4-linear form on `E3`.

A 4-linear form is written in nested form `D a b c d`, as `fderiv` produces it. `IsSymmFour D`
asks for invariance under the three adjacent transpositions, which generate all permutations.
* `IsSymmFour.words`: on two vectors `Z, V` every word equals the sorted word with the same
  number of letters `V`.
* `IsSymmFour.diag_expand`: `D(uZ + vV)⁴ = Σ_j C(4, j) u^{4-j} v^j D(Z^{4-j} V^j)`.
* `IsSymmFour.coeffs`: if this diagonal is `24 (a u⁴ + 4b u³v + 6c u²v² + 4d uv³ + e v⁴)` for all
  real `u, v`, the five sorted words are `24a, ..., 24e`. Zero coefficients are allowed.
* `sum_frame_bilin_real`, `sum_frame_four`: `Σ_u G(u, u)` over an oriented orthonormal frame
  `(t, n, t × n)` does not depend on the frame, for a real bilinear `G`, in particular for
  `G(u, u') = D v u u' w`.
* `IsSymmFour.frame_sum`: with `D(·, ·, ·, T) = 0`, `N = k(Z + mV)` and `L = V/k`,
  `Σ_{u ∈ (T, N, L)} D v u u w = k² (D v Z Z w + 2m D v Z V w + m² D v V V w) + k⁻² D v V V w`.
* `IsSymmFour.forcing_V`, `IsSymmFour.forcing_Z`: the two quartic forcing contractions. -/

public section

-- Elaborating the written type `E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ` needs the topology of
-- continuous linear maps three levels deep, one pending synthesis more than the default allows.
set_option maxSynthPendingDepth 3

namespace QS.MomentForcing

/-- A real 4-linear form in nested form, invariant under the adjacent transpositions of its
arguments (hence fully symmetric). -/
structure IsSymmFour (D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) : Prop where
  swap01 : ∀ a b c d : E3, D a b c d = D b a c d
  swap12 : ∀ a b c d : E3, D a b c d = D a c b d
  swap23 : ∀ a b c d : E3, D a b c d = D a b d c

namespace IsSymmFour

variable {D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ} (hD : IsSymmFour D)
include hD

/-- The eleven unsorted words in two letters, each equal to its sorted word. -/
theorem words (Z V : E3) :
    D Z Z V Z = D Z Z Z V ∧ D Z V Z Z = D Z Z Z V ∧ D V Z Z Z = D Z Z Z V ∧
    D Z V Z V = D Z Z V V ∧ D Z V V Z = D Z Z V V ∧ D V Z Z V = D Z Z V V ∧
    D V Z V Z = D Z Z V V ∧ D V V Z Z = D Z Z V V ∧
    D V Z V V = D Z V V V ∧ D V V Z V = D Z V V V ∧ D V V V Z = D Z V V V := by
  have w1 : D Z Z V Z = D Z Z Z V := hD.swap23 Z Z V Z
  have w2 : D Z V Z Z = D Z Z Z V := (hD.swap12 Z V Z Z).trans w1
  have w3 : D V Z Z Z = D Z Z Z V := (hD.swap01 V Z Z Z).trans w2
  have w4 : D Z V Z V = D Z Z V V := hD.swap12 Z V Z V
  have w5 : D Z V V Z = D Z Z V V := (hD.swap23 Z V V Z).trans w4
  have w6 : D V Z Z V = D Z Z V V := (hD.swap01 V Z Z V).trans w4
  have w7 : D V Z V Z = D Z Z V V := (hD.swap01 V Z V Z).trans w5
  have w8 : D V V Z Z = D Z Z V V := (hD.swap12 V V Z Z).trans w7
  have w9 : D V Z V V = D Z V V V := hD.swap01 V Z V V
  have w10 : D V V Z V = D Z V V V := (hD.swap12 V V Z V).trans w9
  have w11 : D V V V Z = D Z V V V := (hD.swap23 V V V Z).trans w10
  exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩

/-- The diagonal on the span of two vectors, by multilinearity and symmetry. -/
theorem diag_expand (Z V : E3) (u v : ℝ) :
    D (u • Z + v • V) (u • Z + v • V) (u • Z + v • V) (u • Z + v • V) =
      u ^ 4 * D Z Z Z Z + 4 * u ^ 3 * v * D Z Z Z V + 6 * u ^ 2 * v ^ 2 * D Z Z V V +
        4 * u * v ^ 3 * D Z V V V + v ^ 4 * D V V V V := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := hD.words Z V
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
  ring

/-- Polarization of a binary quartic: the five sorted words from the diagonal. -/
theorem coeffs (Z V : E3) {a b c d e : ℝ}
    (h : ∀ u v : ℝ, D (u • Z + v • V) (u • Z + v • V) (u • Z + v • V) (u • Z + v • V) =
      24 * (a * u ^ 4 + 4 * b * u ^ 3 * v + 6 * c * u ^ 2 * v ^ 2 + 4 * d * u * v ^ 3 +
        e * v ^ 4)) :
    D Z Z Z Z = 24 * a ∧ D Z Z Z V = 24 * b ∧ D Z Z V V = 24 * c ∧ D Z V V V = 24 * d ∧
      D V V V V = 24 * e := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m := h 1 (-1)
  have h12 := h 1 2
  rw [hD.diag_expand] at h10 h01 h11 h1m h12
  norm_num at h10 h01 h11 h1m h12
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The frame sum in the frame `(T, N, L)` with `N = k(Z + mV)`, `L = V/k` and `T` killed by
the last slot. -/
theorem frame_sum {T N L Z V : E3} {k m : ℝ} (hT : ∀ a b c : E3, D a b c T = 0)
    (hN : N = k • (Z + m • V)) (hL : L = k⁻¹ • V) (v w : E3) :
    D v T T w + D v N N w + D v L L w =
      k ^ 2 * (D v Z Z w + 2 * m * D v Z V w + m ^ 2 * D v V V w) + (k ^ 2)⁻¹ * D v V V w := by
  have h0 : D v T T w = 0 := by rw [hD.swap23]; exact hT v T w
  have hs : D v V Z w = D v Z V w := hD.swap12 v V Z w
  rw [h0, hN, hL]
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [hs]
  have : (k ^ 2)⁻¹ = k⁻¹ * k⁻¹ := by rw [sq, mul_inv]
  rw [this]
  ring

/-- Direction `V`: `Σ_u D(V, u, u, V) = 24 w (c + 2dm + e(m² + w⁻²))`, `w = k²`. -/
theorem forcing_V {T N L Z V : E3} {k m : ℝ} (hk : k ≠ 0) (hT : ∀ a b c : E3, D a b c T = 0)
    (hN : N = k • (Z + m • V)) (hL : L = k⁻¹ • V) {c d e : ℝ} (hc : D Z Z V V = 24 * c)
    (hd : D Z V V V = 24 * d) (he : D V V V V = 24 * e) :
    D V T T V + D V N N V + D V L L V =
      24 * (k ^ 2 * (c + 2 * d * m + e * (m ^ 2 + ((k ^ 2)⁻¹) ^ 2))) := by
  obtain ⟨-, -, -, -, -, w6, -, -, w9, -, -⟩ := hD.words Z V
  rw [hD.frame_sum hT hN hL, w6, w9, hc, hd, he]
  field_simp
  ring

/-- Direction `Z`: `Σ_u D(Z, u, u, V) = 24 w (b + 2cm + d(m² + w⁻²))`, `w = k²`. -/
theorem forcing_Z {T N L Z V : E3} {k m : ℝ} (hk : k ≠ 0) (hT : ∀ a b c : E3, D a b c T = 0)
    (hN : N = k • (Z + m • V)) (hL : L = k⁻¹ • V) {b c d : ℝ} (hb : D Z Z Z V = 24 * b)
    (hc : D Z Z V V = 24 * c) (hd : D Z V V V = 24 * d) :
    D Z T T V + D Z N N V + D Z L L V =
      24 * (k ^ 2 * (b + 2 * c * m + d * (m ^ 2 + ((k ^ 2)⁻¹) ^ 2))) := by
  rw [hD.frame_sum hT hN hL, hb, hc, hd]
  field_simp
  ring

end IsSymmFour

/-- `Σ_u G(u, u)` over an oriented orthonormal frame `(t, n, t × n)` does not depend on the
frame, for a real bilinear form `G` (the trace of the operator `u ↦ G(u, ·)^♯`). -/
theorem sum_frame_bilin_real (G : E3 →L[ℝ] E3 →L[ℝ] ℝ) {t n t' n' : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (ht' : ‖t'‖ = 1) (hn' : ‖n'‖ = 1)
    (htn' : inner ℝ t' n' = 0) :
    G t t + G n n + G (cross t n) (cross t n) =
      G t' t' + G n' n' + G (cross t' n') (cross t' n') := by
  let J : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A : E3 →L[ℝ] E3 := J.comp G
  have key : ∀ u v : E3, inner ℝ (A u) v = G u v := by
    intro u v
    show inner ℝ ((InnerProductSpace.toDual ℝ E3).symm (G u)) v = _
    rw [InnerProductSpace.toDual_symm_apply]
  have h1 := ZeroMoment.traceCLM_frame ht hn htn A
  have h2 := ZeroMoment.traceCLM_frame ht' hn' htn' A
  rw [key, key, key] at h1 h2
  rw [← h1, ← h2]

/-- The middle-slot trace `Σ_u D v u u w` of a 4-linear form does not depend on the oriented
orthonormal frame. -/
theorem sum_frame_four (D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (v w : E3)
    {t n t' n' : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (ht' : ‖t'‖ = 1)
    (hn' : ‖n'‖ = 1) (htn' : inner ℝ t' n' = 0) :
    D v t t w + D v n n w + D v (cross t n) (cross t n) w =
      D v t' t' w + D v n' n' w + D v (cross t' n') (cross t' n') w :=
  sum_frame_bilin_real
    ((ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w)).comp (D v))
    ht hn htn ht' hn' htn'

end QS.MomentForcing
