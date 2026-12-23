module

public import QS.Proofs.MomentForcingAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import QS.Proofs.ZeroMomentJets
import QS.Proofs.ZeroMomentTraceCalculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Mul

/-! Third-order jets at a point where one factor is flat.

* `iteratedFDeriv_three_bilin_flat`: for a bilinear `L` and `f` whose jets of orders `0, 1, 2`
  vanish at `x`, `D³(L(f, g))(x) = D³(L(f, g(x)))(x)` (Mathlib's Leibniz bound: every other term
  has a vanishing factor).
* `iteratedFDeriv_three_mul_flat`: `D³(f g)(x) = g(x) D³f(x)`.
* `iteratedFDeriv_three_apply_flat`: if the jets of `Ψ` of orders one to three vanish at `x`,
  `D³(dΨ(Y))(x)(a, b, c) = D⁴Ψ(x)(a, b, c, Y x)`.
* `isSymmFour_fderiv`: the fourth derivative of a smooth function on an open set is symmetric
  (swaps of the slots `0 1` and `1 2`, and the swap `2 3` from the symmetry of the second
  derivative near `x`).
* `fderiv_frame_trace`: the derivative of `z ↦ Σ_u D²f(z)(u, u)` is `Σ_u D³f(x)(v, u, u)`. -/

public section

namespace QS.MomentForcing

open scoped ContDiff Topology
open Set Filter

variable {W : Set E3}

/-- `D³G(x)(m) = d(d(dG))(x) m₀ m₁ m₂` for a map into any normed space. -/
theorem iteratedFDeriv_three_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E3 → F} {x : E3} (m : Fin 3 → E3) :
    iteratedFDeriv ℝ 3 G x m = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

/-- The Leibniz rule for the third derivative at a point where the first factor vanishes with
its first and second derivatives: only the term with all derivatives on that factor remains. -/
theorem iteratedFDeriv_three_bilin_flat {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) (hW : IsOpen W) {f : E3 → F} {g : E3 → G}
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) {x : E3} (hx : x ∈ W)
    (hflat : ∀ j : ℕ, j ≤ 2 → iteratedFDeriv ℝ j f x = 0) :
    iteratedFDeriv ℝ 3 (fun y => L (f y) (g y)) x =
      iteratedFDeriv ℝ 3 (fun y => L (f y) (g x)) x := by
  have hβ : ContDiffOn ℝ ∞ (fun y => g y - g x) W := hg.sub contDiffOn_const
  have hb := L.norm_iteratedFDerivWithin_le_of_bilinear hf hβ hW.uniqueDiffOn hx (n := 3)
    (by simp)
  rw [iteratedFDerivWithin_of_isOpen 3 hW hx] at hb
  have hz : ∀ i, i ≤ 2 → ‖iteratedFDerivWithin ℝ i f W x‖ = 0 := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hW hx, hflat i hi, norm_zero]
  have h3 : ‖iteratedFDerivWithin ℝ 0 (fun y => g y - g x) W x‖ = 0 := by
    rw [norm_iteratedFDerivWithin_zero, sub_self, norm_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz 0 (by omega), hz 1 (by omega),
    hz 2 (by omega), h3] at hb
  simp only [mul_zero, zero_mul, add_zero] at hb
  have h0 : iteratedFDeriv ℝ 3 (fun y => L (f y) (g y - g x)) x = 0 := norm_le_zero_iff.1 hb
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hW.mem_nhds hx)
  have hgx : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hW.mem_nhds hx)
  have hsplit : (fun y => L (f y) (g y)) =
      (fun y => L (f y) (g x)) + (fun y => L (f y) (g y - g x)) := by
    funext y
    simp [map_sub]
  have h1 : ContDiffAt ℝ 3 (fun y => L (f y) (g x)) x :=
    ((L.contDiff.contDiffAt.comp x hfx).clm_apply contDiffAt_const).of_le (by simp)
  have h2 : ContDiffAt ℝ 3 (fun y => L (f y) (g y - g x)) x :=
    ((L.contDiff.contDiffAt.comp x hfx).clm_apply (hgx.sub contDiffAt_const)).of_le (by simp)
  rw [hsplit, iteratedFDeriv_add_apply h1 h2, h0, add_zero]

/-- `D³(f g)(x) = g(x) D³f(x)` where `f` vanishes with its first two derivatives. -/
theorem iteratedFDeriv_three_mul_flat (hW : IsOpen W) {f g : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f W)
    (hg : ContDiffOn ℝ ∞ g W) {x : E3} (hx : x ∈ W)
    (hflat : ∀ j : ℕ, j ≤ 2 → iteratedFDeriv ℝ j f x = 0) :
    iteratedFDeriv ℝ 3 (fun y => f y * g y) x = g x • iteratedFDeriv ℝ 3 f x := by
  have h := iteratedFDeriv_three_bilin_flat (ContinuousLinearMap.mul ℝ ℝ) hW hf hg hx hflat
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h]
  have e : (fun y => f y * g x) = fun y => g x • f y := by
    funext y
    rw [smul_eq_mul, mul_comm]
  rw [e, iteratedFDeriv_const_smul_apply' ((hf.contDiffAt (hW.mem_nhds hx)).of_le (by simp))]

/-- `D³(dΨ(Y))(x)(a, b, c) = D⁴Ψ(x)(a, b, c, Y x)` where the jets of orders one to three of `Ψ`
vanish at `x`. -/
theorem iteratedFDeriv_three_apply_flat (hW : IsOpen W) {Ψ : E3 → ℝ} {Y : E3 → E3}
    (hΨ : ContDiffOn ℝ ∞ Ψ W) (hY : ContDiffOn ℝ ∞ Y W) {x : E3} (hx : x ∈ W)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → iteratedFDeriv ℝ j Ψ x = 0) (a b c : E3) :
    iteratedFDeriv ℝ 3 (fun y => fderiv ℝ Ψ y (Y y)) x ![a, b, c] =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x a b c (Y x) := by
  have hG : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hflat : ∀ j : ℕ, j ≤ 2 → iteratedFDeriv ℝ j (fderiv ℝ Ψ) x = 0 := by
    intro j hj
    rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, hjet (j + 1) (by omega) (by omega),
      norm_zero]
  have h := iteratedFDeriv_three_bilin_flat (ContinuousLinearMap.id ℝ (E3 →L[ℝ] ℝ)) hW hG hY hx
    hflat
  simp only [ContinuousLinearMap.id_apply] at h
  have happ := iteratedFDerivWithin_clm_apply_const_apply hW.uniqueDiffOn hG (i := 3) (by simp)
    hx (u := Y x) (m := ![a, b, c])
  rw [iteratedFDerivWithin_of_isOpen 3 hW hx, iteratedFDerivWithin_of_isOpen 3 hW hx] at happ
  rw [h, happ, iteratedFDeriv_three_apply]
  rfl

/-- `d(z ↦ G z c)(x) a = dG(x) a c`, twice: the second derivative of a slice. -/
theorem fderiv_fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E3 → E3 →L[ℝ] F} {x : E3} (hG : ContDiffAt ℝ 2 G x) (a b c : E3) :
    fderiv ℝ (fderiv ℝ (fun y => G y c)) x a b = fderiv ℝ (fderiv ℝ G) x a b c := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : ContDiffAt ℝ 2 (fun y => G y c) x := hG.clm_apply contDiffAt_const
  have hdc : DifferentiableAt ℝ (fderiv ℝ (fun y => G y c)) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun y => fderiv ℝ (fun y => G y c) y b) =ᶠ[𝓝 x] fun y => fderiv ℝ G y b c := by
    filter_upwards [hd] with y hy
    exact ZeroMoment.fderiv_apply_const hy c b
  rw [← ZeroMoment.fderiv_apply_const hdc b a, he.fderiv_eq,
    ZeroMoment.fderiv_apply_const (ZeroMoment.differentiableAt_apply_const hdd b) c a,
    ZeroMoment.fderiv_apply_const hdd b a]

/-- The fourth derivative of a smooth function on an open set is symmetric. -/
theorem isSymmFour_fderiv (hW : IsOpen W) {Ψ : E3 → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ W) {x : E3}
    (hx : x ∈ W) : IsSymmFour (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x) where
  swap01 a b c d := ZeroMoment.fderiv_four_swap01 (hΨ.contDiffAt (hW.mem_nhds hx)) a b c d
  swap12 a b c d := by
    have h := ZeroMoment.iteratedFDeriv_four_swap12 hW hΨ hx ![a, b, c, d]
    rw [ZeroMoment.iteratedFDeriv_four_eq, ZeroMoment.iteratedFDeriv_four_eq] at h
    exact h
  swap23 a b c d := by
    -- `D⁴Ψ(x) a b c d = d²φ(x) a b` for `φ = D²Ψ(·) c d`, and `φ` is symmetric in `c, d` near `x`
    have hG2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ Ψ)) W :=
      (hΨ.fderiv_of_isOpen hW (m := ∞) (by simp)).fderiv_of_isOpen hW (m := ∞) (by simp)
    have hG2x : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ Ψ)) x :=
      (hG2.contDiffAt (hW.mem_nhds hx)).of_le (by simp)
    have slice : ∀ c d : E3, fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ Ψ) y c d)) x a b =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ))) x a b c d := fun c d =>
      (fderiv_fderiv_slice (G := fun y => fderiv ℝ (fderiv ℝ Ψ) y c)
          (hG2x.clm_apply contDiffAt_const) a b d).trans
        (congrArg (fun T : E3 →L[ℝ] ℝ => T d) (fderiv_fderiv_slice hG2x a b c))
    have hev : (fun y => fderiv ℝ (fderiv ℝ Ψ) y c d) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (fderiv ℝ Ψ) y d c := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact (hΨ.contDiffAt (hW.mem_nhds hy)).isSymmSndFDerivAt (by simp) c d
    rw [← slice c d, ← slice d c, hev.fderiv.fderiv_eq]

/-- The derivative of the frame sum of a second derivative. -/
theorem fderiv_frame_trace {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 3 f x) (t n c v : E3) :
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z t t + fderiv ℝ (fderiv ℝ f) z n n +
        fderiv ℝ (fderiv ℝ f) z c c) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v t t + fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v n n +
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v c c := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hu : ∀ u : E3, DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ f) z u u) x := fun u =>
    ZeroMoment.differentiableAt_apply_const (ZeroMoment.differentiableAt_apply_const hd u) u
  have he : ∀ u : E3, fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z u u) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u u := fun u => by
    rw [ZeroMoment.fderiv_apply_const (ZeroMoment.differentiableAt_apply_const hd u),
      ZeroMoment.fderiv_apply_const hd]
  rw [fderiv_fun_add ((hu t).fun_add (hu n)) (hu c), fderiv_fun_add (hu t) (hu n)]
  simp only [add_apply]
  rw [he, he, he]

end QS.MomentForcing
