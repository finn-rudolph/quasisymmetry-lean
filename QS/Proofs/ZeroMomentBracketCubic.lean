module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import QS.Lib.Vector3
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentBracketCross
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Cubic bounds and second-order flatness at a point.

General tools for the bracket, trace and moment proofs of `ZeroHessianMoments`:
* `FlatTwo h x`: `h x = 0` and `Dh(x) = 0` ("`h = O₂` at `x`"). It is preserved by sums,
  by eventual equality, and by any continuous bilinear map with one flat and one differentiable
  argument (`FlatTwo.bilin_left`, `FlatTwo.bilin_right`); instances for `•`, `×` and the
  application of an operator field.
* `cubic_scalar`: a smooth `f` with `|f y| ≤ C‖y - x‖³` near `x` has `f x = 0`, `Df(x) = 0` and
  `D²f(x) = 0`, i.e. `FlatTwo f x` and `FlatTwo (fderiv f) x`. The proof follows
  `fderiv_fderiv_zero_of_cubic` (`ZeroMomentSecondOrder`), repeated here because that module
  imports `ZeroMomentPhysics`.
* `cubic_vec`: the same for `ρ : E3 → E3` with `‖ρ y‖ ≤ C‖y - x‖³`, componentwise. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-! ### Flatness to second order -/

section Flat

variable {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- `h` and its first derivative vanish at `x`. -/
structure FlatTwo (h : E3 → F) (x : E3) : Prop where
  zero : h x = 0
  hasFDerivAt : HasFDerivAt h (0 : E3 →L[ℝ] F) x

namespace FlatTwo

variable {h k : E3 → F} {x : E3}

theorem differentiableAt (hh : FlatTwo h x) : DifferentiableAt ℝ h x :=
  hh.hasFDerivAt.differentiableAt

theorem fderiv_eq (hh : FlatTwo h x) : fderiv ℝ h x = 0 := hh.hasFDerivAt.fderiv

theorem add (hh : FlatTwo h x) (hk : FlatTwo k x) : FlatTwo (fun z => h z + k z) x :=
  ⟨by simp [hh.zero, hk.zero], by
    have hd := hh.hasFDerivAt.fun_add hk.hasFDerivAt
    rw [add_zero] at hd
    exact hd⟩

theorem sub (hh : FlatTwo h x) (hk : FlatTwo k x) : FlatTwo (fun z => h z - k z) x :=
  ⟨by simp [hh.zero, hk.zero], by
    have hd := hh.hasFDerivAt.fun_sub hk.hasFDerivAt
    rw [sub_zero] at hd
    exact hd⟩

theorem congr (hh : FlatTwo h x) (he : k =ᶠ[𝓝 x] h) : FlatTwo k x :=
  ⟨he.eq_of_nhds.trans hh.zero, hh.hasFDerivAt.congr_of_eventuallyEq he⟩

/-- A continuous bilinear map of a differentiable and a flat argument is flat. -/
theorem bilin_right (L : G →L[ℝ] F →L[ℝ] K) {a : E3 → G} (ha : DifferentiableAt ℝ a x)
    (hh : FlatTwo h x) : FlatTwo (fun z => L (a z) (h z)) x := by
  refine ⟨by simp [hh.zero], ?_⟩
  have hd := L.hasFDerivAt_of_bilinear ha.hasFDerivAt hh.hasFDerivAt
  rw [hh.zero] at hd
  simpa using hd

/-- A continuous bilinear map of a flat and a differentiable argument is flat. -/
theorem bilin_left (L : F →L[ℝ] G →L[ℝ] K) {a : E3 → G} (hh : FlatTwo h x)
    (ha : DifferentiableAt ℝ a x) : FlatTwo (fun z => L (h z) (a z)) x := by
  refine ⟨by simp [hh.zero], ?_⟩
  have hd := L.hasFDerivAt_of_bilinear hh.hasFDerivAt ha.hasFDerivAt
  rw [hh.zero] at hd
  simpa using hd

theorem smul {c : E3 → ℝ} (hc : FlatTwo c x) {a : E3 → F} (ha : DifferentiableAt ℝ a x) :
    FlatTwo (fun z => c z • a z) x := by
  simpa using hc.bilin_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) ha

theorem cross_right {a b : E3 → E3} (ha : DifferentiableAt ℝ a x) (hb : FlatTwo b x) :
    FlatTwo (fun z => cross (a z) (b z)) x := by
  simpa using hb.bilin_right crossBilin ha

/-- `A(z) b(z)` with `A` differentiable and `b` flat. -/
theorem clm_apply_right {A : E3 → G →L[ℝ] F} {b : E3 → G} (hA : DifferentiableAt ℝ A x)
    (hb : FlatTwo b x) : FlatTwo (fun z => A z (b z)) x := by
  simpa using hb.bilin_right (ContinuousLinearMap.id ℝ (G →L[ℝ] F)) hA

/-- `A(z) b(z)` with `A` flat and `b` differentiable. -/
theorem clm_apply_left {A : E3 → G →L[ℝ] F} {b : E3 → G} (hA : FlatTwo A x)
    (hb : DifferentiableAt ℝ b x) : FlatTwo (fun z => A z (b z)) x := by
  simpa using hA.bilin_left (ContinuousLinearMap.id ℝ (G →L[ℝ] F)) hb

/-- The image of a flat map under a fixed continuous linear map is flat. -/
theorem clm_comp (L : F →L[ℝ] G) (hh : FlatTwo h x) : FlatTwo (fun z => L (h z)) x :=
  ⟨by simp [hh.zero], by
    have hd := L.hasFDerivAt.comp x hh.hasFDerivAt
    rw [ContinuousLinearMap.comp_zero] at hd
    exact hd⟩

/-- The gradient of a function whose derivative is flat is flat. -/
theorem gradient {f : E3 → ℝ} (hf : FlatTwo (fderiv ℝ f) x) : FlatTwo (gradient f) x := by
  let J : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact hf.clm_comp J

end FlatTwo

end Flat

/-! ### Cubic bounds -/

/-- A smooth function bounded by `C‖y - x‖³` near `x` has zero second derivative at `x`
(see also `fderiv_fderiv_zero_of_cubic`). -/
theorem cubic_fderiv_fderiv {f : E3 → ℝ} {x : E3} {U W : Set E3} (hU : IsOpen U)
    (hxU : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hW : W ∈ 𝓝 x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ W, |f y| ≤ C * ‖y - x‖ ^ 3) :
    fderiv ℝ (fderiv ℝ f) x = 0 := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hxU)
  have hd1 : fderiv ℝ f x = 0 := (hasFDerivAt_zero_of_cubic hW hC hb).fderiv
  have hf0 : f x = 0 := by
    have := hb x (mem_of_mem_nhds hW)
    simp only [sub_self, norm_zero] at this
    norm_num at this
    exact this
  have hD2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hfx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  -- the diagonal vanishes
  have hdiag : ∀ h : E3, fderiv ℝ (fderiv ℝ f) x h h = 0 := by
    intro h
    set Q := fderiv ℝ (fderiv ℝ f) x h h with hQ
    have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • h) h t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hpc : Continuous (fun t : ℝ => x + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hUt : {t : ℝ | x + t • h ∈ U} ∈ 𝓝 (0 : ℝ) :=
      hpc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
    have hWt : {t : ℝ | x + t • h ∈ W} ∈ 𝓝 (0 : ℝ) :=
      hpc.continuousAt.preimage_mem_nhds (by simpa using hW)
    set g : ℝ → ℝ := fun t => f (x + t • h) with hg
    set g' : ℝ → ℝ := fun t => fderiv ℝ f (x + t • h) h with hg'
    have hgd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hUt] with t ht
      have hdt : DifferentiableAt ℝ f (x + t • h) :=
        (hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
      exact hdt.hasFDerivAt.comp_hasDerivAt t (hp t)
    have hg'd : HasDerivAt g' Q 0 := by
      have h1 := (hD2.comp_hasDerivAt_of_eq 0 (hp 0) (by simp)).clm_apply (hasDerivAt_const 0 h)
      refine h1.congr_deriv ?_
      simp [hQ]
    have hg'0 : g' 0 = 0 := by simp [hg', hd1]
    have hg0 : g 0 = 0 := by simp [hg, hf0]
    -- L'Hôpital: `g t / t² → Q/2`
    have hdiv : Tendsto (fun t => g' t / (2 * t)) (𝓝[≠] 0) (𝓝 (Q / 2)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.1 hg'd).div_const 2
      refine hs.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
      simp only [slope_def_field, hg'0, sub_zero]
      ring
    have hl := HasDerivAt.lhopital_zero_nhdsNE (eventually_nhdsWithin_of_eventually_nhds hgd)
      (eventually_nhdsWithin_of_forall fun t _ => by
        simpa using hasDerivAt_pow 2 t)
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => mul_ne_zero two_ne_zero ht)
      (by
        have hc := (hgd.self_of_nhds).continuousAt.tendsto
        rw [hg0] at hc
        exact hc.mono_left nhdsWithin_le_nhds)
      (by
        have hc : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).tendsto (0 : ℝ))
        exact hc.mono_left nhdsWithin_le_nhds) hdiv
    -- the cubic bound: `g t / t² → 0`
    have hz : Tendsto (fun t => g t / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have ha : Tendsto (fun t : ℝ => C * ‖h‖ ^ 3 * |t|) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ => C * ‖h‖ ^ 3 * |t|) (𝓝 0) (𝓝 (C * ‖h‖ ^ 3 * |0|)) :=
          (continuous_const.mul continuous_abs).tendsto 0
        simpa using hc.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ ha
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hWt, self_mem_nhdsWithin]
        with t ht (htne : t ≠ 0)
      have ht2 : 0 < t ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
      calc |g t| ≤ C * ‖x + t • h - x‖ ^ 3 := hb _ ht
        _ = C * ‖h‖ ^ 3 * |t| * t ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, pow_succ |t| 2, sq_abs]
          ring
    have := tendsto_nhds_unique hl hz
    linarith
  -- polarization with the symmetric second derivative
  ext h k
  have hs := hfx.isSymmSndFDerivAt (by simp) h k
  have hhk := hdiag (h + k)
  simp only [map_add, add_apply, hdiag h, hdiag k] at hhk
  simp only [zero_apply]
  linarith

/-- A smooth scalar bounded by `C‖y - x‖³` near `x` is flat at `x`, and so is its derivative. -/
theorem cubic_scalar {f : E3 → ℝ} {x : E3} {U W : Set E3} (hU : IsOpen U) (hxU : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hW : W ∈ 𝓝 x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ W, |f y| ≤ C * ‖y - x‖ ^ 3) : FlatTwo f x ∧ FlatTwo (fderiv ℝ f) x := by
  have h1 := hasFDerivAt_zero_of_cubic hW hC hb
  have hf0 : f x = 0 := by
    have := hb x (mem_of_mem_nhds hW)
    simp only [sub_self, norm_zero] at this
    norm_num at this
    exact this
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hxU)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  refine ⟨⟨hf0, h1⟩, ⟨h1.fderiv, ?_⟩⟩
  rw [← cubic_fderiv_fderiv hU hxU hf hW hC hb]
  exact hD.hasFDerivAt

/-- The derivative of `y ↦ G y v` is `w ↦ DG(x) w v`. -/
theorem fderiv_clm_apply_const {G : E3 → E3 →L[ℝ] ℝ} {x : E3} (hG : DifferentiableAt ℝ G x)
    (v w : E3) : fderiv ℝ (fun y => G y v) x w = fderiv ℝ G x w v := by
  rw [fderiv_clm_apply hG (differentiableAt_const v)]
  simp

/-- A smooth vector field bounded by `C‖y - x‖³` near `x` is flat at `x`, and so is its
derivative. -/
theorem cubic_vec {ρ : E3 → E3} {x : E3} {U W : Set E3} (hU : IsOpen U) (hxU : x ∈ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hW : W ∈ 𝓝 x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ W, ‖ρ y‖ ≤ C * ‖y - x‖ ^ 3) : FlatTwo ρ x ∧ FlatTwo (fderiv ℝ ρ) x := by
  have hρx : ContDiffAt ℝ ∞ ρ x := hρ.contDiffAt (hU.mem_nhds hxU)
  have hd : DifferentiableAt ℝ ρ x := hρx.differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
    (hρx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  -- the components
  have hc : ∀ i : Fin 3, FlatTwo (fun y => ρ y i) x ∧ FlatTwo (fderiv ℝ (fun y => ρ y i)) x :=
    fun i => cubic_scalar hU hxU (contDiffOn_euclidean.1 hρ i) hW hC fun y hy =>
      (PiLp.norm_apply_le (ρ y) i).trans (hb y hy)
  have h0 : ρ x = 0 := by
    ext i
    exact (hc i).1.zero
  have h1 : fderiv ℝ ρ x = 0 := by
    ext v i
    rw [← fderiv_component hd i v, (hc i).1.fderiv_eq]
    rfl
  have h2 : fderiv ℝ (fderiv ℝ ρ) x = 0 := by
    ext w v i
    rw [← fderiv_fderiv_component hD v i w]
    have he : (fun y => fderiv ℝ ρ y v i) =ᶠ[𝓝 x] fun y => fderiv ℝ (fun z => ρ z i) y v := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact (fderiv_component ((hρ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
        i v).symm
    rw [he.fderiv_eq, fderiv_clm_apply_const (hc i).2.differentiableAt, (hc i).2.fderiv_eq]
    rfl
  refine ⟨⟨h0, ?_⟩, ⟨h1, ?_⟩⟩
  · rw [← h1]; exact hd.hasFDerivAt
  · rw [← h2]; exact hD.hasFDerivAt

end QS.ZeroMoment
