module

public import QS.Statements.BinormalMixedRigidity_witness
public import QS.Proofs.CoreExampleControls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The two integral coefficients and the Grad–Shafranov equation for the mixed
example for `BinormalMixedRigidity`. We work only on positive squared radius. -/

@[expose] public section

namespace QS.BinormalMixedRigidityWitness

open CoreExample FillingExample RotationExample Real Set Filter Topology
open scoped ContDiff

noncomputable section

def int1 (f : ℝ → ℝ) (t : ℝ) := ∫ a in (1 : ℝ)..t, f a
def int2 (f : ℝ → ℝ) (t : ℝ) := ∫ a in (1 : ℝ)..t, (t - a) * f a

variable {f : ℝ → ℝ} {t : ℝ}

private theorem first (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (ht : 0 < t) :
    HasDerivAt (int1 f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.continuousOn.mono (ordConnected_Ioi.uIcc_subset one_pos ht)).intervalIntegrable
    (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hf.continuousOn.continuousAt (Ioi_mem_nhds ht))

private theorem smooth_of_deriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (h : ∀ t, 0 < t → HasDerivAt f (g t) t) : ContDiffOn ℝ ∞ f (Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun t ht => (h t ht).differentiableAt.differentiableWithinAt,
    hg.congr fun t ht => (h t ht).deriv⟩

private theorem first_smooth (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (int1 f) (Ioi 0) := smooth_of_deriv hf fun _ => first hf

private theorem second (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (ht : 0 < t) :
    HasDerivAt (int2 f) (int1 f t) t := by
  let g := fun a => a * f a
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) := contDiffOn_id.mul hf
  have h : int2 f =ᶠ[𝓝 t] fun r => r * int1 f r - int1 g r := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hs := ordConnected_Ioi.uIcc_subset (show (1 : ℝ) ∈ Ioi 0 from one_pos) hr
    have h1 : IntervalIntegrable (fun a => r * f a) MeasureTheory.volume 1 r :=
      (continuousOn_const.mul (hf.continuousOn.mono hs)).intervalIntegrable
    have h2 : IntervalIntegrable g MeasureTheory.volume 1 r := (hg.continuousOn.mono hs).intervalIntegrable
    simp only [int2, sub_mul, int1]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  apply HasDerivAt.congr_of_eventuallyEq _ h
  exact (((hasDerivAt_id' t).mul (first hf ht)).sub (first hg ht)).congr_deriv (by simp [g])

private theorem second_smooth (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (int2 f) (Ioi 0) := smooth_of_deriv (first_smooth hf) fun _ => second hf

def source2 (t : ℝ) := 45 * (t - 1) ^ 2 / (4 * t)
def source0 (t : ℝ) := mixedC₂ t / (2 * t)

private theorem smooth2 : ContDiffOn ℝ ∞ source2 (Ioi 0) := by
  unfold source2
  exact (contDiffOn_const.mul ((contDiffOn_id.sub contDiffOn_const).pow 2)).div
    (contDiffOn_const.mul contDiffOn_id) fun t ht => mul_ne_zero (by norm_num) (ne_of_gt ht)

private theorem smooth0 : ContDiffOn ℝ ∞ source0 (Ioi 0) := by
  unfold source0
  exact (second_smooth smooth2).div (contDiffOn_const.mul contDiffOn_id)
    fun t ht => mul_ne_zero two_ne_zero (ne_of_gt ht)

/-- Coefficients in even powers of height. The radial coefficient of z²
is −3 times t log t − t + 1. -/
def mix : Axi where
  c0 t := (radAxi.c0 t - (t-1)^2/8 - radAxi.c1 t / 6) / 2 - 4 * int2 source0 t
  c1 t := (radAxi.c1 t + (t-1)) / 2 + 4 * int2 source2 t
  c2 t := 1/2 - 15 * (t-1)^2
  c3 t := 4 * t
  d0 t := (radAxi.d0 t - (t-1)/4 - radAxi.d1 t / 6) / 2 - 4 * int1 source0 t
  d1 t := (radAxi.d1 t + 1) / 2 + 4 * int1 source2 t
  d2 t := -30 * (t-1)
  d3 _ := 4
  e0 t := (radAxi.e0 t - 1/4 - radAxi.e1 t / 6) / 2 - 4 * source0 t
  e1 t := radAxi.e1 t / 2 + 4 * source2 t
  e2 _ := -30
  e3 _ := 0

theorem psi : mix.psi = mixedPrimitive := by
  funext x
  simp only [Axi.psi, mix, radAxi, mixedPrimitive, radialPrimitive, mixedC₀, int2, source0,
    mixedC₂, source2]
  ring

theorem good : mix.Good where
  c_deriv t ht := by
    have hi := hasDerivAt_id' t
    obtain ⟨h0, h1, -⟩ := radAxi_good.c_deriv t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hA := ((h0.sub (((hi.sub_const 1).pow 2).div_const 8)).sub (h1.div_const 6)).div_const 2
      exact (hA.sub ((second smooth0 ht).const_mul 4)).congr_deriv (by norm_num [mix]; ring)
    · exact (((h1.add (hi.sub_const 1)).div_const 2).add ((second smooth2 ht).const_mul 4))
    · exact ((((hi.sub_const 1).pow 2).const_mul 15).const_sub (1/2)).congr_deriv
        (by norm_num [mix]; ring)
    · exact (hi.const_mul 4).congr_deriv (by simp [mix])
  d_deriv t ht := by
    have hi := hasDerivAt_id' t
    obtain ⟨h0, h1, -⟩ := radAxi_good.d_deriv t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((((h0.sub ((hi.sub_const 1).div_const 4)).sub (h1.div_const 6)).div_const 2).sub
        ((first smooth0 ht).const_mul 4))
    · exact (((h1.add_const 1).div_const 2).add ((first smooth2 ht).const_mul 4))
    · exact ((hi.sub_const 1).const_mul (-30)).congr_deriv (by simp [mix])
    · exact hasDerivAt_const t (4 : ℝ)
  c_smooth := by
    obtain ⟨h0,h1,-⟩ := radAxi_good.c_smooth
    exact ⟨(((h0.sub (((contDiffOn_id.sub contDiffOn_const).pow 2).div_const 8)).sub
      (h1.div_const 6)).div_const 2).sub (contDiffOn_const.mul (second_smooth smooth0)),
      ((h1.add (contDiffOn_id.sub contDiffOn_const)).div_const 2).add
        (contDiffOn_const.mul (second_smooth smooth2)),
      by simp only [mix]; fun_prop, by simp only [mix]; fun_prop⟩
  d_smooth := by
    obtain ⟨h0,h1,-⟩ := radAxi_good.d_smooth
    exact ⟨(((h0.sub ((contDiffOn_id.sub contDiffOn_const).div_const 4)).sub
      (h1.div_const 6)).div_const 2).sub (contDiffOn_const.mul (first_smooth smooth0)),
      ((h1.add contDiffOn_const).div_const 2).add (contDiffOn_const.mul (first_smooth smooth2)),
      by simp only [mix]; fun_prop, contDiffOn_const⟩

theorem gs : mix.GS where
  gs0 t ht := by
    simp only [mix, radAxi, source0, show mixedC₂ = int2 source2 from rfl]
    field_simp
    ring
  gs1 t ht := by
    simp only [mix, radAxi, source2]
    field_simp
    ring
  gs2 t _ := by simp only [mix]; ring
  gs3 _ _ := rfl

theorem c0 : mix.c0 1 = 0 := by norm_num [mix, radAxi, int2]
theorem c1 : mix.c1 1 = 0 := by norm_num [mix, radAxi, int2]
theorem d0 : mix.d0 1 = 0 := by norm_num [mix, radAxi, int1]
theorem d1 : mix.d1 1 = 1/2 := by norm_num [mix, radAxi, int1]
theorem e0 : mix.e0 1 = 1/4 := by norm_num [mix, radAxi, source0, mixedC₂]
theorem e1 : mix.e1 1 = -3/2 := by norm_num [mix, radAxi, source2]

theorem hessian {x : E3} (hx : x ∈ Γ) :
    primitiveRank mix.psi x = 1 ∧
      ∀ v : E3, primitiveHessian mix.psi x v = inner ℝ v (id x) • id x := by
  have hq : x 0 ^ 2 + x 1 ^ 2 = 1 := hx.1
  have hz : x 2 = 0 := hx.2
  have hH : ∀ v : E3, primitiveHessian mix.psi x v = inner ℝ v x • x := by
    intro v
    rw [Axi.primitiveHessian_axis good d0 hx, inner_eq3, c1, e0]
    apply ext3 <;> simp [hz] <;> ring
  refine ⟨finrank_range_line (n := x) (ne_zero_of_mem_Γ hx) (fun v => ⟨inner ℝ v x, hH v⟩)
    ⟨x, ?_⟩, hH⟩
  rw [hH, real_inner_self_eq_norm_sq, norm_sq_eq3, hz, hq]
  simp

theorem signature : HasPrimitiveSignature Γ (cross north) mix.psi 1 1 :=
  hasPrimitiveSignature_of_projection (n := id) (fun _ hx => hessian hx)
    fun x _ => by rw [cross_north_apply, inner_eq3]; simp; ring

end
end QS.BinormalMixedRigidityWitness
