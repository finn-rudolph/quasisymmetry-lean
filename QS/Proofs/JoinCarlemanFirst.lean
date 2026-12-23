module

public import QS.Proofs.JoinCarlemanBase
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.WithLp
/-! Transport and magnetic estimates before integration. Their constants only use the
centre values of Lφ and B²φ, so remain fixed under convexification. -/

public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff

variable {o : E3} {r φ : Scalar} {B L F : Field} {W : Set E3}

private theorem flux_safe {g : Scalar} (hW : IsOpen W) (ho : o ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (hB : ContDiffOn ℝ ∞ B W) (hv : Vanishes r o g) :
    Safe r o (fun _ x => g x • B x) where
  cont := by
    have h : ContinuousAt (fun x => g x • B x) o :=
      (hg.smul hB).continuousOn.continuousAt (hW.mem_nhds ho)
    exact h.comp' (f := Prod.snd) (x := ((0 : ℝ), o)) continuousAt_snd
  smooth := by
    filter_upwards [hW.mem_nhds ho] with x hx s
    exact ((hg.smul hB).contDiffAt (hW.mem_nhds hx)).of_le (by simp)
  zero := by
    filter_upwards [hv] with x hx hr s
    rw [hx hr, zero_smul]

private theorem flux_eq {g : Scalar} {x : E3} (hg : DifferentiableAt ℝ g x)
    (hB : DifferentiableAt ℝ B x) (φ : Scalar) (s : ℝ) :
    wd φ s (fun y => g y • B y) x =
      s * (along B g x + g x * divergence B x) + 2 * (g x * along B φ x) := by
  simp only [wd, along, divergence_smul hg hB, map_smul, smul_eq_mul]

private theorem transport_arith (a f q d b s : ℝ) (h : 2 ≤ a * (s * d + 2 * b)) :
    f ^ 2 - a ^ 2 * s ^ 2 * q ^ 2 ≤
      s * (a * (2 * f * q) + a * f ^ 2 * d) + 2 * (a * f ^ 2 * b) := by
  linear_combination f ^ 2 * h + sq_nonneg (f + a * s * q)

/-- A non-characteristic transport estimate with a free multiplier a. -/
theorem transport {f : Scalar} (hW : IsOpen W) (ho : o ∈ W)
    (hL : ContDiffOn ℝ ∞ L W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hf : ContDiffOn ℝ ∞ f W) (hv : Vanishes r o f)
    (a : ℝ) (ha : 1 < a * along L φ o) :
    Gain r φ o (fun s x => f x ^ 2 - a ^ 2 * s ^ 2 * along L f x ^ 2) := by
  let g : Scalar := fun x => a * f x ^ 2
  have hg : ContDiffOn ℝ ∞ g W := contDiffOn_const.mul (hf.pow 2)
  have hgv : Vanishes r o g := by
    filter_upwards [hv] with x h hx
    simp [g, h hx]
  refine ⟨_, flux_safe hW ho hg hL hgv, ?_⟩
  have hd := (smooth_div hW hL).continuousOn.continuousAt (hW.mem_nhds ho)
  have hb := (smooth_along hW hL hφ).continuousOn.continuousAt (hW.mem_nhds ho)
  have hc : ContinuousAt (fun p : ℝ × E3 =>
      a * (p.1 * divergence L p.2 + 2 * along L φ p.2)) (0, o) := by
    have h₁ : ContinuousAt (fun p : ℝ × E3 => divergence L p.2) (0, o) :=
      hd.comp' (f := Prod.snd) (x := ((0 : ℝ), o)) continuousAt_snd
    have h₂ : ContinuousAt (fun p : ℝ × E3 => along L φ p.2) (0, o) :=
      hb.comp' (f := Prod.snd) (x := ((0 : ℝ), o)) continuousAt_snd
    fun_prop
  have he : ∀ᶠ p : ℝ × E3 in 𝓝 (0, o), 2 < a * (p.1 * divergence L p.2 + 2 * along L φ p.2) :=
    hc.eventually (lt_mem_nhds (by dsimp; linarith))
  filter_upwards [he, continuousAt_snd.eventually (hW.mem_nhds ho)] with p hp hx _
  have hfx := diff hW hf hx
  have hder : along L g p.2 = a * (2 * f p.2 * along L f p.2) := by
    unfold along g
    have h2 : DifferentiableAt ℝ (fun x => f x ^ 2) p.2 := hfx.pow 2
    rw [fderiv_fun_mul (differentiableAt_const a) h2, fderiv_fun_pow 2 hfx]
    norm_num
  rw [flux_eq (diff hW hg hx) (diff hW hL hx), hder]
  exact transport_arith _ _ _ _ _ _ (le_of_lt hp)

private theorem magnetic_arith (a f q z b d s : ℝ) (ha : 1 ≤ a)
    (hs : 0 < s) (hd : 1 ≤ 2 * a + d) :
    s * q ^ 2 - ((4 * a ^ 2 + a) * f ^ 2 + (1 + a) * s ^ 2 * z ^ 2) ≤
    s * (2 * a * (q * q + f * z) + (d * q ^ 2 + b * (2 * q * z))) +
      2 * ((2 * a * (f * q) + b * q ^ 2) * b) := by
  have ha0 : 0 ≤ a := by linarith
  linear_combination s * q ^ 2 * hd + sq_nonneg (b * q + 2 * a * f) +
    sq_nonneg (b * q + s * z) + a * sq_nonneg (f + s * z)

/-- Magnetic interpolation. With q = Bf and β = Bφ the flux is
(2afq + βq²)B. The second summand completes the two squares involving βq. -/
theorem magnetic {f : Scalar} (hW : IsOpen W) (ho : o ∈ W)
    (hB : ContDiffOn ℝ ∞ B W) (hdiv : ∀ x ∈ W, divergence B x = 0)
    (hφ : ContDiffOn ℝ ∞ φ W) (hr : ContDiffOn ℝ ∞ r W)
    (hf : ContDiffOn ℝ ∞ f W) (hv : Vanishes r o f)
    (a : ℝ) (ha : 1 ≤ a) (ha' : 1 < 2 * a + along B (along B φ) o) :
    Gain r φ o (fun s x => s * along B f x ^ 2 -
      ((4 * a ^ 2 + a) * f x ^ 2 + (1 + a) * s ^ 2 * along B (along B f) x ^ 2)) := by
  let q := along B f
  let b := along B φ
  let g : Scalar := fun x => 2 * a * (f x * q x) + b x * q x ^ 2
  have hq : ContDiffOn ℝ ∞ q W := smooth_along hW hB hf
  have hb : ContDiffOn ℝ ∞ b W := smooth_along hW hB hφ
  have hg : ContDiffOn ℝ ∞ g W :=
    (contDiffOn_const.mul (hf.mul hq)).add (hb.mul (hq.pow 2))
  have hgv : Vanishes r o g := by
    filter_upwards [hv.deriv_zero hr hW ho] with x h hx
    simp [g, q, along, h hx]
  refine ⟨_, flux_safe hW ho hg hB hgv, ?_⟩
  have hd := (smooth_along hW hB hb).continuousOn.continuousAt (hW.mem_nhds ho)
  have he : ∀ᶠ x in 𝓝 o, 1 < 2 * a + along B b x :=
    (continuousAt_const.add hd).eventually (lt_mem_nhds ha')
  filter_upwards [continuousAt_snd.eventually he, continuousAt_snd.eventually (hW.mem_nhds ho)]
    with p hp hx hs
  have hfx := diff hW hf hx
  have hqx := diff hW hq hx
  have hbx := diff hW hb hx
  have hder : along B g p.2 = 2 * a * (q p.2 * q p.2 + f p.2 * along B q p.2) +
      (along B b p.2 * q p.2 ^ 2 + b p.2 * (2 * q p.2 * along B q p.2)) := by
    unfold g along
    have h1 : DifferentiableAt ℝ (fun x => f x * q x) p.2 := hfx.mul hqx
    have h2 : DifferentiableAt ℝ (fun x => q x ^ 2) p.2 := hqx.pow 2
    have h3 : DifferentiableAt ℝ (fun x => 2 * a * (f x * q x)) p.2 := h1.const_mul _
    have h4 : DifferentiableAt ℝ (fun x => b x * q x ^ 2) p.2 := hbx.mul h2
    rw [fderiv_fun_add h3 h4, fderiv_fun_mul (differentiableAt_const _) h1,
      fderiv_fun_mul hfx hqx, fderiv_fun_mul hbx h2, fderiv_fun_pow 2 hqx]
    norm_num
    unfold q along
    ring
  rw [flux_eq (diff hW hg hx) (diff hW hB hx), hder, hdiv _ hx, mul_zero, add_zero]
  exact magnetic_arith _ _ _ _ _ _ _ ha hs (le_of_lt hp)

variable {ι : Type} [Fintype ι] {v : ι → Field}

private theorem comp_eq {i : Fin 3} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W)
    {x : E3} (hx : x ∈ W) :
    along B (fun y => F y i) x = along B F x i :=
  fderiv_component (diff hW hF hx) i _

private theorem comp_eq₂ {i : Fin 3} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W)
    (hB : ContDiffOn ℝ ∞ B W) {x : E3} (hx : x ∈ W) :
    along B (along B (fun y => F y i)) x = along B (along B F) x i := by
  have h : along B (fun y => F y i) =ᶠ[𝓝 x] fun y => along B F y i :=
    eventually_of_mem (hW.mem_nhds hx) fun _ hy => comp_eq hW hF hy
  exact (congrArg (fun D : E3 →L[ℝ] ℝ => D (B x)) h.fderiv_eq).trans
    (comp_eq hW (smooth_along hW hB hF) hx)

private theorem comp_vanishes (hv : Vanishes r o F) (i : Fin 3) :
    Vanishes r o (fun x => F x i) := by
  filter_upwards [hv] with x hx hr
  simp [hx hr]

private theorem coord_sq (v : E3) : ∑ i, v i ^ 2 = ‖v‖ ^ 2 := by
  rw [Fin.sum_univ_three, norm_sq_eq_sum3]

theorem transport_sum (hW : IsOpen W) (ho : o ∈ W)
    (hL : ContDiffOn ℝ ∞ L W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hf : ∀ i, ContDiffOn ℝ ∞ (v i) W) (hv : ∀ i, Vanishes r o (v i))
    (a : ℝ) (ha : 1 < a * along L φ o) :
    Gain r φ o (fun s x => mass v x - a ^ 2 * s ^ 2 * cost L v x) := by
  have h := Gain.sum fun i => Gain.sum fun j =>
    transport hW ho hL hφ (contDiffOn_euclidean.1 (hf i) j) (comp_vanishes (hv i) j) a ha
  apply h.mono
  filter_upwards [continuousAt_snd.eventually (hW.mem_nhds ho)] with p hx _
  have eq (i : ι) (j : Fin 3) :
      along L (fun y => v i y j) p.2 = along L (v i) p.2 j := comp_eq hW (hf i) hx
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sq, cost, mass, le_refl]

theorem magnetic_sum (hW : IsOpen W) (ho : o ∈ W)
    (hB : ContDiffOn ℝ ∞ B W) (hdiv : ∀ x ∈ W, divergence B x = 0)
    (hφ : ContDiffOn ℝ ∞ φ W) (hr : ContDiffOn ℝ ∞ r W)
    (hf : ∀ i, ContDiffOn ℝ ∞ (v i) W) (hv : ∀ i, Vanishes r o (v i))
    (a : ℝ) (ha : 1 ≤ a) (ha' : 1 < 2 * a + along B (along B φ) o) :
    Gain r φ o (fun s x => s * cost B v x -
      ((4 * a ^ 2 + a) * mass v x + (1 + a) * s ^ 2 * cost₂ B v x)) := by
  have h := Gain.sum fun i => Gain.sum fun j =>
    magnetic hW ho hB hdiv hφ hr (contDiffOn_euclidean.1 (hf i) j)
      (comp_vanishes (hv i) j) a ha ha'
  apply h.mono
  filter_upwards [continuousAt_snd.eventually (hW.mem_nhds ho)] with p hx _
  have eq (i : ι) (j : Fin 3) :
      along B (fun y => v i y j) p.2 = along B (v i) p.2 j := comp_eq hW (hf i) hx
  have eq' (i : ι) (j : Fin 3) :
      along B (along B (fun y => v i y j)) p.2 =
        along B (along B (v i)) p.2 j := comp_eq₂ hW (hf i) hB hx
  simp only [eq', eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    coord_sq, cost, cost₂, mass, le_refl]

end QS.JoinCarleman
