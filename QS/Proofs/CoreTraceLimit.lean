module

public import QS.Proofs.CoreVariationSeventh
public import QS.Proofs.CoreVariationBound
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform estimates by normalization. A failed local estimate would
give a sequence on which the fourth jet disappears and the finitely many
quantities being estimated converge to a nonzero array. -/

public section
namespace QS.CoreTrace
open Filter Topology Set CoreVariation
open scoped ContDiff

/-- Rescaling along points approaching the point where we test the kernel. -/
structure Scale (W : Set E3) (X Y : E3 → E3) (x : E3) where
  op : IsOpen W
  hx : x ∈ W
  sx : ContDiffOn ℝ ∞ X W
  sy : ContDiffOn ℝ ∞ Y W
  pt : ℕ → E3
  mem : ∀ n, pt n ∈ W
  near : Tendsto pt atTop (𝓝 x)
  wt : ℕ → ℝ
  pos : ∀ n, 0 ≤ wt n
  small : Tendsto (fun n => wt n * jetNorm 4 X Y (pt n)) atTop (𝓝 0)

variable {W : Set E3} {X Y : E3 → E3} {x : E3}

/-- Limit of one scalar in the normalization. -/
@[expose] def Scale.Lim (b : Scale W X Y x) (f : E3 → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n => b.wt n * f (b.pt n)) atTop (𝓝 a)

/-- Compactness implementation of the bounded left inverse argument. -/
theorem bound_of_limits {ι : Type} [Fintype ι] (hW : IsOpen W) (hx : x ∈ W)
    (sX : ContDiffOn ℝ ∞ X W) (sY : ContDiffOn ℝ ∞ Y W) (F : ι → E3 → ℝ)
    (h : ∀ (b : Scale W X Y x) (v : ι → ℝ), (∀ i, b.Lim (F i) (v i)) → v = 0) :
    ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ ∃ C : ℝ, ∀ y ∈ O,
      ∑ i, |F i y| ≤ C * jetNorm 4 X Y y := by
  let T : E3 → ι → ℝ := fun y i => F i y
  suffices ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ ∃ C : ℝ, ∀ y ∈ O,
      ‖T y‖ ≤ C * jetNorm 4 X Y y by
    obtain ⟨O, hO, hxO, hOW, C, hC⟩ := this
    refine ⟨O, hO, hxO, hOW, Fintype.card ι * C, fun y hy => ?_⟩
    calc _ ≤ ∑ _i : ι, C * jetNorm 4 X Y y := Finset.sum_le_sum fun i _ => by
          simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (T y) i).trans (hC y hy)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  by_contra! hno
  have bad : ∀ n : ℕ, ∃ y ∈ W, dist y x < 1 / ((n : ℝ) + 1) ∧
      ((n : ℝ) + 1) * jetNorm 4 X Y y < ‖T y‖ := by
    intro n
    obtain ⟨y, ⟨hy, hb⟩, hbad⟩ := hno _ (hW.inter (Metric.isOpen_ball (x := x)
      (ε := 1 / ((n : ℝ) + 1)))) ⟨hx, Metric.mem_ball_self (by positivity)⟩ inter_subset_left
      ((n : ℝ) + 1)
    exact ⟨y, hy, hb, hbad⟩
  choose y hy hd hbad using bad
  have hyx : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun n => dist_nonneg) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hpos : ∀ n, 0 < ‖T (y n)‖ := fun n =>
    (mul_nonneg (by positivity) (jetNorm_nonneg _)).trans_lt (hbad n)
  let w := fun n => ‖T (y n)‖⁻¹
  have hw : Tendsto (fun n => w n * jetNorm 4 X Y (y n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (hpos n).le) (jetNorm_nonneg _))
      (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [le_div_iff₀ (by positivity), show w n = _ from rfl, mul_assoc, inv_mul_le_iff₀ (hpos n),
      mul_one, mul_comm]
    exact (hbad n).le
  have sphere : ∀ n, w n • T (y n) ∈ Metric.sphere (0 : ι → ℝ) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, show w n = ‖T (y n)‖⁻¹ from rfl,
      norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq sphere
  have hz := h ⟨hW, hx, sX, sY, y ∘ φ, fun n => hy _, hyx.comp hφ.tendsto_atTop,
    w ∘ φ, fun n => inv_nonneg.2 (hpos _).le, hw.comp hφ.tendsto_atTop⟩ v (tendsto_pi_nhds.1 hlim)
  rw [hz, mem_sphere_zero_iff_norm, norm_zero] at hv
  exact zero_ne_one hv

namespace Scale
variable {b : Scale W X Y x} {f g : E3 → ℝ} {v z : ℝ}

theorem Lim.unique (hf : b.Lim f v) (hg : b.Lim f z) : v = z :=
  tendsto_nhds_unique hf hg

theorem Lim.congr (hf : b.Lim f v) (he : EqOn f g W) : b.Lim g v :=
  Tendsto.congr' (Eventually.of_forall fun n => congrArg (b.wt n * ·) (he (b.mem n))) hf

theorem Lim.add (hf : b.Lim f v) (hg : b.Lim g z) : b.Lim (fun y => f y + g y) (v + z) := by
  unfold Lim at *
  simpa only [mul_add] using hf.add hg

theorem Lim.sub (hf : b.Lim f v) (hg : b.Lim g z) : b.Lim (fun y => f y - g y) (v - z) := by
  unfold Lim at *
  simpa only [mul_sub] using hf.sub hg

theorem Lim.mul (hf : b.Lim f v) (hg : ContDiffOn ℝ ∞ g W) :
    b.Lim (fun y => g y * f y) (g x * v) := by
  have ht := (hg.continuousOn.continuousAt (b.op.mem_nhds b.hx)).tendsto.comp b.near
  unfold Lim at *
  simpa only [Function.comp_apply, mul_left_comm (b.wt _) (g _)] using ht.mul hf

theorem Lim.sum {ι : Type*} [Fintype ι] {F : ι → E3 → ℝ} {V : ι → ℝ}
    (hF : ∀ i, b.Lim (F i) (V i)) : b.Lim (fun y => ∑ i, F i y) (∑ i, V i) := by
  unfold Lim at *
  simp only [Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => hF i

theorem small_of_bound (b : Scale W X Y x) {O : Set E3} (hO : O ∈ 𝓝 x) {C : ℝ}
    (h : ∀ y ∈ O, |f y| ≤ C * jetNorm 4 X Y y) : b.Lim f 0 := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (show Tendsto (fun n => C * (b.wt n * jetNorm 4 X Y (b.pt n))) atTop (𝓝 0) by
      simpa only [mul_zero] using b.small.const_mul C)
  filter_upwards [b.near.eventually (eventually_mem_set.mpr hO)] with n hn
  simp only [Function.comp_apply, abs_mul, abs_of_nonneg (b.pos n)]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _ hn) (b.pos n)

theorem low (b : Scale W X Y x) (hf : IsLinOrder W 4 X Y f) : b.Lim f 0 := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (b.op.mem_nhds b.hx)
  obtain ⟨C, hC⟩ := hf.bound (isCompact_closedBall x ε) hsub
  exact b.small_of_bound (Metric.closedBall_mem_nhds _ hε) hC

theorem smooth (b : Scale W X Y x) {n : ℕ} (hf : IsLinOrder W n X Y f) : ContDiffOn ℝ ∞ f W := by
  obtain ⟨T, hT, he⟩ := hf
  exact (contDiffOn_evalTerms b.op b.sx b.sy T (fun t ht => (hT t ht).2)).congr he

end Scale
end QS.CoreTrace
