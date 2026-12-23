module

public import QS.Proofs.DefiniteDiskRaw
import QS.Proofs.DefiniteDiskScale
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Topology of a raw disk.

* `isOpen_image`: `S = X_u · (X_v × X_l) > 0` makes `dX` invertible, so `X` is open on its
  domain.
* `exists_period_rep`: every point of the disk is `X(l, z)` with `l ∈ [0, P)`.
* `eventually_mem`: small `ψ` lands in any open set containing the axis (tube lemma).
* `isCompact_level`: the image of a level `ψ = h < δ` is compact. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff Topology

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {ε κ : ℝ} {d : BoozerDisk}

theorem fderiv_X_apply (d : BoozerDisk) (y v : ℝ × ℝ × ℝ) :
    fderiv ℝ d.X y v = v.1 • d.Xl y + v.2.1 • d.Xu y + v.2.2 • d.Xv y := by
  have hv : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, Xl, Xu, Xv]

/-- Three vectors with nonzero triple product are linearly independent. -/
theorem eq_zero_of_triple {a b c : E3} (hS : inner ℝ a (cross b c) ≠ 0) {α β γ : ℝ}
    (h : α • a + β • b + γ • c = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have e1 : inner ℝ b (cross b c) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_left b c
  have e2 : inner ℝ c (cross b c) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_right b c
  have e3 : inner ℝ a (cross c a) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_right c a
  have e4 : inner ℝ c (cross c a) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_left c a
  have e5 : inner ℝ a (cross a b) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_left a b
  have e6 : inner ℝ b (cross a b) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_right a b
  have f1 : inner ℝ b (cross c a) = inner ℝ a (cross b c) := by
    rw [← inner_cross_eq, real_inner_comm]
  have f2 : inner ℝ c (cross a b) = inner ℝ a (cross b c) := by
    rw [real_inner_comm, inner_cross_eq]
  have g1 := congrArg (fun x => inner ℝ x (cross b c)) h
  have g2 := congrArg (fun x => inner ℝ x (cross c a)) h
  have g3 := congrArg (fun x => inner ℝ x (cross a b)) h
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at g1 g2 g3
  rw [e1, e2] at g1
  rw [e3, e4, f1] at g2
  rw [e5, e6, f2] at g3
  refine ⟨?_, ?_, ?_⟩
  · have : α * inner ℝ a (cross b c) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hS
  · have : β * inner ℝ a (cross b c) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hS
  · have : γ * inner ℝ a (cross b c) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hS

theorem fderiv_X_injective {y : ℝ × ℝ × ℝ} (hS : d.S y ≠ 0) :
    Function.Injective (fderiv ℝ d.X y) := by
  intro v w hvw
  have h0 : fderiv ℝ d.X y (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  rw [fderiv_X_apply] at h0
  have h1 : (v - w).2.1 • d.Xu y + (v - w).2.2 • d.Xv y + (v - w).1 • d.Xl y = 0 := by
    rw [← h0]; abel
  obtain ⟨hu, hv', hl⟩ := eq_zero_of_triple hS h1
  simp only [Prod.fst_sub, Prod.snd_sub] at hu hv' hl
  ext
  · exact sub_eq_zero.1 hl
  · exact sub_eq_zero.1 hu
  · exact sub_eq_zero.1 hv'

theorem fderiv_X_range {y : ℝ × ℝ × ℝ} (hS : d.S y ≠ 0) :
    LinearMap.range (fderiv ℝ d.X y : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3) = ⊤ := by
  rw [LinearMap.range_eq_top]
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E3 := by simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1
    (fderiv_X_injective hS)

/-- **The image of the disk is open.** -/
theorem isOpen_image (h : IsRawDisk U B p κ d) : IsOpen (d.X '' d.domain) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  have hcd : ContDiffAt ℝ ∞ d.X y := h.smooth.contDiffAt ((isOpen_domain d).mem_nhds hy)
  have hs : HasStrictFDerivAt d.X (fderiv ℝ d.X y) y := hcd.hasStrictFDerivAt_fderiv (by simp)
  rw [← hs.map_nhds_eq_of_surj (fderiv_X_range (h.positive y hy).ne')]
  exact Filter.image_mem_map ((isOpen_domain d).mem_nhds hy)

/-- Every point of the disk has a longitude in `[0, P)`. -/
theorem exists_period_rep (h : IsRawDisk U B p κ d) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    ∃ l ∈ Set.Ico 0 d.period, d.X y = d.X (l, y.2) := by
  have hP := h.closed_axis.period_pos
  refine ⟨toIcoMod hP 0 y.1, by simpa using toIcoMod_mem_Ico hP 0 y.1, ?_⟩
  rw [h.fibers y hy (toIcoMod hP 0 y.1, y.2) ⟨trivial, hy.2⟩]
  refine ⟨rfl, toIcoDiv hP 0 y.1, ?_⟩
  have := self_sub_toIcoMod hP 0 y.1
  simp [zsmul_eq_mul]

theorem mem_ball_of_psi {z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hz : ψ z < ρ ^ 2 / 2) :
    z ∈ Metric.ball (0 : ℝ × ℝ) ρ := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [ψ, q] at hz
  constructor
  · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg z.2]) hρ.le
  · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg z.1]) hρ.le

/-- **Points of small flux lie in any open set around the axis.** -/
theorem eventually_mem (h : IsRawDisk U B p κ d) (hcore : Set.range d.axis = Γ) {O : Set E3}
    (hO : IsOpen O) (hΓ : Γ ⊆ O) : ∃ η > 0, ∀ y ∈ d.domain, ψ y.2 < η → d.X y ∈ O := by
  set N := d.domain ∩ d.X ⁻¹' O with hNdef
  have hN : IsOpen N := h.smooth.continuousOn.isOpen_inter_preimage (isOpen_domain d) hO
  have hsub : Set.Icc 0 d.period ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ N := by
    rintro ⟨l, z⟩ ⟨_, hz⟩
    rw [Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨axis_mem_domain h.flux_pos l, hΓ ?_⟩
    rw [← hcore]
    exact ⟨l, rfl⟩
  obtain ⟨u, v, -, hv, hIu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hN hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨ρ ^ 2 / 2, by positivity, fun y hy hψ => ?_⟩
  obtain ⟨l, hl, hXeq⟩ := exists_period_rep h hy
  have hmem : ((l, y.2) : ℝ × ℝ × ℝ) ∈ N :=
    huv ⟨hIu ⟨hl.1, hl.2.le⟩, hball (mem_ball_of_psi hρ hψ)⟩
  rw [hXeq]
  exact hmem.2

theorem isCompact_circle (hh : ℝ) : IsCompact {z : ℝ × ℝ | ψ z = hh} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (by unfold ψ q; fun_prop) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1 + 2 * |hh|, fun z hz => ?_⟩
    simp only [Set.mem_ofPred_eq, ψ, q] at hz
    have h2 : z.1 ^ 2 + z.2 ^ 2 ≤ 2 * |hh| := by
      have := le_abs_self hh
      linarith
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor
    · rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (z.1 - 1 / 2), sq_nonneg (z.1 + 1 / 2), sq_nonneg z.2]
    · rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (z.2 - 1 / 2), sq_nonneg (z.2 + 1 / 2), sq_nonneg z.1]

/-- **The image of a level is compact.** -/
theorem isCompact_level (h : IsRawDisk U B p κ d) {hh : ℝ} (hlt : hh < d.δ) :
    IsCompact (d.X '' {y ∈ d.domain | ψ y.2 = hh}) := by
  have heq : d.X '' {y ∈ d.domain | ψ y.2 = hh} =
      d.X '' (Set.Icc 0 d.period ×ˢ {z : ℝ × ℝ | ψ z = hh}) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, ⟨hy, hψ⟩, rfl⟩
      obtain ⟨l, hl, hXeq⟩ := exists_period_rep h hy
      exact ⟨(l, y.2), ⟨⟨hl.1, hl.2.le⟩, hψ⟩, hXeq.symm⟩
    · rintro _ ⟨y, ⟨-, hψ⟩, rfl⟩
      refine ⟨y, ⟨⟨trivial, ?_⟩, hψ⟩, rfl⟩
      show ψ y.2 < d.δ
      rw [show ψ y.2 = hh from hψ]
      exact hlt
  rw [heq]
  refine (isCompact_Icc.prod (isCompact_circle hh)).image_of_continuousOn ?_
  refine h.smooth.continuousOn.mono ?_
  rintro y ⟨-, hψ⟩
  refine ⟨trivial, ?_⟩
  show ψ y.2 < d.δ
  rw [show ψ y.2 = hh from hψ]
  exact hlt

end QS.DefiniteDisk
