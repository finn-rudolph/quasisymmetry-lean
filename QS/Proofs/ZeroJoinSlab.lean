module

public import QS.Defs.AngularAction
public import QS.Defs.RotationJets
public import QS.Proofs.ZeroJoinTorus
public import QS.Proofs.ZeroJoinFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Thickening

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). The rotating frame, averaged primitive and
slabs and their elementary properties.

* `rotatingPullback o e v x φ = Q_{-φ} v(T_φ x)`: the departure seen in the frame rotating with
  `R = R_{o,e}`. Its Fourier coefficients in `φ` are the azimuthal modes `azimuthalMode`; their
  Cartesian components differ from the modes of `(a, d, u)` in the invariant frame
  `(T, N, R)` by bounded invertible coefficients.
* `orbitMean o e Ψ`: the rotation average ψ of the primitive.
* `joinSlab S o e Ψ c r τ ε`: the slab `D_ε = {0 ≤ x₁ ≤ ε}`, `x₁ = τ(ψ - ψ₀)`, inside the
  closed `r`-thickening of the joining leaf `S`, with `ψ₀ = c`.

The slab is rotation invariant once `S` is, and the union of the two one-sided slabs contains
an open neighbourhood of `S`. -/

@[expose] public section

namespace QS

open Filter Topology Set Metric Real MeasureTheory
open scoped ContDiff

/-- The departure `v` in the frame rotating with `R_{o,e}`: move `x` through angle `φ`,
evaluate `v`, rotate the vector back. -/
noncomputable def rotatingPullback (o e : E3) (v : E3 → E3) (x : E3) (φ : ℝ) : E3 :=
  rotateVector e (-φ) (v (rotatePoint o e φ x))

/-- Cartesian component `i` of the `n`-th azimuthal Fourier coefficient of `v` at `x`,
for the rotations about `o + ℝ e`, over one turn `[0, 2π]`. -/
noncomputable def azimuthalMode (o e : E3) (v : E3 → E3) (x : E3) (i : Fin 3) (n : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun φ => ((rotatingPullback o e v x φ i : ℝ) : ℂ)) n

/-- The averaged primitive `ψ(x) = (2π)⁻¹ ∫₀^{2π} Ψ(T_u x) du`. -/
noncomputable def orbitMean (o e : E3) (Ψ : E3 → ℝ) (x : E3) : ℝ :=
  (2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, Ψ (rotatePoint o e u x)

/-- The one-sided slab `{0 ≤ τ(ψ - c) ≤ ε}` in the closed `r`-thickening of `S`. -/
def joinSlab (S : Set E3) (o e : E3) (Ψ : E3 → ℝ) (c r τ ε : ℝ) : Set E3 :=
  {x | x ∈ cthickening r S ∧ 0 ≤ τ * (orbitMean o e Ψ x - c) ∧
    τ * (orbitMean o e Ψ x - c) ≤ ε}

theorem rotatingPullback_zero (o e : E3) (v : E3 → E3) (x : E3) :
    rotatingPullback o e v x 0 = v x := by
  simp [rotatingPullback, rotatePoint_zero, rotateVector_zero]

theorem rotatingPullback_periodic (o e : E3) (v : E3 → E3) (x : E3) :
    Function.Periodic (rotatingPullback o e v x) (2 * π) := by
  intro φ
  simp only [rotatingPullback, rotatePoint_add_two_pi, neg_add]
  rw [← sub_eq_add_neg, ← rotateVector_add_two_pi e (-φ - 2 * π), sub_add_cancel]

theorem continuous_rotatePoint_angle (o e x : E3) :
    Continuous fun φ : ℝ => rotatePoint o e φ x := by
  unfold rotatePoint rotateVector
  fun_prop

theorem continuous_rotatePoint_uncurry (o e : E3) :
    Continuous fun q : ℝ × E3 => rotatePoint o e q.1 q.2 := by
  unfold rotatePoint rotateVector
  have hc : Continuous fun y : E3 => cross e y := by
    have : (fun y : E3 => cross e y) = fun y => crossLeftCLM e y := by
      funext y; rw [crossLeftCLM_apply]
    rw [this]; exact (crossLeftCLM e).continuous
  fun_prop

/-- The pullback is continuous in the angle when `v` is continuous along the orbit. -/
theorem continuous_rotatingPullback {o e : E3} {v : E3 → E3} {D : Set E3}
    (hv : ContinuousOn v D) {x : E3} (horb : ∀ φ, rotatePoint o e φ x ∈ D) :
    Continuous (rotatingPullback o e v x) := by
  have h1 : Continuous fun φ => v (rotatePoint o e φ x) :=
    hv.comp_continuous (continuous_rotatePoint_angle o e x) horb
  have hc : Continuous fun y : E3 => cross e y := by
    have : (fun y : E3 => cross e y) = fun y => crossLeftCLM e y := by
      funext y; rw [crossLeftCLM_apply]
    rw [this]; exact (crossLeftCLM e).continuous
  have h2 : Continuous fun φ => cross e (v (rotatePoint o e φ x)) := hc.comp h1
  have h3 : Continuous fun φ => inner ℝ (v (rotatePoint o e φ x)) e := h1.inner continuous_const
  have hcos : Continuous fun φ : ℝ => cos (-φ) := continuous_cos.comp continuous_neg
  have hsin : Continuous fun φ : ℝ => sin (-φ) := continuous_sin.comp continuous_neg
  exact ((hcos.smul h1).add (hsin.smul h2)).add
    (((continuous_const.sub hcos).mul h3).smul continuous_const)

/-- The average is rotation invariant (unit `e`). -/
theorem orbitMean_rotatePoint {e : E3} (he : ‖e‖ = 1) (o : E3) (Ψ : E3 → ℝ) (x : E3)
    (θ : ℝ) : orbitMean o e Ψ (rotatePoint o e θ x) = orbitMean o e Ψ x := by
  unfold orbitMean
  congr 1
  have hper : Function.Periodic (fun u => Ψ (rotatePoint o e u x)) (2 * π) := fun u => by
    simp only [rotatePoint_add_two_pi]
  simp_rw [← rotatePoint_add he]
  rw [intervalIntegral.integral_comp_add_right (fun u => Ψ (rotatePoint o e u x)) θ, zero_add,
    add_comm (2 * π) θ, hper.intervalIntegral_add_eq θ 0, zero_add]

/-- On an invariant set where `Ψ = c`, the average is `c`. -/
theorem orbitMean_eq_of_const {o e : E3} {Ψ : E3 → ℝ} {S : Set E3} {c : ℝ}
    (hS : ∀ x ∈ S, ∀ v, rotatePoint o e v x ∈ S) (hc : ∀ x ∈ S, Ψ x = c) {x : E3}
    (hx : x ∈ S) : orbitMean o e Ψ x = c := by
  unfold orbitMean
  rw [intervalIntegral.integral_congr (g := fun _ => c) fun u _ => hc _ (hS x hx u),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ two_pi_pos.ne', one_mul]

/-- The average is continuous on the open thickening when the closed one lies in the
domain of a continuous `Ψ` and the leaf is invariant. -/
theorem continuousOn_orbitMean {e : E3} (he : ‖e‖ = 1) {o : E3} {Ψ : E3 → ℝ} {V S : Set E3}
    (hΨ : ContinuousOn Ψ V) (hS : ∀ x ∈ S, ∀ v, rotatePoint o e v x ∈ S) {r : ℝ}
    (hrV : cthickening r S ⊆ V) : ContinuousOn (orbitMean o e Ψ) (thickening r S) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ q : thickening r S × ℝ, rotatePoint o e q.2 (q.1 : E3) ∈ V := fun q =>
    hrV (thickening_subset_cthickening r S (rotatePoint_mem_thickening he hS q.1.2 q.2))
  have hpair : Continuous fun q : thickening r S × ℝ => (q.2, (q.1 : E3)) := by fun_prop
  have hrot := (continuous_rotatePoint_uncurry o e).comp hpair
  have hk := hΨ.comp_continuous hrot hmem
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := Function.curry (Ψ ∘ (fun q : ℝ × E3 => rotatePoint o e q.1 q.2) ∘
        fun q : thickening r S × ℝ => (q.2, (q.1 : E3)))) hk 0 (2 * π)
  have h2 := hint.const_smul (2 * π)⁻¹
  convert h2 using 1
  funext y
  simp only [Set.domRestrict_apply, orbitMean, Pi.smul_apply, smul_eq_mul, Function.curry_apply,
    Function.comp_apply]

/-- The slab is rotation invariant when the leaf is. -/
theorem rotatePoint_mem_joinSlab {e : E3} (he : ‖e‖ = 1) {o : E3} {Ψ : E3 → ℝ} {S : Set E3}
    (hS : ∀ x ∈ S, ∀ v, rotatePoint o e v x ∈ S) {c r τ ε : ℝ} {x : E3}
    (hx : x ∈ joinSlab S o e Ψ c r τ ε) (v : ℝ) :
    rotatePoint o e v x ∈ joinSlab S o e Ψ c r τ ε := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨rotatePoint_mem_cthickening he hS h1 v, ?_, ?_⟩ <;>
    rwa [orbitMean_rotatePoint he]

/-- **From both slabs to a neighbourhood.** If `v` vanishes on a positive slab on each side,
it vanishes on an open set containing the leaf. -/
theorem exists_open_of_slabs {e : E3} (he : ‖e‖ = 1) {o : E3} {Ψ : E3 → ℝ} {V S : Set E3}
    (hΨ : ContinuousOn Ψ V) (hS : ∀ x ∈ S, ∀ v, rotatePoint o e v x ∈ S) {c r : ℝ}
    (hr : 0 < r) (hrV : cthickening r S ⊆ V) (hc : ∀ x ∈ S, Ψ x = c) {v : E3 → E3}
    (hside : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
      ∃ ε > 0, ∀ x ∈ joinSlab S o e Ψ c r τ ε, v x = 0) :
    ∃ W : Set E3, IsOpen W ∧ S ⊆ W ∧ W ⊆ V ∧ ∀ x ∈ W, v x = 0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hside 1 (Or.inl rfl)
  obtain ⟨ε₂, hε₂, h₂⟩ := hside (-1) (Or.inr rfl)
  set ε := min ε₁ ε₂
  have hcont := continuousOn_orbitMean he hΨ hS hrV
  refine ⟨thickening r S ∩ orbitMean o e Ψ ⁻¹' Ioo (c - ε) (c + ε),
    hcont.isOpen_inter_preimage isOpen_thickening isOpen_Ioo, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨self_subset_thickening hr S hx, ?_⟩
    rw [mem_preimage, orbitMean_eq_of_const hS hc hx]
    exact ⟨by linarith [lt_min hε₁ hε₂], by linarith [lt_min hε₁ hε₂]⟩
  · exact fun x hx => hrV (thickening_subset_cthickening r S hx.1)
  · rintro x ⟨hxt, hlo, hhi⟩
    have hxc := thickening_subset_cthickening r S hxt
    have hm1 : ε ≤ ε₁ := min_le_left _ _
    have hm2 : ε ≤ ε₂ := min_le_right _ _
    rcases le_total c (orbitMean o e Ψ x) with h | h
    · exact h₁ x ⟨hxc, by linarith, by linarith⟩
    · exact h₂ x ⟨hxc, by linarith, by linarith⟩

/-- **The global estimate on one slab.** On a rotation-invariant set where `v` is continuous
and bounded, a weighted bound `b · M · modeWeight n` on every azimuthal mode, valid for every
componentwise bound `M` of `v`, with `b Σ modeWeight ≤ 1/2`, forces `v = 0`: each bound
halves, by Fourier inversion at angle zero. -/
theorem eq_zero_of_mode_bounds {o e : E3} {v : E3 → E3} {D : Set E3}
    (hinv : ∀ x ∈ D, ∀ φ, rotatePoint o e φ x ∈ D) (hv : ContinuousOn v D)
    (hbdd : ∃ M, ∀ y ∈ D, ∀ i, |v y i| ≤ M) {b : ℝ}
    (hsmall : b * ∑' n : ℤ, modeWeight n ≤ 1 / 2)
    (hmode : ∀ M : ℝ, (∀ y ∈ D, ∀ i, |v y i| ≤ M) →
      ∀ x ∈ D, ∀ i n, ‖azimuthalMode o e v x i n‖ ≤ b * M * modeWeight n) :
    ∀ x ∈ D, v x = 0 := by
  -- one halving step
  have hstep : ∀ M : ℝ, (∀ y ∈ D, ∀ i, |v y i| ≤ M) → ∀ y ∈ D, ∀ i, |v y i| ≤ M / 2 := by
    intro M hM y hy i
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hy i)
    have hcont : Continuous fun φ => ((rotatingPullback o e v y φ i : ℝ) : ℂ) := by
      have := continuous_rotatingPullback hv (hinv y hy)
      exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp this)
    have hper : Function.Periodic (fun φ => ((rotatingPullback o e v y φ i : ℝ) : ℂ)) (2 * π) :=
      fun φ => by simp only [rotatingPullback_periodic o e v y φ]
    have h := norm_le_of_modeWeight_bound two_pi_pos hcont hper (b := b * M)
      (fun n => hmode M hM y hy i n)
    simp only [rotatingPullback_zero, Complex.norm_real, Real.norm_eq_abs] at h
    calc |v y i| ≤ b * M * ∑' n : ℤ, modeWeight n := h
      _ = M * (b * ∑' n : ℤ, modeWeight n) := by ring
      _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hM0
      _ = M / 2 := by ring
  obtain ⟨M₀, hM₀⟩ := hbdd
  have hiter : ∀ k : ℕ, ∀ y ∈ D, ∀ i, |v y i| ≤ M₀ / 2 ^ k := by
    intro k
    induction k with
    | zero => simpa using hM₀
    | succ k ih =>
      intro y hy i
      have := hstep _ ih y hy i
      rwa [pow_succ, ← div_div]
  intro x hx
  ext i
  simp only [PiLp.zero_apply]
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ x hx i)
  refine abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (M₀ + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hk' : M₀ / 2 ^ k ≤ δ := by
    rw [one_div_pow] at hk
    rw [div_le_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hk
    have : M₀ ≤ (M₀ + 1) := by linarith
    calc M₀ ≤ (M₀ + 1) := this
      _ = (M₀ + 1) * 1 := by ring
      _ ≤ δ * 2 ^ k := by
        have h2 : 1 / 2 ^ k * (M₀ + 1) < δ := hk
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)] at h2
        linarith
  linarith [hiter k x hx i]

end QS
