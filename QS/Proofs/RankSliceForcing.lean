module

public import QS.Defs.Moments
public import QS.Proofs.RankSliceConic
import QS.Proofs.PeriodicMomentConstant
import QS.Proofs.SliceDriftTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`, part one: the forcing polynomial is constant and the first moment is
stationary for nonconstant `w`.

`IsDriftSystem` is the drifting system on the whole line, with both moment laws only where
`r > 0`. From it:

* `drift_arc_S_const`: with the drift `m' = 1 + 2y/w` and the extra
  `-S'` in the second law: on a mixed arc (`x y ≠ 0`) with a nonconstant forcing polynomial,
  `S' = 0`;
* `IsDriftSystem.forcing_zero`: if `x ≠ 0` somewhere then `p₁ = p₂ = p₃ = 0`. On an interval
  with `x ≠ 0` either `y ≠ 0` somewhere (a mixed arc, `drift_arc_S_const`) or `y = 0`
  (then `S = 0`). In both cases `S' = 0` on a subinterval, `local_wave` gives `2y = v + c/w`,
  the first law gives `Π = 0`, and `conic_coeffs_zero` concludes;
* `IsDriftSystem.dd_S_zero`: then `S'' = 0` on `r > 0` and on the interior of `r = 0`, hence
  everywhere by continuity;
* `IsDriftSystem.travelling_wave`: with periodic `x, y`, `S` is constant, and
  `stationary_S_moving` gives one pair `(c, v)` on the whole line, across every zero of `r`. -/

namespace QS.RankSlice

open scoped ContDiff
open PeriodicMoment

/-- Stationarity of the first moment on a drifting mixed arc. The hypotheses are those of
`PeriodicMoment.mixed_arc_S_const` for `PeriodicMomentRigidity`, with the drift
`m' = 1 + 2y/w` instead of `m' = 2y/w`, without the mean subtractions `α, β`, and with the
extra `-S'` in the second law. The `SliceDrift` modules adapt the proof of
`PeriodicMomentRigidity`. They use the same valuation and chart theorems. The new unit term in
m' also simplifies the case of simultaneous poles of w and time. -/
public theorem drift_arc_S_const (E g lam C p₀ p₁ p₂ p₃ : ℝ) (w x y m : ℝ → ℝ) (a b : ℝ)
    (hw : ContDiff ℝ ∞ w) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hm : ContDiff ℝ ∞ m)
    (hE : 0 < E) (hpos : ∀ s ∈ Set.Ioo a b, 0 < w s)
    (hwd : ∀ s ∈ Set.Ioo a b, deriv w s = 2 * w s * x s)
    (hmd : ∀ s ∈ Set.Ioo a b, deriv m s = 1 + 2 * y s / w s)
    (hen : ∀ s ∈ Set.Ioo a b, Moments.r x y s = E - w s / 4)
    (h1 : ∀ s ∈ Set.Ioo a b, deriv (deriv (Moments.S E x y)) s =
      w s * (p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2)))
    (h2 : ∀ s ∈ Set.Ioo a b, deriv (Moments.T E g lam C w x y m) s =
      w s * (p₀ + 2 * p₁ * m s + p₂ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - deriv (Moments.S E x y) s)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hab : a < b)
    (hxy : ∀ s ∈ Set.Ioo a b, x s ≠ 0 ∧ y s ≠ 0) :
    ∀ s ∈ Set.Ioo a b, deriv (Moments.S E x y) s = 0 := by
  refine SliceDrift.mixed_arc_S_const_of_formal E g lam C 0 0 p₀ p₁ p₂ p₃ w x y m a b
    hw hx hy hm hE hpos hwd hmd hen ?_ ?_ hp hab hxy
  · simpa only [sub_zero] using h1
  · simpa only [sub_zero] using h2

/-- The drifting moment system on the whole line. The moment laws are
assumed only where `r > 0`. -/
public structure IsDriftSystem (E g lam C p₀ p₁ p₂ p₃ : ℝ) (w x y m : ℝ → ℝ) : Prop where
  w_smooth : ContDiff ℝ ∞ w
  x_smooth : ContDiff ℝ ∞ x
  y_smooth : ContDiff ℝ ∞ y
  m_smooth : ContDiff ℝ ∞ m
  w_pos : ∀ s, 0 < w s
  energy_pos : 0 < E
  w_deriv : ∀ s, deriv w s = 2 * w s * x s
  m_deriv : ∀ s, deriv m s = 1 + 2 * y s / w s
  energy : ∀ s, Moments.r x y s = E - w s / 4
  first : ∀ s, 0 < Moments.r x y s → deriv (deriv (Moments.S E x y)) s =
    w s * (p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2))
  second : ∀ s, 0 < Moments.r x y s → deriv (Moments.T E g lam C w x y m) s =
    w s * (p₀ + 2 * p₁ * m s + p₂ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - deriv (Moments.S E x y) s

/-- The first moment of periodic `x, y` is periodic. -/
public theorem S_periodic {E L : ℝ} {x y : ℝ → ℝ} (hx : Function.Periodic x L)
    (hy : Function.Periodic y L) : Function.Periodic (Moments.S E x y) L := by
  intro s
  simp only [Moments.S, Moments.r]
  rw [hx s, hy s, periodic_deriv hx s, periodic_deriv hy s]

/-- On an open set where `y = 0`, also `S = 0`. -/
theorem S_eq_zero_of_y_eqOn {E : ℝ} {x y : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hy : ∀ t ∈ U, y t = 0) {s : ℝ} (hs : s ∈ U) : Moments.S E x y s = 0 := by
  have hev : y =ᶠ[nhds s] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hs) hy
  have hd : deriv y s = 0 := by
    rw [hev.deriv_eq]
    simp
  simp only [Moments.S, Moments.r, hd, hy s hs]
  ring

variable {E g lam C p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ → ℝ}

namespace IsDriftSystem

variable (h : IsDriftSystem E g lam C p₀ p₁ p₂ p₃ w x y m)
include h

/-- On an open interval where `x ≠ 0`, some open subinterval has `S' = 0`, if the forcing
polynomial is nonconstant: a mixed arc by `drift_arc_S_const`, or else `y = 0` and `S = 0`. -/
theorem exists_stationary_arc (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) {s₀ ε : ℝ} (hε : 0 < ε)
    (hx : ∀ t ∈ Set.Ioo (s₀ - ε) (s₀ + ε), x t ≠ 0) :
    ∃ a b, a < b ∧ Set.Ioo a b ⊆ Set.Ioo (s₀ - ε) (s₀ + ε) ∧
      ∀ s ∈ Set.Ioo a b, deriv (Moments.S E x y) s = 0 := by
  have hyc : Continuous y := h.y_smooth.continuous
  by_cases hy : ∃ t ∈ Set.Ioo (s₀ - ε) (s₀ + ε), y t ≠ 0
  · obtain ⟨t, ht, hyt⟩ := hy
    have hopen : IsOpen (Set.Ioo (s₀ - ε) (s₀ + ε) ∩ {u | y u ≠ 0}) :=
      isOpen_Ioo.inter (isOpen_ne_fun hyc continuous_const)
    obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp hopen t ⟨ht, hyt⟩
    have hsub : Set.Ioo (t - δ) (t + δ) ⊆ Set.Ioo (s₀ - ε) (s₀ + ε) ∩ {u | y u ≠ 0} := by
      intro u hu
      apply hδb
      rw [Real.ball_eq_Ioo]
      exact hu
    refine ⟨t - δ, t + δ, by linarith, fun u hu => (hsub hu).1, ?_⟩
    exact drift_arc_S_const E g lam C p₀ p₁ p₂ p₃ w x y m (t - δ) (t + δ) h.w_smooth h.x_smooth
      h.y_smooth h.m_smooth h.energy_pos (fun s _ => h.w_pos s) (fun s _ => h.w_deriv s)
      (fun s _ => h.m_deriv s) (fun s _ => h.energy s)
      (fun s hs => h.first s (r_pos_of_x_ne (hx s (hsub hs).1)))
      (fun s hs => h.second s (r_pos_of_x_ne (hx s (hsub hs).1))) hp (by linarith)
      (fun s hs => ⟨hx s (hsub hs).1, (hsub hs).2⟩)
  · push Not at hy
    refine ⟨s₀ - ε, s₀ + ε, by linarith, subset_rfl, fun s hs => ?_⟩
    have hS : Moments.S E x y =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht =>
        S_eq_zero_of_y_eqOn isOpen_Ioo hy ht
    rw [hS.deriv_eq]
    simp

/-- For nonconstant `w` (some `x ≠ 0`) the forcing polynomial is constant, `p₁ = p₂ = p₃ = 0`. -/
public theorem forcing_zero (hvar : ∃ s, x s ≠ 0) : p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 := by
  by_contra hp
  obtain ⟨s₀, hs₀⟩ := hvar
  have hxc : Continuous x := h.x_smooth.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hxc continuous_const) s₀ hs₀
  have hx : ∀ t ∈ Set.Ioo (s₀ - ε) (s₀ + ε), x t ≠ 0 := by
    intro t ht
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ht
  obtain ⟨a, b, hab, hsub, hS'⟩ := h.exists_stationary_arc hp hε hx
  have hxab : ∀ s ∈ Set.Ioo a b, x s ≠ 0 := fun s hs => hx s (hsub hs)
  obtain ⟨v, c, hwave⟩ := local_wave h.w_smooth h.x_smooth h.y_smooth h.w_pos h.w_deriv h.energy
    hab hxab hS'
  have hrel : ∀ s ∈ Set.Ioo a b, p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2) = 0 := by
    intro s hs
    have hev : deriv (Moments.S E x y) =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hS'
    have h0 : deriv (deriv (Moments.S E x y)) s = 0 := by
      rw [hev.deriv_eq]
      simp
    rw [h.first s (r_pos_of_x_ne (hxab s hs)), mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (h.w_pos s).ne'
    · exact h0
  exact hp (conic_coeffs_zero hab (h.w_smooth.differentiable (by simp))
    (h.m_smooth.differentiable (by simp)) (fun s _ => h.w_pos s) (fun s _ => h.w_deriv s)
    (fun s _ => h.m_deriv s) (fun s _ => h.energy s) hwave hxab hrel)

/-- With constant forcing, `S'' = 0` everywhere: on `r > 0` by the first law, on the interior
of `r = 0` since `S = 0` there, and on the boundary by continuity. -/
public theorem dd_S_zero (hp : p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0) (s : ℝ) :
    deriv (deriv (Moments.S E x y)) s = 0 := by
  obtain ⟨rfl, rfl, rfl⟩ := hp
  set A := {t | 0 < Moments.r x y t} with hA
  have hSs : ContDiff ℝ ∞ (Moments.S E x y) := smooth_S_of h.x_smooth h.y_smooth
  have hS2 : Continuous (deriv (deriv (Moments.S E x y))) := (hSs.iterate_deriv 2).continuous
  have hAsub : A ⊆ {t | deriv (deriv (Moments.S E x y)) t = 0} := by
    intro t ht
    simp only [Set.mem_ofPred_eq]
    rw [h.first t ht]
    ring
  by_cases hcl : s ∈ closure A
  · exact (isClosed_eq hS2 continuous_const).closure_subset_iff.mpr hAsub hcl
  · rw [mem_closure_iff_nhds] at hcl
    push Not at hcl
    obtain ⟨U, hU, hUA⟩ := hcl
    obtain ⟨V, hVU, hVo, hsV⟩ := mem_nhds_iff.mp hU
    have hr0 : ∀ t ∈ V, Moments.r x y t = 0 := by
      intro t ht
      have hnot : t ∉ A := fun htA => (Set.eq_empty_iff_forall_notMem.mp hUA) t ⟨hVU ht, htA⟩
      simp only [hA, Set.mem_ofPred_eq, not_lt] at hnot
      exact le_antisymm hnot (r_nonneg x y t)
    have hS : Moments.S E x y =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hVo.mem_nhds hsV) fun t ht => S_eq_zero_of_r_zero E (hr0 t ht)
    rw [hS.deriv.deriv_eq]
    simp

/-- With constant forcing and periodic `x, y`, the first moment is stationary. -/
public theorem deriv_S_zero {L : ℝ} (hL : 0 < L) (hxp : Function.Periodic x L)
    (hyp : Function.Periodic y L) (hp : p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0) (s : ℝ) :
    deriv (Moments.S E x y) s = 0 := by
  have hSs : ContDiff ℝ ∞ (Moments.S E x y) := smooth_S_of h.x_smooth h.y_smooth
  have hS1 : ContDiff ℝ ∞ (deriv (Moments.S E x y)) := hSs.deriv'
  have hd1 : Differentiable ℝ (deriv (Moments.S E x y)) := hS1.differentiable (by simp)
  have hd0 : Differentiable ℝ (Moments.S E x y) := hSs.differentiable (by simp)
  have hc : ∀ s, deriv (Moments.S E x y) s = deriv (Moments.S E x y) 0 := fun s =>
    is_const_of_deriv_eq_zero hd1 (h.dd_S_zero hp) s 0
  have h0 : deriv (Moments.S E x y) 0 = 0 :=
    periodic_const_deriv_eq_zero hL (S_periodic hxp hyp) hd0 hc
  rw [hc s, h0]

/-- For periodic data with `x ≠ 0` somewhere, one travelling wave `(c, v)`
holds on the whole line. -/
public theorem travelling_wave {L : ℝ} (hL : 0 < L) (hxp : Function.Periodic x L)
    (hyp : Function.Periodic y L) (hvar : ∃ s, x s ≠ 0) :
    ∃ c v : ℝ, ∀ s, deriv x s = -(w s / 4) + c * y s / w s ∧
      deriv y s = -(c * x s / w s) ∧ 2 * y s = v + c / w s := by
  obtain ⟨s₁, hs₁⟩ := hvar
  exact stationary_S_moving h.w_smooth h.x_smooth h.y_smooth h.w_pos h.w_deriv h.energy
    (h.deriv_S_zero hL hxp hyp (h.forcing_zero ⟨s₁, hs₁⟩)) (r_pos_of_x_ne hs₁).ne'

end IsDriftSystem

end QS.RankSlice
