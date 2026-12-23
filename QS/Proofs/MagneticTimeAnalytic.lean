module

public import QS.Statements.MagneticTimeAnalytic
import QS.Proofs.MagneticTimeCore
import QS.Lib.MagneticTimeSeries
import QS.Lib.MagneticTimeTaylor

/-! Proof of `QS.MagneticTimeAnalytic` from the analytic core `QS.MagneticTime.lieCoeff_bound`
(`QS/Proofs/MagneticTimeCore.lean`).

The time derivatives are `γ⁽ⁿ⁾ = bₙ ∘ γ` along a trajectory and
`∂ₜⁿ DₓΦₜ(x) = D bₙ(Φₜ x) ∘ DₓΦₜ(x)` along a flow (`QS/Lib/MagneticTimeTaylor.lean`), with
`bₙ = (B·∇)ⁿ⁻¹B`. The core gives `‖bₙ‖, ‖D bₙ‖ ≤ C n! ρⁿ` near each point of `U`; Taylor's
theorem then gives analyticity (`QS/Lib/MagneticTimeSeries.lean`). -/

namespace QS.MagneticTime

open Set Filter Metric
open scoped Topology Nat ContDiff

/-- A trajectory has the velocity `B (γ t)` at every time of its open interval. -/
private theorem traj_hasDerivAt {U : Set E3} {B : E3 → E3} {I : Set ℝ}
    {γ : ℝ → E3} (hγ : IsMagneticTrajectory U B I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt γ (B (γ t)) t :=
  (hγ.velocity t ht).hasDerivAt (hγ.isOpen.mem_nhds ht)

/-- A time radius on which a curve stays in a given ball and in a given open set. -/
private theorem exists_time_radius {F : Type*} [PseudoMetricSpace F] {f : ℝ → F} {I : Set ℝ}
    {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hf : ContinuousAt f t₀) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ball t₀ δ ⊆ I ∧ ∀ t ∈ ball t₀ δ, f t ∈ ball (f t₀) r := by
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI t₀ ht₀
  obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.1 hf r hr
  refine ⟨min ε η, lt_min hε hη, (ball_subset_ball (min_le_left _ _)).trans hεI, ?_⟩
  intro t ht
  exact hηf (lt_of_lt_of_le ht (min_le_right _ _))

/-- Trajectories are analytic. -/
theorem analyticOnNhd_traj {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (h : IsScalarMHD U B p)
    {I : Set ℝ} {γ : ℝ → E3} (hγ : IsMagneticTrajectory U B I γ) : AnalyticOnNhd ℝ γ I := by
  have hU := h.isOpen
  have hB := h.field_smooth
  have hvel : ∀ t ∈ I, HasDerivAt γ (B (γ t)) t := fun t ht => traj_hasDerivAt hγ ht
  have hsmooth := contDiffOn_traj hB hγ.isOpen hγ.interior hvel
  have hder := iteratedDeriv_traj hU hB hγ.isOpen hγ.interior hvel
  intro t₀ ht₀
  obtain ⟨r, C, ρ, hr, hρ, hb⟩ := lieCoeff_bound h (hγ.interior ht₀)
  obtain ⟨δ, hδ, hδI, hδγ⟩ :=
    exists_time_radius hγ.isOpen ht₀ (hvel t₀ ht₀).continuousAt hr
  refine analyticAt_of_iteratedDeriv_bound (C := C) hδ hρ (hsmooth.mono hδI) fun n t ht => ?_
  rw [hder (n + 1) t (hδI ht)]
  exact (hb n (γ t) (hδγ t ht)).1

/-- The first variation of a local flow is analytic in time. -/
theorem analyticOnNhd_flow_fderiv {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (h : IsScalarMHD U B p) {D : Set (ℝ × E3)} {Φ : ℝ → E3 → E3}
    (hΦ : IsLocalMagneticFlow U B D Φ) (x : E3) :
    AnalyticOnNhd ℝ (fun t => fderiv ℝ (Φ t) x) (magneticTimes D x) := by
  have hU := h.isOpen
  have hB := h.field_smooth
  set G : ℝ × E3 → E3 := Function.uncurry Φ with hGdef
  have hD := hΦ.isOpen
  have hG : ContDiffOn ℝ ∞ G D := hΦ.smooth
  have htraj : ∀ z ∈ D, IsMagneticTrajectory U B (magneticTimes D z.2) (fun t => Φ t z.2) :=
    fun z hz => hΦ.trajectory z.2 ⟨z.1, hz⟩
  have hGU : MapsTo G D U := fun z hz => (htraj z hz).interior (show z.1 ∈ magneticTimes D z.2 from hz)
  have hvel : ∀ z ∈ D, HasDerivAt (fun s => G (s, z.2)) (B (G z)) z.1 := fun z hz =>
    traj_hasDerivAt (htraj z hz) (show z.1 ∈ magneticTimes D z.2 from hz)
  have hT : IsOpen (magneticTimes D x) := hD.preimage (by fun_prop)
  set M : ℝ → E3 →L[ℝ] E3 := fun s => fderiv ℝ (fun y => G (s, y)) x with hM
  have hMeq : (fun t => fderiv ℝ (Φ t) x) = M := rfl
  rw [hMeq]
  have hsmooth : ContDiffOn ℝ ∞ M (magneticTimes D x) := contDiffOn_flow_fderiv hD hG x
  have hder := iteratedDeriv_flow_fderiv hU hB hD hG hGU hvel x
  intro t₀ ht₀
  have hz₀ : (t₀, x) ∈ D := ht₀
  obtain ⟨r, C, ρ, hr, hρ, hb⟩ := lieCoeff_bound h (hGU hz₀)
  have hcurve : ContinuousAt (fun s => G (s, x)) t₀ := (hvel (t₀, x) hz₀).continuousAt
  have hMc : ContinuousAt M t₀ := (hasDerivAt_flow_fderiv hU hB hD hG hGU hvel hz₀).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁T, hδ₁γ⟩ := exists_time_radius hT ht₀ hcurve hr
  obtain ⟨δ₂, hδ₂, -, hδ₂M⟩ := exists_time_radius hT ht₀ hMc one_pos
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδT : ball t₀ δ ⊆ magneticTimes D x := (ball_subset_ball (min_le_left _ _)).trans hδ₁T
  refine analyticAt_of_iteratedDeriv_bound (C := C * (‖M t₀‖ + 1)) hδ hρ (hsmooth.mono hδT)
    fun n t ht => ?_
  have ht₁ : t ∈ ball t₀ δ₁ := ball_subset_ball (min_le_left _ _) ht
  have ht₂ : t ∈ ball t₀ δ₂ := ball_subset_ball (min_le_right _ _) ht
  rw [hder (n + 1) t (hδT ht)]
  have hbt := (hb n (G (t, x)) (hδ₁γ t ht₁)).2
  have hMt : ‖M t‖ ≤ ‖M t₀‖ + 1 := by
    have := hδ₂M t ht₂
    rw [mem_ball, dist_eq_norm] at this
    have h2 := norm_le_insert' (M t) (M t₀)
    linarith
  calc ‖(fderiv ℝ (lieCoeff B (n + 1)) (G (t, x))).comp (M t)‖
      ≤ ‖fderiv ℝ (lieCoeff B (n + 1)) (G (t, x))‖ * ‖M t‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C * (n + 1)! * ρ ^ (n + 1)) * (‖M t₀‖ + 1) := by
        gcongr
        exact (norm_nonneg _).trans hbt
    _ = C * (‖M t₀‖ + 1) * (n + 1)! * ρ ^ (n + 1) := by ring

end QS.MagneticTime

open QS.MagneticTime in
/-- `MagneticTimeAnalytic` from the analytic core `lieCoeff_bound`. -/
public theorem QS.MagneticTimeAnalytic.proof : QS.MagneticTimeAnalytic :=
  fun _U _B _p h => ⟨fun _I _γ hγ => analyticOnNhd_traj h hγ,
    fun _D _Φ hΦ x _ => analyticOnNhd_flow_fderiv h hΦ x⟩
