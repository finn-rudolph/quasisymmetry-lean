module

public import QS.Defs.BinormalMoments
public import QS.Defs.NormalJets
public import QS.Defs.PhysicalRankOneRows
import QS.Proofs.RankSliceEnergy
import QS.Proofs.SliceDriftClose
import QS.Proofs.RankSliceConic
import QS.Proofs.RankSliceDrift
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`, part two.

Every disk with the conclusions of `RankOneDisk` in L at `e = 0` satisfies the hypotheses of
part one with period `2πg`. So `E` is constant, and

* if `k` is constant, `τ` is constant (`constantOn_of_k_const`);
* if `k` varies, part one gives the travelling wave, the three tests `1, s, s² + ν²` are linearly
  independent (`tests_independent`, proved with `conic_coeffs_zero`), and the slice estimate
  (`slice_vanishes`) gives `H(0,t) = 0` for small `|t|`, which contradicts the
  strict minimum (`not_slice_vanishes`). Strictness `0 < H z` for `z ≠ 0` is all that is
  used, so a flat minimum is covered. -/

namespace QS.RankSlice

open scoped ContDiff

/-- A continuous function nonzero at `s₀` is nonzero on an open interval around it. -/
theorem exists_Ioo_ne {f : ℝ → ℝ} (hf : Continuous f) {s₀ : ℝ} (h : f s₀ ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (s₀ - ε) (s₀ + ε), f t ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hf continuous_const) s₀ h
  refine ⟨ε, hε, fun t ht => hball ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ht

/-- On a travelling wave with varying `k`, the functions `1, s, s² + ν²` are linearly independent.
Equivalently the three tests `w, -2ws, w(s² + ν²)` of the recentered row have an invertible
Gram matrix. -/
public theorem tests_independent {d : RankOne.Data} {E : ℝ} (hL : d.c.InL)
    (reg : d.RegularOn Set.univ) (ric : d.RiccatiOn Set.univ) (hE : ∀ l, d.energy l = E)
    (hwave : d.TravellingWave) (hk : ∃ l t, d.k l ≠ d.k t) {α β γ : ℝ}
    (h : ∀ l, α + β * d.s l + γ * (d.s l ^ 2 + (d.K l)⁻¹ ^ 2) = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨v, c, hw⟩ := hwave
  obtain ⟨l₀, hl₀⟩ := exists_L₀_ne reg hk
  obtain ⟨ε, hε, hx⟩ := exists_Ioo_ne (L₀_smooth reg).continuous hl₀
  have key := conic_coeffs_zero (E := E) (v := v) (c := c) (P₁ := α) (P₂ := -β / 2) (P₃ := γ)
    (w := d.K) (x := d.L₀) (y := d.y) (m := -d.s) (a := l₀ - ε) (b := l₀ + ε) (by linarith)
    ((K_smooth reg).differentiable (by simp)) ((m_smooth reg).differentiable (by simp))
    (fun l _ => K_pos reg l) (fun l _ => deriv_K reg l) (fun l _ => deriv_m hL ric l)
    (fun l _ => r_eq hE l) (fun l _ => (hw l).2.2) hx (fun l _ => by
      have := h l
      simp only [Pi.neg_apply]
      linear_combination this)
  obtain ⟨h1, h2, h3⟩ := key
  exact ⟨h1, by linarith, h3⟩

/-- The slice estimate in the original strength chart. We correct the
x derivative by a longitude derivative. The twist equation and its time
derivative, the area equation and the second derivative of the norm give
the recentered row, retaining both third derivatives of the lower jets.
The energy uses the two residuals of the travelling wave. Their weighted
squared norm satisfies a balance law with periodic flux, so the Gram
estimate and Gronwall apply without constructing a reference motion.
See `SliceDriftClose`. -/
public theorem slice_vanishes {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I) {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ}
    {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε : ℝ} (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (sig : HasPrimitiveSignature Γ K Ψ 1 ε) {c : DiskScale} {d : RankOne.Disk}
    (cov : RankOne.Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d) (rows : d.HasRows)
    (hL : d.data.c.InL) (he : d.data.c.e = 0) {E : ℝ} (hmom : d.data.HasDriftingMoments E)
    (hwave : d.data.TravellingWave) (hk : ∃ l t, d.data.k l ≠ d.data.k t)
    (hind : ∀ α β γ : ℝ,
      (∀ l, α + β * d.data.s l + γ * (d.data.s l ^ 2 + (d.data.K l)⁻¹ ^ 2) = 0) →
        α = 0 ∧ β = 0 ∧ γ = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → d.H (0, t) = 0 :=
  SliceDrift.Chart.vanish cov.disk rows hL hwave hind

/-- A strict minimum cannot vanish on a segment of the slice, however flat it is. -/
public theorem not_slice_vanishes {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}
    (disk : RankOne.IsStrengthDisk U B p d) (h : ∃ δ > 0, ∀ t : ℝ, |t| < δ → d.H (0, t) = 0) :
    False := by
  obtain ⟨δ, hδ, hH⟩ := h
  have hrad := disk.radius_pos
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min δ d.radius / 2 := ⟨_, rfl⟩
  have hmin : 0 < min δ d.radius := lt_min hδ hrad
  have ht0 : 0 < t := by rw [ht]; positivity
  have htδ : |t| < δ := by
    rw [abs_of_pos ht0, ht]
    have := min_le_left δ d.radius
    linarith
  have htr : t < d.radius := by
    rw [ht]
    have := min_le_right δ d.radius
    linarith
  have hbase : ((0 : ℝ), t) ∈ d.base := by
    show (0 : ℝ) ^ 2 + t ^ 2 < d.radius ^ 2
    nlinarith
  have hne : ((0 : ℝ), t) ≠ 0 := by
    intro h0
    have := congrArg Prod.snd h0
    simp only [Prod.snd_zero] at this
    linarith
  have hpos := (disk.strict _ hbase hne).1
  rw [hH t htδ] at hpos
  exact lt_irrefl 0 hpos

/-- The lower rows of a disk with the conclusions of `RankOneDisk`. -/
theorem lowerRowsOn_of {d : RankOne.Disk} (rows : d.HasRows) : d.data.LowerRowsOn Set.univ :=
  fun l _ => ⟨rows.rows 2 (by norm_num) (by norm_num) 0 (by norm_num) l,
    rows.rows 2 (by norm_num) (by norm_num) 1 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 0 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 1 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 2 (by norm_num) l⟩

/-- `BinormalSliceRigidity`, part two, with the free identities of `RankOneDisk` as a hypothesis. -/
public theorem part_two
    (free : ∀ (d : RankOne.Data) (J : Set ℝ), d.RegularOn J → d.RiccatiOn J → d.FreeIdentitiesOn J)
    (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (fill : IsAngularFilling U Γ B p s I) (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ)
    (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (sig : HasPrimitiveSignature Γ K Ψ 1 ε) (c : DiskScale) (d : RankOne.Disk)
    (cov : RankOne.Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d) (rows : d.HasRows)
    (hL : d.data.c.InL) (he : d.data.c.e = 0) : d.data.ConstantOn Set.univ := by
  have low := lowerRowsOn_of rows
  have reg := rows.regular
  have fr := free d.data Set.univ reg rows.riccati
  have hE : ∀ l, d.data.energy l = d.data.energy 0 :=
    energy_const hL he reg rows.periodic fr low
  obtain ⟨⟨E, hmom⟩, hTW⟩ := part_one free d.data d.period hL he reg rows.periodic rows.riccati low
  by_cases hk : ∃ l t, d.data.k l ≠ d.data.k t
  · have hwave := hTW hk
    exact (not_slice_vanishes cov.disk (slice_vanishes fill core sig cov rows hL he hmom hwave hk
      fun _ _ _ hrel => tests_independent hL reg rows.riccati hE hwave hk hrel)).elim
  · push Not at hk
    exact constantOn_of_k_const reg hE fun l => hk l 0

end QS.RankSlice
