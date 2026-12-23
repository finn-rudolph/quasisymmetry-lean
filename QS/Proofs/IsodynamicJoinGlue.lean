module

public import QS.Defs.IsodynamicTests
public import QS.Defs.IsodynamicSlabs
public import QS.Defs.IsodynamicModes
public import QS.Proofs.ZeroJoinHighJoin
public import QS.Proofs.ZeroJoinHighLink
public import QS.Proofs.ZeroJoinMeridianInputs
public import QS.Proofs.ZeroJoinSlab
import QS.Proofs.ZeroJoinTorus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LeftRightNhds

/-! Relate the isodynamic definitions to the common join library.
The lemmas below identify the reference, jets and four visibility tests.
`Core.join` supplies the geometry for the tests and the pressure increment.
`fixed_modes` converts `IsodynamicJoinFixedModes` into the Cartesian estimate required
by the summation in `ZeroJoinLocal`. -/

public section

namespace QS.IsoJoin

open Set Metric Filter Topology
open Meridian.High

/-- Meridian reference of an isodynamic join, with profile α. -/
noncomputable abbrev ref (d : IsoJoin) (α : ℝ → ℝ) :=
  Meridian.reference d.o d.e d.Ψ α

variable {d : IsoJoin} {α : ℝ → ℝ} {U : Set E3} {c r σ : ℝ}

theorem slow_eq (T : (E3 → ℝ) → E3 → ℝ) (J H : E3 → ℝ) (q : Block (E3 → ℝ)) :
    IsoJoin.observation T J H q.d q.a q.b q.i q.t q.m = Row.obstruction T q J H := rfl

theorem tests_eq (d : IsoJoin) (α : ℝ → ℝ) :
    let g := terms (ref d α)
    let T := Meridian.along (ref d α).T
    let q := g.block T
    d.tests α = ⟨g.J, g.Δ, g.quad T,
      IsoJoin.observation T g.J g.H q.d q.a q.b q.i q.t q.m⟩ := rfl

theorem obs_eq (d : IsoJoin) (α : ℝ → ℝ) :
    (d.tests α).obs = (terms (ref d α)).obs (Meridian.along (ref d α).T) := by
  rw [tests_eq]
  exact slow_eq _ _ _ _

theorem quad_eq (d : IsoJoin) (α : ℝ → ℝ) :
    (d.tests α).quad = (terms (ref d α)).quad (Meridian.along (ref d α).T) := rfl

/-- The four tests on the join coincide with `Meridian.High.Tests` of the reference. -/
theorem tests_iff (x : E3) : d.Tests α x ↔ Meridian.High.Tests (ref d α) x := by
  unfold IsoJoin.Tests
  dsimp only
  rw [obs_eq, quad_eq]
  constructor
  · rintro ⟨j, delta, quad, obs⟩
    exact ⟨j, delta, quad, obs⟩
  · intro h
    exact ⟨h.J, h.Δ, h.quad, h.obs⟩

theorem adapted_ref (core : d.Core) (ha : d.Adapted α U) :
    (ref d α).Adapted U d.V d.Ψ d.s d.A :=
  ⟨⟨ha.isOpen, core.unit, ha.stable, orbitMean_rotatePoint core.unit d.o d.Ψ,
     ha.smooth, ha.profile, ha.axis, ha.submersion⟩,
    ha.subset, ha.actual, ha.actualSmooth, ha.nonzero⟩

private theorem ctrl {D : ℝ → Set E3} {F : ℝ → ℝ} {k : ℝ} {g : E3 → ℝ}
    (h : IsoJoin.Controlled U D F k g) : Meridian.Controlled U D F k g :=
  ⟨h.1, h.2⟩

/-- An adapted isodynamic reference with the stated estimates satisfies `Meridian.Inputs`. -/
theorem inputs_ref (core : d.Core) (ha : d.Adapted α U) (h : d.Inputs α U c r σ) :
    Meridian.Inputs (ref d α) d.S (cthickening r d.S) U
      (joinSlab d.S d.o d.e d.Ψ c r σ)
      (d.K - rotationField d.o d.e) d.B d.Ψ (currentDefect d.B d.Φ) := by
  have s := h.slabs
  obtain ⟨t, u, v, x, y, l, a, b, j, k, f, g, i, w⟩ := h.scalars
  exact ⟨(adapted_ref core ha).regular,
    ⟨ha.isOpen, s.compact, s.inside, s.subset, s.reach, s.cone⟩, h.smooth_v, h.smooth_h,
    ⟨⟨h.nonneg, h.rapid⟩, h.departure, h.primitive, h.field, h.defect,
      h.solenoidal, h.strain, h.transport⟩,
    ⟨ctrl t, ctrl u, ctrl v, ctrl x, ctrl y, ctrl l⟩,
    ⟨ctrl a, ctrl b, ctrl j, ctrl k, ctrl f, ctrl g, ctrl i, ctrl w⟩,
    fun z hz n => ⟨(h.jets z hz n).1, (h.jets z hz n).2, h.flat_h z hz n⟩⟩

/-- The joining leaf is invariant under the rotation. -/
theorem rotates (core : d.Core) : ∀ x ∈ d.S, ∀ φ, rotatePoint d.o d.e φ x ∈ d.S :=
  rotatePoint_mem_leaf core.action.action core.unit core.action.label_invariant
    (eqOn_of_matchesRotationToAllOrders core.flat)

theorem compact (core : d.Core) : IsCompact d.S := core.band.label.compact _ core.mem

/-- The joining data for `ZeroPairingJoin` and `FiniteOrderFrontier` require the same nonzero speed. -/
theorem Core.setting (core : d.Core) (speed : d.a d.t₀ ≠ 0) :
    JoinSetting d.V d.B d.p d.s d.I d.Φ d.K d.Ψ d.A d.a d.o d.e d.t₀ :=
  ⟨core.band, core.action, core.unit, core.mem, speed, core.flat⟩

/-- The chart for the isodynamic branches has orbit parameter 1. -/
@[expose] noncomputable def Core.join (core : d.Core) (orb : d.Orbit) (speed : d.a d.t₀ ≠ 0)
    (hc : d.Center c) (ha : d.Adapted α U) (jets : d.Jets α) {A₀ : ℝ} (hα : α c = A₀) :
    Meridian.High.Join A₀ where
  V := d.V
  B := d.B
  p := d.p
  s := d.s
  I := d.I
  Φ := d.Φ
  K := d.K
  Ψ := d.Ψ
  A := d.A
  a := d.a
  o := d.o
  e := d.e
  t := d.t₀
  c := c
  α := α
  U := U
  setting := core.setting speed
  orbit := by
    obtain ⟨Y, M, N, hY, hYo⟩ := orb
    exact ⟨Y, M, N, 1, hY, hYo⟩
  hc := hc
  ha := hα
  adapted := adapted_ref core ha
  inside := ha.inside
  jets := fun x hx i => jets x hx i

/-! ## Cartesian mode bounds -/

/-- An elementary power estimate: `C F^(5/4) ≤ w F` once `0 ≤ F ≤ (w/C)^4`. -/
theorem rpow_five_quarters_le {C w F : ℝ} (hC : 0 < C) (hw : 0 ≤ w) (hF : 0 ≤ F)
    (hs : F ≤ (w / C) ^ 4) : C * F ^ ((3 : ℝ) / 2 - 1 / 4) ≤ w * F := by
  rcases hF.eq_or_lt with rfl | hF
  · rw [Real.zero_rpow (by norm_num)]; simp
  have he : (3 : ℝ) / 2 - 1 / 4 = 1 + ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [he, Real.rpow_add hF, Real.rpow_one]
  have hq : F ^ ((4 : ℕ) : ℝ)⁻¹ ≤ w / C := by
    have h1 := Real.rpow_le_rpow hF.le hs (by positivity : (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (div_nonneg hw hC.le) (by norm_num)] at h1
  have h2 : C * F ^ ((4 : ℕ) : ℝ)⁻¹ ≤ w := by
    rw [le_div_iff₀ hC] at hq
    linarith
  nlinarith

/-- **Fixed modes.** `IsodynamicJoinFixedModes` on one side (at the loss 1/4) and the inputs give
each fixed nonzero mode as `o(F)` in Cartesian components, as in `JoinSetting.fixed_mode`.
Uses `Inputs.transfer` on the three scalar modes `y`, `normal`, `u` of `modeSize`. -/
theorem fixed_modes (core : d.Core) (ha : d.Adapted α U) (h : d.Inputs α U c r σ) {n : ℤ}
    (hB : ∀ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ∀ x ∈ d.slab c r σ ε,
        let F := d.amplitude c r σ ε
        d.modeSize α x n ≤ if F = 0 then 0 else C * F ^ ((3 : ℝ) / 2 - τ)) :
    ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ M : ℝ,
      (∀ y ∈ joinSlab d.S d.o d.e d.Ψ c r σ ε, ∀ i, |(d.K - rotationField d.o d.e) y i| ≤ M) →
      ∀ x ∈ joinSlab d.S d.o d.e d.Ψ c r σ ε, ∀ i,
        ‖azimuthalMode d.o d.e (d.K - rotationField d.o d.e) x i n‖ ≤ η * M := by
  intro η hη
  obtain ⟨L, hL, hT⟩ := (inputs_ref core ha h).transfer
  obtain ⟨C, hC, ε₁, hε₁, hb⟩ := hB (1 / 4) (by norm_num)
  set w := η / L with hw
  have hw0 : 0 < w := div_pos hη hL
  have hδ : 0 < (w / C) ^ 4 := by positivity
  -- the amplitude is eventually below `(w/C)^4`
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), d.amplitude c r σ ε ≤ (w / C) ^ 4 := by
    have h1 := h.rapid 1
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < (w / C) ^ 4 :=
      nhdsWithin_le_nhds (gt_mem_nhds hδ)
    filter_upwards [h1, h2] with ε e1 e2
    rw [pow_one] at e1
    exact e1.trans e2.le
  obtain ⟨ε₂, hε₂, hε₂'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε M hM x hx i => ?_⟩
  have hε1 : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε2 : ε ∈ Ioc 0 ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hF0 : 0 ≤ d.amplitude c r σ ε := h.nonneg ε
  have hFs : d.amplitude c r σ ε ≤ (w / C) ^ 4 := hε₂' hε2
  have hsize : d.modeSize α x n ≤ w * d.amplitude c r σ ε := by
    have hbx := hb ε hε1 x hx
    dsimp only at hbx
    split_ifs at hbx with hF
    · rw [hF, mul_zero]; exact hbx
    · exact hbx.trans (rpow_five_quarters_le hC hw0.le hF0 hFs)
  set v := d.K - rotationField d.o d.e with hvdef
  set f := ref d α with hf
  have hsum : d.modeSize α x n = ‖f.mode (f.y v) x n‖ + ‖f.mode (f.d v) x n‖ +
      ‖f.mode (f.u v) x n‖ + ‖f.mode (Meridian.along f.P (f.d v)) x n‖ +
      ‖f.mode d.h x n‖ := rfl
  rw [hsum] at hsize
  have n1 := norm_nonneg (f.mode (f.y v) x n)
  have n2 := norm_nonneg (f.mode (f.d v) x n)
  have n3 := norm_nonneg (f.mode (f.u v) x n)
  have n4 := norm_nonneg (f.mode (Meridian.along f.P (f.d v)) x n)
  have n5 := norm_nonneg (f.mode d.h x n)
  have hy : ‖f.mode (f.y v) x n‖ ≤ w * d.amplitude c r σ ε := by linarith
  have hd : ‖f.mode (f.d v) x n‖ ≤ w * d.amplitude c r σ ε := by linarith
  have hu : ‖f.mode (f.u v) x n‖ ≤ w * d.amplitude c r σ ε := by linarith
  have hT' := hT ε M hM x hx n w hw0.le hy hd hu i
  rwa [hw, mul_div_cancel₀ _ hL.ne'] at hT'

end QS.IsoJoin
