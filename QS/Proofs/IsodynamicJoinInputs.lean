module

public import QS.Statements.IsodynamicJoinInputs
import QS.Proofs.ZeroJoinMeridianInputs
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.IsodynamicJoinGeometryLeaf
import QS.Proofs.IsodynamicJoinGeometryLocal
import QS.Lib.Vector3
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! A common reference at any pairing (`statements/IsodynamicJoinInputs.md`).
* `JoinSetting.meridian_inputs` gives the common reference at any pairing.
* The speed (`speed_ne_zero`): at zero pairing `no_common_zero`. At nonzero pairing,
  zero speed gives `|B|² K = A B` on `S` by the decomposition, and `K = R` there, so
  `ρ |B| = |A|`; constant strength on `S` makes `ρ` constant on the compact leaf, which the
  height maximum and Lagrange exclude (`IsodynamicJoin.x_not_const`).
* The lemmas `of_adapted` and `of_inputs` translate `Meridian.Adapted` and `Meridian.Inputs` into
  the corresponding conditions of `IsoJoin`. The containment `S ⊆ U` comes from the slabs at the
  largest radius. -/

namespace QS.JoinInputs

open Set Metric IsodynamicJoin
open scoped ContDiff

/-- The speed does not vanish at an isodynamic join, at either pairing. -/
public theorem speed_ne_zero {d : IsoJoin} (hd : d.Valid) : d.a d.t₀ ≠ 0 := by
  intro h0
  have hA : d.A d.t₀ ≠ 0 :=
    (hd.action.no_common_zero d.t₀ hd.mem).resolve_right fun h => h h0
  obtain ⟨Y, hY⟩ := hd.leaves.chart
  have hK := eqOn_of_matchesRotationToAllOrders hd.flat
  -- `|B|² R = A B` on the joining leaf
  have key : ∀ y ∈ leaf d.V d.s d.t₀,
      strengthSq d.B y • rotationField d.o d.e y = d.A d.t₀ • d.B y := by
    intro y hy
    have h1 := hd.action.decomposition y hy.1
    rw [hy.2, h0, zero_smul, add_zero, hK hy] at h1
    exact h1
  have hB : ∀ y ∈ leaf d.V d.s d.t₀, 0 < ‖d.B y‖ := fun y hy =>
    norm_pos_iff.2 (hd.band.equilibrium.nonzero y hy.1)
  have hR : ∀ y ∈ leaf d.V d.s d.t₀, rotationField d.o d.e y ≠ 0 := fun y hy => by
    rw [← hK hy]; exact hd.action.action.nonzero y hy.1
  -- `ρ |B| = |A|` on the joining leaf
  have hnorm : ∀ y ∈ leaf d.V d.s d.t₀,
      ‖rotationField d.o d.e y‖ * ‖d.B y‖ = |d.A d.t₀| := by
    intro y hy
    have h1 := congrArg norm (key y hy)
    have hF : strengthSq d.B y = ‖d.B y‖ ^ 2 := rfl
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hF,
      abs_of_nonneg (sq_nonneg _)] at h1
    apply mul_left_cancel₀ (hB y hy).ne'
    linear_combination h1
  have hy₀ : Y 0 ∈ leaf d.V d.s d.t₀ := chart_mem hY 0
  apply x_not_const hd.band.label.isOpen hd.band.label.smooth hd.band.label.regular hY
    (hd.band.label.compact _ hd.mem) hd.unit hR (‖rotationField d.o d.e (Y 0)‖ ^ 2)
  intro y hy
  have hst : ‖d.B y‖ = ‖d.B (Y 0)‖ := hd.leaves.constant y hy (Y 0) hy₀
  have h1 := hnorm y hy
  have h2 := hnorm (Y 0) hy₀
  rw [hst] at h1
  have : ‖rotationField d.o d.e y‖ = ‖rotationField d.o d.e (Y 0)‖ :=
    mul_right_cancel₀ (hB _ hy₀).ne' (h1.trans h2.symm)
  rw [this]

/-- A meridian reference adapted on `U` with `S ⊆ U` is adapted to the isodynamic join. -/
private theorem of_adapted {d : IsoJoin} {α : ℝ → ℝ} {U : Set E3} (inside : d.S ⊆ U)
    (ha : (Meridian.reference d.o d.e d.Ψ α).Adapted U d.V d.Ψ d.s d.A) :
    d.Adapted α U :=
  ⟨inside, ha.subset, ha.regular.isOpen, ha.regular.stable, ha.regular.axis,
    ha.regular.smooth, ha.regular.submersion, ha.nonzero, ha.regular.profile,
    ha.actualSmooth, ha.actual⟩

private theorem of_ctrl {U : Set E3} {D : ℝ → Set E3} {F : ℝ → ℝ} {k : ℝ} {g : E3 → ℝ}
    (h : Meridian.Controlled U D F k g) : IsoJoin.Controlled U D F k g :=
  ⟨h.smooth, h.bound⟩

/-- The meridian estimates on the same slab, departure, field, primitive and defect give every field
of `IsoJoin.Inputs`. -/
private theorem of_inputs {d : IsoJoin} {α : ℝ → ℝ} {U : Set E3} {c r σ : ℝ}
    (h : Meridian.Inputs (Meridian.reference d.o d.e d.Ψ α) d.S (cthickening r d.S) U
      (joinSlab d.S d.o d.e d.Ψ c r σ)
      (d.K - rotationField d.o d.e) d.B d.Ψ (currentDefect d.B d.Φ)) :
    d.Inputs α U c r σ := by
  have s := h.slabs
  have e := h.estimates
  have p := h.forcing
  have w := h.unknowns
  exact ⟨⟨s.compact, s.inside, s.subset, s.reach, s.cone⟩, h.smooth_v, h.smooth_H,
    e.rapid.nonneg, e.rapid.small, e.departure, e.primitive, e.field, e.defect,
    e.solenoidal, e.strain, e.transport,
    ⟨of_ctrl p.Ta, of_ctrl p.Tu, of_ctrl p.Xd, of_ctrl p.Xa, of_ctrl p.Py, of_ctrl p.PH,
      of_ctrl w.a, of_ctrl w.d, of_ctrl w.u, of_ctrl w.y, of_ctrl w.defect,
      of_ctrl w.e, of_ctrl w.s₀, of_ctrl w.weighted⟩,
    fun z hz n => ⟨(h.jets z hz n).1, (h.jets z hz n).2.1⟩,
    fun z hz n => (h.jets z hz n).2.2⟩

end QS.JoinInputs

open QS QS.JoinInputs in
public theorem QS.IsodynamicJoinInputs.proof : QS.IsodynamicJoinInputs := by
  intro d hd c hc
  have hset : JoinSetting d.V d.B d.p d.s d.I d.Φ d.K d.Ψ d.A d.a d.o d.e d.t₀ :=
    ⟨hd.band, hd.action, hd.unit, hd.mem, speed_ne_zero hd, hd.flat⟩
  obtain ⟨α, U, hα, ha, r₀, hr₀, hin⟩ := hset.meridian_inputs hc
  have hS : d.S ⊆ U := fun x hx =>
    (hin r₀ ⟨hr₀, le_rfl⟩ 1 (Or.inl rfl)).slabs.inside (Metric.self_subset_cthickening _ hx)
  exact ⟨α, U, hα, of_adapted hS ha, r₀, hr₀, fun r hr σ hσ => of_inputs (hin r hr σ hσ)⟩
