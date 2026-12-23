module

public import QS.Defs.FlatCollar
public import QS.Defs.RotationJets
public import QS.Statements.FamilyTranslation
public import QS.Statements.TranslationDefect
import QS.Proofs.FrontierBand
import QS.Proofs.PropagateFlat
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.FlatFrontierMean
import QS.Proofs.FlatFrontierMeridian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The normalized collar.

On a band interval `J ∋ t₀` with positive speed `w`, use `FamilyTranslation` and
`TranslationDefect` to construct the primitive `Ψ = ψ ∘ s` with `ψ(t) = ∫_{t₀}^t w`,
`∇Ψ = w(s) ∇s = B × Z`, vanishing on the join, the pairing profile `A = A_s ∘ ψ⁻¹` in flux
(smooth by the inverse function theorem), and the form `l` of `TranslationDefect`.

`exists_productChart`: the product chart `χ(ψ, m, φ) = T_φ Fl^X_ψ(γ₀(m))` with
`X = ∇ψ̄/|∇ψ̄|²`, `ψ̄` the rotation mean of `Ψ`, `γ₀` the meridian of the join by arclength, on
`[-ε, ε] × ℝ²` inside a given collar `W` (`IsProductChart`). The meridian comes from the torus
chart `X t₀` of the join, on which the rotations are the translations by `v (N, M)`
(`FlatFrontierChart.exists_meridian`); the chart from the meridian and a uniform flow near the
join (`FlatFrontierChart.isChart_of_meridian`).

The construction uses these facts.
* `Z = R` on the join by continuity from below, so the join is invariant under every rotation
  (`join_invariant`, by ZeroJoinTorus);
* the collar `W`, a thickening of the join (`exists_collar`);
* the rotation mean `ψ̄` is smooth on `W`, invariant, zero on the join with `dψ̄ = dΨ` there
  (`FlatFrontierMean`), `dψ̄ ≠ 0` on a smaller collar (`exists_subcollar`), and `∇ψ̄` is
  equivariant there;
* the slabs are compact (one period of both angles covers them, by the fibers), so the slab
  maxima `F_τ = max_{D_τ} |Z - R|` exist (`IsProductChart.isGreatest_slab`). -/

public section

namespace QS.FlatFrontierCollar

open Set Filter Topology
open scoped ContDiff

/-- The chart conditions of `FlatCollar.Valid`: all of them except the slab maxima `maximum`,
which follow (`IsProductChart.isGreatest_slab`). -/
structure IsProductChart (d : FlatCollar) : Prop where
  op : IsOpen d.W
  sub : d.W ⊆ d.V
  stable : ∀ y ∈ d.W, ∀ φ : ℝ, rotatePoint d.o d.e φ y ∈ d.W
  off_axis : ∀ y ∈ d.W, rotationField d.o d.e y ≠ 0
  width : 0 < d.ε
  length : 0 < d.L
  chart : ∀ u ∈ d.box, ContDiffAt ℝ ∞ d.χ u ∧ Function.Bijective (fderiv ℝ d.χ u) ∧
    d.χ u ∈ d.W ∧ d.mean (d.χ u) = u.1 ∧ gradient d.mean (d.χ u) ≠ 0
  fibers : ∀ u ∈ d.box, ∀ v ∈ d.box, d.χ u = d.χ v ↔
    u.1 = v.1 ∧ (∃ i : ℤ, u.2.1 - v.2.1 = (i : ℝ) * d.L) ∧ SameAngle u.2.2 v.2.2
  central : d.slab 0 = leaf d.V d.s d.t₀
  meridian : ∃ a : E3, ‖a‖ = 1 ∧ inner ℝ a d.e = 0 ∧
    ∀ m : ℝ, ‖deriv (fun z => d.χ (0, z, 0)) m‖ = 1 ∧
      ∃ r z : ℝ, 0 < r ∧ d.χ (0, m, 0) = d.o + r • a + z • d.e
  rotation : ∀ r ∈ Set.Icc (-d.ε) d.ε, ∀ m φ : ℝ,
    d.χ (r, m, φ) = rotatePoint d.o d.e φ (d.χ (r, m, 0))
  flow : ∀ u ∈ d.box, fderiv ℝ d.χ u (1, 0, 0) =
    (‖gradient d.mean (d.χ u)‖ ^ 2)⁻¹ • gradient d.mean (d.χ u)

/-- **The product chart**. Given a frontier setting with the known side below, positive speed, the
radial primitive vanishing on the join, the pairing profile in flux and the form `l`; `Z = R`
on the rotation-invariant join; a rotation-invariant collar `W ⊆ V` of the join off the axis;
and the rotation mean `ψ̄ = d.mean`, smooth on `W`, invariant, zero on the join with
`dψ̄ = dΨ` there, `dψ̄ ≠ 0` on `W` and `∇ψ̄` equivariant on `W`: there are a meridian length
`L`, a width `ε` and the product chart `χ` into `W`. The slab maxima `F` play no part.

On the join the action is the rotation (`flow_eq_rotatePoint_of_mem`), so the
rotations translate the angles of the torus chart `X t₀` by `v (N, M)`; this gives the meridian
(`exists_meridian`), and `isChart_of_meridian` the chart. Only the torus chart, the action and
the facts on `W` and `ψ̄` are used. -/
theorem exists_productChart (d : FlatCollar)
    (_hfront : FrontierSetting d.V d.B d.p d.s d.I d.X d.M d.N d.Φ d.Z d.o d.e d.t₀)
    (_hbelow : MatchesRotationOn d.V d.s (d.I ∩ Iio d.t₀) d.Z d.o d.e)
    (_hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (_hspeed : ContDiffOn ℝ ∞ d.w d.I) (_hpos : ∀ t ∈ d.I, 0 < d.w t)
    (_hprim : IsActionPrimitive d.V d.B d.Z d.Ψ) (_hrad : HasRadialPrimitive d.V d.s d.I d.Ψ d.w)
    (_hcent : ∀ x ∈ leaf d.V d.s d.t₀, d.Ψ x = 0)
    (_hprof : ContDiffOn ℝ ∞ d.A (d.Ψ '' d.V))
    (_hpair : ∀ x ∈ d.V, angularPairing d.B d.Z x = d.A (d.Ψ x))
    (_hl : ContDiffOn ℝ ∞ d.l d.V)
    (_hform : ∀ x ∈ d.V, ∀ ξ : E3,
      lieMagneticForm d.B d.Z x ξ = d.l x * inner ℝ (gradient d.s x) ξ)
    (_hZR : EqOn d.Z (rotationField d.o d.e) (leaf d.V d.s d.t₀))
    (_hinv : ∀ x ∈ leaf d.V d.s d.t₀, ∀ v : ℝ,
      rotatePoint d.o d.e v x ∈ leaf d.V d.s d.t₀)
    (_hW : IsOpen d.W) (_hWV : d.W ⊆ d.V)
    (_hstable : ∀ y ∈ d.W, ∀ φ : ℝ, rotatePoint d.o d.e φ y ∈ d.W)
    (_haxis : ∀ y ∈ d.W, rotationField d.o d.e y ≠ 0) (_hjoin : leaf d.V d.s d.t₀ ⊆ d.W)
    (_hmean : ContDiffOn ℝ ∞ d.mean d.W)
    (_hmean_inv : ∀ y : E3, ∀ φ : ℝ, d.mean (rotatePoint d.o d.e φ y) = d.mean y)
    (_hmean_zero : ∀ x ∈ leaf d.V d.s d.t₀, d.mean x = 0)
    (_hdmean : ∀ x ∈ leaf d.V d.s d.t₀, fderiv ℝ d.mean x = fderiv ℝ d.Ψ x)
    (_hmean_reg : ∀ y ∈ d.W, fderiv ℝ d.mean y ≠ 0)
    (_hmean_eqv : ∀ y ∈ d.W, ∀ φ : ℝ, gradient d.mean (rotatePoint d.o d.e φ y) =
      rotateVector d.e φ (gradient d.mean y)) :
    ∃ (χ : ℝ × ℝ × ℝ → E3) (L ε : ℝ), ∀ F : ℝ → ℝ,
      IsProductChart ({ d with χ := χ, L := L, ε := ε, F := F } : FlatCollar) := by
  have hI := _hfront.band.label.interval_open
  have hchart := _hfront.translation.family.chart d.t₀ _hfront.mem
  -- the torus chart of the join is smooth
  have hYs : ContDiff ℝ ∞ (d.X d.t₀) := by
    have hsm := _hfront.translation.family.smooth
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry d.X) (d.t₀, u) :=
      hsm.contDiffAt (prod_mem_nhds (hI.mem_nhds _hfront.mem) univ_mem)
    exact h1.comp u (contDiffAt_const.prodMk contDiffAt_id)
  have horbit := _hfront.translation.orbit d.t₀ _hfront.mem
  -- on the join the action is the rotation, a translation of the torus angles
  have hmemΦ : ∀ x ∈ leaf d.V d.s d.t₀, ∀ v : ℝ, d.Φ v x ∈ leaf d.V d.s d.t₀ := by
    intro x hx v
    rw [← hchart.range_eq] at hx ⊢
    obtain ⟨u, rfl⟩ := hx
    exact ⟨_, ((horbit u).2 v).symm⟩
  have hΦT := FlatFrontierChart.flow_eq_rotatePoint_of_mem _hfront.translation.action
    _hfront.unit (fun x (hx : x ∈ leaf d.V d.s d.t₀) => hx.1) _hZR hmemΦ
  have hrot : ∀ (u : ℝ × ℝ) (v : ℝ), rotatePoint d.o d.e v (d.X d.t₀ u) =
      d.X d.t₀ (u + v • ((d.N : ℝ), (d.M : ℝ))) := by
    intro u v
    have hu : d.X d.t₀ u ∈ leaf d.V d.s d.t₀ := by
      rw [← hchart.range_eq]; exact mem_range_self u
    rw [← hΦT _ hu v]
    have := (horbit u).2 v
    simpa using this
  -- the meridian and the chart
  obtain ⟨γ, Lm, a, hγ⟩ := FlatFrontierChart.exists_meridian _hfront.unit hYs hchart.range_eq
    hchart.fibers hchart.immersion _hfront.translation.coprime hrot
    (fun x hx => _haxis x (_hjoin hx))
  have H : FlatFrontierChart.ChartHyp d.o d.e (leaf d.V d.s d.t₀) d.W d.mean :=
    ⟨_hfront.unit, _hfront.band.label.compact d.t₀ _hfront.mem, _hinv, _hW, _hjoin, _hstable,
      _haxis, _hmean, _hmean_inv, _hmean_zero, _hmean_reg, _hmean_eqv⟩
  obtain ⟨χ, ε, hc⟩ := FlatFrontierChart.isChart_of_meridian H hγ
  refine ⟨χ, Lm, ε, fun F => ?_⟩
  exact
    { op := _hW
      sub := _hWV
      stable := _hstable
      off_axis := _haxis
      width := hc.width
      length := hc.length
      chart := fun u hu => hc.chart u hu.1
      fibers := fun u hu v hv => hc.fibers u v hu.1 hv.1
      central := hc.central
      meridian := hc.meridian
      rotation := hc.rotation
      flow := fun u hu => hc.flow u hu.1 }

section Join

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
  {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}

/-- **The join.** Continuity from below gives `Z = R` on `S₀` (indeed `Z - R` is flat there).
Uniqueness for `x' = R x` identifies the action on `S₀` with rotation, so `S₀` is invariant under
every rotation. -/
theorem join_invariant (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hbelow : MatchesRotationOn V s (I ∩ Iio t₀) Z o e)
    (hs : ∀ x ∈ V, ∀ v : ℝ, s (Φ v x) = s x) :
    EqOn Z (rotationField o e) (leaf V s t₀) ∧
      (∀ x ∈ leaf V s t₀, ∀ v : ℝ, rotatePoint o e v x ∈ leaf V s t₀) ∧
      MatchesRotationToAllOrders (leaf V s t₀) Z o e := by
  have L := h.band.label
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 (L.interval_open.mem_nhds h.mem)
  have hm : MatchesRotationOn V s (Ioo l t₀) Z o e := fun t ht =>
    hbelow t ⟨hsub ⟨ht.1, ht.2.trans hu⟩, ht.2⟩
  have hflat : MatchesRotationToAllOrders (leaf V s t₀) Z o e :=
    matchesRotationToAllOrders_of_below L.isOpen L.smooth L.regular
      h.translation.action.generator_smooth hl hm
  have hK : EqOn Z (rotationField o e) (leaf V s t₀) := eqOn_of_matchesRotationToAllOrders hflat
  exact ⟨hK, rotatePoint_mem_leaf h.translation.action h.unit hs hK, hflat⟩

/-- **The collar** `U₀`: an open thickening of the join inside `V`, off the axis and invariant
under every rotation. -/
theorem exists_collar (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hZR : EqOn Z (rotationField o e) (leaf V s t₀))
    (hinv : ∀ x ∈ leaf V s t₀, ∀ v : ℝ, rotatePoint o e v x ∈ leaf V s t₀) :
    ∃ W : Set E3, IsOpen W ∧ W ⊆ V ∧ (∀ y ∈ W, ∀ φ : ℝ, rotatePoint o e φ y ∈ W) ∧
      (∀ y ∈ W, rotationField o e y ≠ 0) ∧ leaf V s t₀ ⊆ W := by
  have hT : IsOpen (V ∩ {y | rotationField o e y ≠ 0}) :=
    h.band.label.isOpen.inter
      (isOpen_ne_fun (contDiff_rotationField o e).continuous continuous_const)
  have hST : leaf V s t₀ ⊆ V ∩ {y | rotationField o e y ≠ 0} := fun x hx =>
    ⟨hx.1, show rotationField o e x ≠ 0 by
      rw [← hZR hx]; exact h.translation.action.nonzero x hx.1⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    (h.band.label.compact t₀ h.mem).exists_thickening_subset_open hT hST
  exact ⟨Metric.thickening δ (leaf V s t₀), Metric.isOpen_thickening, fun y hy => (hsub hy).1,
    fun y hy φ => rotatePoint_mem_thickening h.unit hinv hy φ, fun y hy => (hsub hy).2,
    Metric.self_subset_thickening hδ _⟩

/-- **Shrinking the collar** so that `dψ̄ ≠ 0` on it: a smooth `f` on `W` with `df ≠ 0` on the
compact invariant `S` has `df ≠ 0` on a thickening of `S`. -/
theorem exists_subcollar {S W : Set E3} {f : E3 → ℝ} (he : ‖e‖ = 1) (hS : IsCompact S)
    (hSinv : ∀ x ∈ S, ∀ v : ℝ, rotatePoint o e v x ∈ S) (hW : IsOpen W) (hSW : S ⊆ W)
    (hf : ContDiffOn ℝ ∞ f W) (hfS : ∀ x ∈ S, fderiv ℝ f x ≠ 0) :
    ∃ W' : Set E3, IsOpen W' ∧ W' ⊆ W ∧ (∀ y ∈ W', ∀ φ : ℝ, rotatePoint o e φ y ∈ W') ∧
      S ⊆ W' ∧ ∀ y ∈ W', fderiv ℝ f y ≠ 0 := by
  have hc : ContinuousOn (fderiv ℝ f) W := hf.continuousOn_fderiv_of_isOpen hW (by simp)
  have hT : IsOpen (W ∩ fderiv ℝ f ⁻¹' {0}ᶜ) :=
    hc.isOpen_inter_preimage hW isOpen_compl_singleton
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_thickening_subset_open hT fun x hx => ⟨hSW hx, hfS x hx⟩
  exact ⟨Metric.thickening δ S, Metric.isOpen_thickening, fun y hy => (hsub hy).1,
    fun y hy φ => rotatePoint_mem_thickening he hSinv hy φ, Metric.self_subset_thickening hδ S,
    fun y hy => (hsub hy).2⟩

end Join

namespace IsProductChart

variable {d : FlatCollar}

/-- The slabs are compact: by the fibers, `D_τ` is the image of `[0, τ] × [0, L] × [0, 2π]`. -/
theorem isCompact_slab (hc : IsProductChart d) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ d.ε) :
    IsCompact (d.slab τ) := by
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 τ ×ˢ Icc 0 d.L ×ˢ Icc 0 (2 * Real.pi) with hK
  have hKbox : K ⊆ d.box := fun u hu =>
    ⟨⟨by linarith [hu.1.1, hc.width], hu.1.2.trans hτ⟩, mem_univ _⟩
  have hslab : d.slab τ = d.χ '' K := by
    apply Subset.antisymm
    · rintro _ ⟨⟨r, m, φ⟩, ⟨hr, -⟩, rfl⟩
      have hL := hc.length
      have hπ := Real.two_pi_pos
      set i := ⌊m / d.L⌋
      set k := ⌊φ / (2 * Real.pi)⌋
      have h1 : (i : ℝ) * d.L ≤ m := (le_div_iff₀ hL).1 (Int.floor_le _)
      have h2 : m < ((i : ℝ) + 1) * d.L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)
      have h3 : (k : ℝ) * (2 * Real.pi) ≤ φ := (le_div_iff₀ hπ).1 (Int.floor_le _)
      have h4 : φ < ((k : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)
      have hv : ((r, m - i * d.L, φ - k * (2 * Real.pi)) : ℝ × ℝ × ℝ) ∈ K :=
        ⟨hr, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hu : ((r, m, φ) : ℝ × ℝ × ℝ) ∈ d.box := ⟨(hKbox hv).1, mem_univ _⟩
      refine ⟨_, hv, (hc.fibers _ (hKbox hv) _ hu).2 ⟨rfl, ⟨-i, ?_⟩, ⟨-k, ?_⟩⟩⟩
      · push_cast; ring
      · push_cast; ring
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, ⟨hu.1, mem_univ _⟩, rfl⟩
  rw [hslab]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
    fun u hu => (hc.chart u (hKbox hu)).1.continuousAt.continuousWithinAt

/-- **The slab maxima**: `|Z - R|` attains its supremum on each slab `D_τ`, `0 < τ ≤ ε`. -/
theorem isGreatest_slab (hc : IsProductChart d) (hZ : ContinuousOn d.Z d.V) {τ : ℝ}
    (hτ : τ ∈ Ioc 0 d.ε) :
    IsGreatest ((fun y => ‖d.departure y‖) '' d.slab τ)
      (sSup ((fun y => ‖d.departure y‖) '' d.slab τ)) := by
  have hsub : d.slab τ ⊆ d.V := by
    rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
    exact hc.sub (hc.chart u ⟨⟨by linarith [hu.1, hτ.1, hτ.2], hu.2.trans hτ.2⟩,
      mem_univ _⟩).2.2.1
  have hdep : ContinuousOn d.departure d.V :=
    hZ.sub (contDiff_rotationField d.o d.e).continuous.continuousOn
  have hne : (d.slab τ).Nonempty := ⟨_, ⟨(0, 0, 0), ⟨⟨le_rfl, hτ.1.le⟩, mem_univ _⟩, rfl⟩⟩
  exact ((hc.isCompact_slab hτ.1.le hτ.2).image_of_continuousOn
    (hdep.mono hsub).norm).isGreatest_sSup (hne.image _)

end IsProductChart

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

/-- A free circle action preserving the label restricts to the part over `J`. -/
theorem freeCircleAction_sep {Φ : ℝ → E3 → E3} {Z : E3 → E3} (h : IsFreeCircleAction V Φ Z)
    (hs : ∀ x ∈ V, ∀ v : ℝ, s (Φ v x) = s x) (J : Set ℝ) :
    IsFreeCircleAction {x ∈ V | s x ∈ J} Φ Z where
  smooth := h.smooth.mono (prod_mono subset_rfl fun _ hx => hx.1)
  generator_smooth := h.generator_smooth.mono fun _ hx => hx.1
  nonzero x hx := h.nonzero x hx.1
  image_eq v := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hy : Φ v x ∈ V := by rw [← h.image_eq v]; exact ⟨x, hx.1, rfl⟩
      exact ⟨hy, by rw [hs x hx.1 v]; exact hx.2⟩
    · intro hy
      have hx : Φ (-v) y ∈ V := by rw [← h.image_eq (-v)]; exact ⟨y, hy.1, rfl⟩
      refine ⟨Φ (-v) y, ⟨hx, by rw [hs y hy.1]; exact hy.2⟩, ?_⟩
      rw [← h.add y hy.1, add_neg_cancel, h.zero y hy.1]
  zero x hx := h.zero x hx.1
  add x hx := h.add x hx.1
  free x hx := h.free x hx.1
  velocity x hx := h.velocity x hx.1

/-- The positive-speed band interval around `t₀`. -/
theorem exists_interval_pos {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w I) (hI : IsOpen I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (hpos : 0 < w t₀) :
    ∃ J : Set ℝ, IsBandInterval I J ∧ t₀ ∈ J ∧ ∀ t ∈ J, 0 < w t := by
  have hc : ContinuousAt w t₀ := hw.continuousOn.continuousAt (hI.mem_nhds ht₀)
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧ 0 < w t :=
    Filter.Eventually.and (hI.mem_nhds ht₀) (hc.eventually (lt_mem_nhds hpos))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := fun t ht => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  refine ⟨Ioo (t₀ - δ) (t₀ + δ), ⟨fun t ht => (hball (hmem t ht)).1, isOpen_Ioo,
    ordConnected_Ioo, ⟨t₀, by constructor <;> linarith⟩⟩, ⟨by linarith, by linarith⟩,
    fun t ht => (hball (hmem t ht)).2⟩

/-- The radial primitive `ψ(t) = ∫_{t₀}^t w` on a band interval. -/
theorem primitive_props {w : ℝ → ℝ} {J : Set ℝ} (hJ : IsBandInterval I J)
    (hw : ContDiffOn ℝ ∞ w I) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    (∀ t ∈ J, HasDerivAt (fun t => ∫ τ in t₀..t, w τ) (w t) t) ∧
      ContDiffOn ℝ ∞ (fun t => ∫ τ in t₀..t, w τ) J := by
  have hwJ : ContinuousOn w J := hw.continuousOn.mono hJ.1
  have hd : ∀ t ∈ J, HasDerivAt (fun t => ∫ τ in t₀..t, w τ) (w t) t := by
    intro t ht
    have hsub : uIcc t₀ t ⊆ J := hJ.2.2.1.uIcc_subset ht₀ ht
    exact intervalIntegral.integral_hasDerivAt_right ((hwJ.mono hsub).intervalIntegrable)
      (hwJ.stronglyMeasurableAtFilter hJ.2.1 t ht) (hwJ.continuousAt (hJ.2.1.mem_nhds ht))
  refine ⟨hd, (contDiffOn_infty_iff_deriv_of_isOpen hJ.2.1).2 ⟨fun t ht =>
    (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩⟩
  exact (hw.mono hJ.1).congr fun t ht => (hd t ht).deriv

theorem strictMonoOn_of_pos {ψ w : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hc : OrdConnected J)
    (hd : ∀ t ∈ J, HasDerivAt ψ (w t) t) (hpos : ∀ t ∈ J, 0 < w t) : StrictMonoOn ψ J := by
  refine strictMonoOn_of_deriv_pos (convex_iff_ordConnected.2 hc)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [hJ.interior_eq] at ht
  rw [(hd t ht).deriv]
  exact hpos t ht

/-- The profile in flux: `A_s ∘ ψ⁻¹` is smooth on `ψ(J)` when `ψ' > 0`. -/
theorem contDiffOn_comp_invFunOn {ψ w A₀ : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : OrdConnected J) (hψs : ContDiffOn ℝ ∞ ψ J) (hd : ∀ t ∈ J, HasDerivAt ψ (w t) t)
    (hpos : ∀ t ∈ J, 0 < w t) (hA : ContDiffOn ℝ ∞ A₀ J) :
    ContDiffOn ℝ ∞ (fun a => A₀ (Function.invFunOn ψ J a)) (ψ '' J) := by
  have hinj : InjOn ψ J := (strictMonoOn_of_pos hJ hc hd hpos).injOn
  have hleft : LeftInvOn (Function.invFunOn ψ J) ψ J := hinj.leftInvOn_invFunOn
  rintro _ ⟨t, ht, rfl⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hψc : ContDiffAt ℝ ∞ ψ t := hψs.contDiffAt (hJ.mem_nhds ht)
  set f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (w t) (hpos t ht).ne')
  have hf' : HasFDerivAt ψ (f' : ℝ →L[ℝ] ℝ) t := by
    have h := (hd t ht).hasFDerivAt
    convert h using 1
    ext
    simp [f']
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hloc := hψc.to_localInverse hf' hn
  have hg : ∀ᶠ y in 𝓝 t, Function.invFunOn ψ J (ψ y) = y :=
    mem_of_superset (hJ.mem_nhds ht) fun y hy => hleft hy
  have heq := (hψc.hasStrictFDerivAt hf' hn).localInverse_unique hg
  have hginv : ContDiffAt ℝ ∞ (Function.invFunOn ψ J) (ψ t) :=
    hloc.congr_of_eventuallyEq heq
  have hgt : Function.invFunOn ψ J (ψ t) = t := hleft ht
  have hA' : ContDiffAt ℝ ∞ A₀ (Function.invFunOn ψ J (ψ t)) := by
    rw [hgt]; exact hA.contDiffAt (hJ.mem_nhds ht)
  exact hA'.comp (ψ t) hginv

theorem gradient_comp {ψ : ℝ → ℝ} {c : ℝ} {x : E3} (hψ : HasDerivAt ψ c (s x))
    (hs : DifferentiableAt ℝ s x) : gradient (fun y => ψ (s y)) x = c • gradient s x := by
  have h := hψ.comp_hasFDerivAt x hs.hasFDerivAt
  simp only [gradient]
  rw [show (fun y => ψ (s y)) = ψ ∘ s from rfl, h.fderiv, map_smul]

/-- The collar from `FamilyTranslation`, `TranslationDefect` and the product chart. -/
theorem exists_flatCollar_pos (h41a : FamilyTranslation) (h41d : TranslationDefect)
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hbelow : MatchesRotationOn V s (I ∩ Iio t₀) Z o e)
    (hjet : ∀ n, HasFluxStrengthJet B X t₀ n)
    (hpos : ∃ x ∈ leaf V s t₀, 0 < inner ℝ (cross (B x) (Z x)) (gradient s x)) :
    ∃ d : FlatCollar, d.Valid ∧ IsBandInterval I d.I ∧ d.V = {x ∈ V | s x ∈ d.I} ∧
      d.B = B ∧ d.s = s ∧ d.X = X ∧ d.o = o ∧ d.t₀ = t₀ ∧ d.Z = Z ∧ d.e = e := by
  have L := h.band.label
  -- `FamilyTranslation` gives label invariance, the pairing profile and the speed
  have ha := (h41a V B p s I h.band X h.translation.family M N h.translation.coprime).2 Φ Z
    h.translation
  simp only [] at ha
  obtain ⟨hinv, A₀, w, hA₀, hw, hAw, -⟩ := ha
  -- `TranslationDefect` gives the form l
  obtain ⟨-, l, hl, hform, -⟩ := h41d V B p s I h.band X M N Φ Z h.translation
  -- the speed is positive at the join
  obtain ⟨x₀, hx₀, hx₀pos⟩ := hpos
  have hwt₀ : 0 < w t₀ := by
    rw [(hAw x₀ hx₀.1).2, hx₀.2, inner_smul_left, real_inner_self_eq_norm_sq] at hx₀pos
    simp only [conj_trivial] at hx₀pos
    by_contra hle
    push Not at hle
    nlinarith [sq_nonneg ‖gradient s x₀‖]
  -- normalization (iii): a band interval with positive speed
  obtain ⟨J, hJ, ht₀J, hwJ⟩ := exists_interval_pos hw L.interval_open h.mem hwt₀
  set V' := {x ∈ V | s x ∈ J} with hV'
  have hV'o : IsOpen V' := FrontierBand.isOpen_sep h.band hJ.2.1
  have hfront : FrontierSetting V' B p s J X M N Φ Z o e t₀ :=
    { band := FrontierBand.regularBand_sep h.band hJ
      quasisymmetric := FrontierBand.quasisymmetric_sep h.quasisymmetric hJ
      translation := ⟨FrontierBand.jointFamily_sep h.translation.family hJ.1 subset_rfl,
        h.translation.coprime,
        freeCircleAction_sep h.translation.action (fun x hx v => (hinv x hx v).1) J,
        fun t ht => h.translation.orbit t (hJ.1 ht)⟩
      unit := h.unit
      mem := ht₀J
      known := Or.inl fun t ht x hx => hbelow t ⟨hJ.1 ht.1, ht.2⟩
        (by rw [FrontierBand.leaf_sep ht.1] at hx; exact hx) }
  have hbelow' : MatchesRotationOn V' s (J ∩ Iio t₀) Z o e := fun t ht x hx =>
    hbelow t ⟨hJ.1 ht.1, ht.2⟩ (by rw [FrontierBand.leaf_sep ht.1] at hx; exact hx)
  -- the primitive
  obtain ⟨hψd, hψs⟩ := primitive_props (w := w) hJ hw ht₀J
  set ψ : ℝ → ℝ := fun t => ∫ τ in t₀..t, w τ with hψ
  have hprim : IsActionPrimitive V' B Z (fun x => ψ (s x)) := by
    refine ⟨hψs.comp (L.smooth.mono fun _ hx => hx.1) fun _ hx => hx.2, fun x hx => ?_⟩
    have hsd : DifferentiableAt ℝ s x :=
      (L.smooth.contDiffAt (L.isOpen.mem_nhds hx.1)).differentiableAt (by simp)
    rw [gradient_comp (hψd (s x) hx.2) hsd, (hAw x hx.1).2]
  have hrad : HasRadialPrimitive V' s J (fun x => ψ (s x)) w :=
    ⟨ψ, hψs, hψd, fun _ _ => rfl⟩
  have hcent : ∀ x ∈ leaf V' s t₀, ψ (s x) = 0 := by
    intro x hx
    rw [hx.2, hψ]
    exact intervalIntegral.integral_same
  -- the pairing profile in flux
  have hinj : InjOn ψ J := (strictMonoOn_of_pos hJ.2.1 hJ.2.2.1 hψd hwJ).injOn
  have hleft : LeftInvOn (Function.invFunOn ψ J) ψ J := hinj.leftInvOn_invFunOn
  have himage : (fun x => ψ (s x)) '' V' ⊆ ψ '' J := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨s x, hx.2, rfl⟩
  have hprof : ContDiffOn ℝ ∞ (fun a => A₀ (Function.invFunOn ψ J a))
      ((fun x => ψ (s x)) '' V') :=
    (contDiffOn_comp_invFunOn hJ.2.1 hJ.2.2.1 hψs hψd hwJ (hA₀.mono hJ.1)).mono himage
  have hpair : ∀ x ∈ V', angularPairing B Z x =
      (fun a => A₀ (Function.invFunOn ψ J a)) ((fun x => ψ (s x)) x) := by
    intro x hx
    simp only
    rw [hleft hx.2, (hAw x hx.1).1]
  -- the join and the collar
  obtain ⟨hZR, hjinv, hflat⟩ := join_invariant hfront hbelow' fun x hx v => (hinv x hx.1 v).1
  obtain ⟨W, hW, hWV, hWst, hWax, hWj⟩ := exists_collar hfront hZR hjinv
  -- the rotation mean on the collar
  obtain ⟨hm, hminv, hm0, hdm⟩ := FlatFrontierMean.mean_props hV'o h.unit hprim
    hfront.translation.action.generator_smooth (hfront.band.label.compact t₀ ht₀J) hjinv hflat
    hcent hW hWV hWst hWj
  have hreg0 : ∀ x ∈ leaf V' s t₀,
      fderiv ℝ (actionMean (rotatePoint o e) fun x => ψ (s x)) x ≠ 0 := by
    intro x hx
    rw [hdm x hx]
    apply fderiv_ne_zero_of_gradient_ne_zero
    have hsd : DifferentiableAt ℝ s x :=
      (L.smooth.contDiffAt (L.isOpen.mem_nhds hx.1.1)).differentiableAt (by simp)
    rw [gradient_comp (hψd (s x) hx.1.2) hsd]
    exact smul_ne_zero (hwJ _ hx.1.2).ne' (L.regular x hx.1.1)
  obtain ⟨W₁, hW₁, hW₁W, hW₁st, hW₁j, hW₁r⟩ := exists_subcollar h.unit
    (hfront.band.label.compact t₀ ht₀J) hjinv hW hWj hm hreg0
  -- the chart
  let d₀ : FlatCollar := ⟨V', B, p, s, J, X, M, N, Φ, Z, o, e, t₀, w, fun x => ψ (s x),
    fun a => A₀ (Function.invFunOn ψ J a), l, W₁, fun _ => 0, 1, 1, fun _ => 0⟩
  obtain ⟨χ, Lm, ε, hc⟩ := exists_productChart d₀ hfront hbelow' hjet
    (hw.mono hJ.1) hwJ hprim hrad hcent hprof hpair (hl.mono fun _ hx => hx.1)
    (fun x hx => hform x hx.1) hZR hjinv hW₁ (hW₁W.trans hWV) hW₁st
    (fun y hy => hWax y (hW₁W hy)) hW₁j (hm.mono hW₁W) hminv hm0 hdm hW₁r
    (FlatFrontierMean.gradient_mean_equivariant h.unit hW₁ hW₁st (hm.mono hW₁W))
  -- the slab maxima
  let F : ℝ → ℝ := fun τ =>
    sSup ((fun y => ‖(Z - rotationField o e) y‖) '' (χ '' FlatCollar.strip τ))
  have hc' := hc F
  have hZ : ContinuousOn Z V' := hfront.translation.action.generator_smooth.continuousOn
  refine ⟨{ d₀ with χ := χ, L := Lm, ε := ε, F := F },
    { frontier := hfront, below := hbelow', speed := hw.mono hJ.1, positive := hwJ,
      primitive := hprim, radial := hrad, centered := hcent, profile := hprof,
      pairing := hpair, smooth_l := hl.mono fun _ hx => hx.1,
      form := fun x hx => hform x hx.1, op := hc'.op, sub := hc'.sub, stable := hc'.stable,
      off_axis := hc'.off_axis, width := hc'.width, length := hc'.length, chart := hc'.chart,
      fibers := hc'.fibers, central := hc'.central, meridian := hc'.meridian,
      rotation := hc'.rotation, flow := hc'.flow,
      maximum := fun τ hτ => hc'.isGreatest_slab hZ hτ },
    hJ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QS.FlatFrontierCollar

end
