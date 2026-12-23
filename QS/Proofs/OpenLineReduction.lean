module

public import QS.Statements.AnalyticOpenLine
public import QS.Proofs.OpenLineMinimum

/-! # The theorem for a field with an open line (step B13)

If one field line is not closed, non-returning trajectories exist in
every open set (step B4) and the current is tangent (step B5). A surface
through such a trajectory has dense lines (step B6). Accumulating
quasisymmetric surfaces give the rank bound (step B8), and then the field
is quasisymmetric on every surface with dense lines (step B12). On these
the ratio defects vanish (step A4). They are continuous, and the surfaces
with dense lines are dense, so they vanish everywhere, and every surface
is quasisymmetric (step A12). Then `QS.Rigidity` applies. The label is only
smooth here.
-/

public section

namespace QS

open Set Filter Topology SmoothFlow JointBoozer Analytic
open scoped ContDiff

namespace OpenLine

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}

private theorem continuous_ratio (h : IsNestedEquilibrium U Γ B p s) (v : ℝ × ℝ) :
    ContinuousOn (ratioDefect B s v) (U \ Γ) := by
  intro x hx
  have hF := frameHyp h
  have hw := contDiffAt_frameField (n := ∞) (hF.contDiffAt_field hx)
    (hF.contDiffAt_label hx) (h.nonzero x hx.1) v.1 v.2
  have hg := contDiffAt_slope (n := ∞) (hF.contDiffAt_field hx)
    (hF.contDiffAt_label hx) (h.nonzero x hx.1)
  have hd (a) := ((hg a).fderiv_right (m := ∞) le_rfl).clm_apply hw
  exact (((hg (1, 0)).mul (hd (0, 1))).sub
    ((hg (0, 1)).mul (hd (1, 0)))).continuousAt.continuousWithinAt

/-- The ratio defects vanish on the surfaces with dense lines, which fill
a dense set, and are continuous. So they vanish at all regular points. -/
theorem ratio_everywhere (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hn : ∃ x ∈ U, ¬ OnClosedLine U B x)
    (hj : TangentCurrent U Γ B s) (hr : RankBound B φ U) (v : ℝ × ℝ) :
    ∀ x ∈ U \ Γ, ratioDefect B s v x = 0 := by
  intro x hx
  by_contra he
  have ho := (continuous_ratio h v).isOpen_inter_preimage (Analytic.isOpen_regular h)
    (isOpen_ne_fun (continuous_id (X := ℝ)) (continuous_const (y := 0)))
  obtain ⟨y, hy, hi⟩ := exists_injective h hb hf hn ho (fun _ hz => hz.1.1) ⟨x, hx, he⟩
  have hyl : y ∈ leaf (U \ Γ) s (s y) := ⟨hy.1, rfl⟩
  have hq := qs_of_dense h hb hf hj hr hyl (dense_of_injective h hf hj hyl hi)
  exact hy.2 (ratioDefect_eq_zero (frameHyp h) hq v y hyl)

/-- Step B13. With a field line that is not closed and quasisymmetric
surfaces accumulating at an attained label or at the axis, the field is
quasisymmetric on every flux surface. The label need only be smooth. -/
theorem quasisymmetric_everywhere (h : IsNestedEquilibrium U Γ B p s)
    (hb : AnalyticOnNhd ℝ B U) (hn : ∃ x ∈ U, ¬ OnClosedLine U B x)
    (ha : ∃ t₀ ∈ insert 0 (s '' (U \ Γ)), AccPt t₀ (𝓟 (quasisymmetricLabels U Γ B s))) :
    ∀ t ∈ s '' (U \ Γ), IsQuasisymmetricOn (leaf (U \ Γ) s t) B s := by
  obtain ⟨φ, hf⟩ := exists_Y_flow h hb
  have hj : TangentCurrent U Γ B s := current_everywhere h hb hf hn
  have hr := rank_of_accumulation h hb hf hj ha
  have he := ratio_everywhere h hb hf hn hj hr
  intro t ht
  exact quasisymmetricOn_of_current_ratio (frameHyp h) (fun z hz => h.equilibrium.solenoidal z hz.1)
    hj (h.label.compact t ht) (h.label.connected t ht) (fun v y hy => he v y hy.1)

end OpenLine

/-- The theorem for a field with an open line, from smooth rigidity. -/
theorem AnalyticOpenLine_of (hR : Rigidity) : AnalyticOpenLine := by
  intro U Γ B p s h hb hn ha
  have hq := OpenLine.quasisymmetric_everywhere h hb hn ha
  obtain ⟨o, e, r, hc, hr, -⟩ := hR U Γ B p s (isQuasisymmetricFilling_iff.mpr ⟨h, hq⟩)
  exact ⟨hq, o, e, r, hc, hr⟩

end QS
