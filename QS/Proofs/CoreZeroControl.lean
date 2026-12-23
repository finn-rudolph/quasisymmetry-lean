module

public import QS.Proofs.CoreZeroArcs
public import QS.Proofs.PropagateFlat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary consequences of the first descent, including the case of an entire inactive arc.
The rotation along the arc is recovered from its constant linear part and its value at one
point. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set CoreVariation
open scoped ContDiff

noncomputable section

variable (b : Background)

def M (k : ℕ) (z : E3) := Real.sqrt (energy (b.jetOrbit k z))

/-- Uniform fitted recovery at levels 6 and 16. The three separate estimates make it explicit
which derivatives of K are used when the orbit mass is zero. -/
structure Recovery (W : Set E3) (C : ℝ) : Prop where
  pos : 0 < C
  low : ∀ z ∈ W, ∀ t ∈ Icc 0 period, ∀ j : ℕ, j ≤ 5 →
    ‖iteratedFDeriv ℝ j (b.K - fit b.K z) (b.Φ t z)‖ ≤ C * b.M 6 z
  value : ∀ z ∈ W, ∀ t, ‖b.K (b.Φ t z) - fit b.K z (b.Φ t z)‖ ≤ C * b.mass z
  linear : ∀ z ∈ W, ∀ t, ‖fderiv ℝ b.K (b.Φ t z) - crossLeftCLM (fitAxis b.K z)‖ ≤ C * b.mass z
  quadratic : ∀ z ∈ W, ‖fderiv ℝ (fderiv ℝ b.K) z‖ ≤ C * b.mass z

/-- First gain with the uniform comparison of size along an orbit. -/
structure FirstGain (W : Set E3) (C : ℝ) : Prop where
  pos : 0 < C
  bounded : ∀ z ∈ W, b.M 8 z ≤ C
  step : ∀ z ∈ W, ∀ t ∈ Icc 0 period, ∀ j : ℕ, 6 ≤ j → j ≤ 16 →
    b.M j z ≤ C * size b.Ψ (b.Φ t z) * b.M (j+1) z

variable {b} {W V : Set E3} {C D : ℝ}

theorem Ready.restrict (hw : b.Ready W) (op : IsOpen V) (hΓ : b.Γ ⊆ V) (sub : V ⊆ W) :
    b.Ready V :=
  ⟨op, hΓ, sub.trans hw.within, hw.axis.mono sub, hw.origin.mono sub,
    fun _ hx => hw.fit _ (sub hx), hw.exact_fit, hw.setting, hw.variation, hw.identity,
    hw.squeeze, hw.zero, hw.singular⟩

theorem SmallFit.restrict (h : b.SmallFit W) (op : IsOpen V) (hΓ : b.Γ ⊆ V) :
    b.SmallFit V := by
  obtain ⟨T, ht, hT, _, C, cp, hc⟩ := h
  exact ⟨T ∩ V, ht.inter op, subset_inter hT hΓ, inter_subset_right, C, cp,
    fun z hz => hc z hz.1⟩

theorem InactiveRigid.restrict {t : ℝ} (h : b.InactiveRigid W t) (sub : V ⊆ W) :
    b.InactiveRigid V t := by
  intro D c a
  exact h D c ⟨a.band, a.regular, fun x hx => ⟨sub (a.range x hx).1, (a.range x hx).2⟩,
    a.section_eq, a.speed, a.critical⟩

theorem Recovery.square (h : b.Recovery W C) (g : b.FirstGain W D) (hw : b.Ready W) :
    b.SmallFit W := by
  have hc := h.pos
  have hd := g.pos
  refine ⟨W, hw.open_fit, hw.around, Subset.rfl, C * D ^ 3, by positivity, ?_⟩
  intro z hz t ht j hj
  let s := size b.Ψ (b.Φ t z)
  have hs : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ b.Ψ) _))
  have hds : 0 ≤ D * s := by positivity
  calc
    _ ≤ C * b.M 6 z := h.low z hz t ht j hj
    _ ≤ C * (D * s * (D * s * D)) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      refine (g.step z hz t ht 6 le_rfl (by decide)).trans (mul_le_mul_of_nonneg_left ?_ hds)
      exact (g.step z hz t ht 7 (by decide) (by decide)).trans
        (mul_le_mul_of_nonneg_left (g.bounded z hz) hds)
    _ = C * D ^ 3 * s ^ 2 := by ring

/-- Along a C¹ arc the derivative of the generator is constant
if its second derivative vanishes. -/
theorem Arc.constant {t : ℝ} {D : Set ℝ} {c : ℝ → E3} (h : b.Arc W t D c)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E3 → E}
    (hf : ContDiffOn ℝ ∞ F W) (op : IsOpen W)
    (zero : ∀ v ∈ D, fderiv ℝ F (c v) = 0) {v u : ℝ} (hv : v ∈ D) (hu : u ∈ D) :
    F (c v) = F (c u) := by
  have hh : ∀ y ∈ D, HasFDerivAt (F ∘ c) (0 : ℝ →L[ℝ] E) y := by
    intro y hy
    have d := ((hf.contDiffAt (op.mem_nhds (h.range y hy).1)).differentiableAt (by simp)).hasFDerivAt
    have e := (h.regular.contDiffAt (h.band.2.1.mem_nhds hy)).differentiableAt (by simp)
    rw [zero y hy] at d
    simpa using d.comp y e.hasFDerivAt
  exact h.band.2.1.is_const_of_fderiv_eq_zero h.band.2.2.1.isPreconnected
    (fun x hx => (hh _ hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hh _ hx).fderiv) hv hu

theorem Recovery.fixed (h : b.Recovery W C) (hw : b.Ready W) (t : ℝ) :
    b.InactiveRigid W t := by
  intro D c a ha
  have hx (v : ℝ) (hv : v ∈ D) := (a.range v hv).1
  have zero (v : ℝ) (hv : v ∈ D) : b.mass (c v) = 0 :=
    le_antisymm (not_lt.mp (ha v hv)) (Real.sqrt_nonneg _)
  have val (v : ℝ) (hv : v ∈ D) (u : ℝ) :
      b.K (b.Φ u (c v)) = fit b.K (c v) (b.Φ u (c v)) := by
    have he := h.value _ (hx v hv) u
    rw [zero v hv, mul_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)
  have lin (v : ℝ) (hv : v ∈ D) (u : ℝ) :
      fderiv ℝ b.K (b.Φ u (c v)) = crossLeftCLM (fitAxis b.K (c v)) := by
    have he := h.linear _ (hx v hv) u
    rw [zero v hv, mul_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)
  have quad (v : ℝ) (hv : v ∈ D) : fderiv ℝ (fderiv ℝ b.K) (c v) = 0 := by
    have he := h.quadratic _ (hx v hv)
    rw [zero v hv, mul_zero] at he
    have ez {F : Type} [NormedAddCommGroup F] (x : F) (h : ‖x‖ ≤ 0) : x = 0 := norm_le_zero_iff.mp h
    exact ez (fderiv ℝ (fderiv ℝ b.K) (c v)) he
  have base (v : ℝ) (hv : v ∈ D) :
      fderiv ℝ b.K (c v) = crossLeftCLM (fitAxis b.K (c v)) := by
    have he := lin v hv 0
    rw [b.core.extended.action.zero _ (hw.within (hx v hv)).1] at he
    exact he
  obtain ⟨v₀, hv₀⟩ := a.band.2.2.2
  let o := fitOrigin b.K (c v₀)
  let e := fitAxis b.K (c v₀)
  have hk := hw.setting.generator_smooth.mono hw.within
  have same (v : ℝ) (hv : v ∈ D) : crossLeftCLM (fitAxis b.K (c v)) = crossLeftCLM e :=
    (base _ hv).symm.trans ((a.constant (hk.fderiv_of_isOpen hw.open_fit (by simp))
      hw.open_fit quad hv hv₀).trans (base _ hv₀))
  let R := rotationField o e
  have dr (x : E3) : fderiv ℝ R x = crossLeftCLM e := by
    ext1 u
    rw [show R = rotationField o e from rfl, fderiv_rot_apply, crossLeftCLM_apply]
  have van (v : ℝ) (hv : v ∈ D) : fderiv ℝ (b.K - R) (c v) = 0 := by
    have d := (hk.contDiffAt (hw.open_fit.mem_nhds (hx v hv))).differentiableAt (by simp)
    rw [fderiv_sub d (differentiableAt_rot o e _), base v hv, dr, same v hv, sub_self]
  have eq (v : ℝ) (hv : v ∈ D) : b.K (c v) = R (c v) := by
    have hv' := a.constant (hk.sub (contDiff_rot o e).contDiffOn) hw.open_fit van hv hv₀
    exact sub_eq_zero.mp (hv'.trans (sub_eq_zero.mpr (hw.fit _ (hx _ hv₀)).velocity))
  refine ⟨o, e, (hw.fit _ (hx _ hv₀)).unit, fun v hv u => ⟨?_, ?_⟩⟩
  · let x := b.Φ u (c v)
    have diff (y : E3) : fit b.K (c v) y - fit b.K (c v) (c v) = R y - R (c v) := by
      simp only [fit, R, rotationField_eq_crossLeftCLM, same v hv, ← map_sub,
        sub_sub_sub_cancel_right]
    have hh := diff x
    have basefit : fit b.K (c v) (c v) = b.K (c v) := (hw.fit _ (hx v hv)).velocity.symm
    rw [basefit, eq _ hv] at hh
    exact (val v hv u).trans (sub_left_inj.mp hh)
  · exact (lin v hv u).trans ((same v hv).trans (dr _).symm)

end

end QS.CoreZero.Background
