module

public import QS.Lib.ParticularAlgTransfer
public import QS.Lib.PressureRowModelVars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-! The moving subinterval for `ParticularAlgebraicity` and propagation of its conclusion
on analytic data. No regularity at an endpoint is used. -/

@[expose] public section

namespace QS.ParticularAlg

open PressureRowModel Filter Topology Metric
open scoped ContDiff

variable {J U : Set ℝ} {d : PressureData}

theorem regular_restrict (hr : d.RegularOn J) (h : U ⊆ J) (ho : IsOpen U) : d.RegularOn U where
  isOpen := ho
  transverse := hr.transverse
  positive := fun l hl => hr.positive l (h hl)
  curvature := hr.curvature.mono h
  torsion := hr.torsion.mono h
  tilt := hr.tilt.mono h
  modes := by
    intro j m hj hs
    obtain ⟨a, b, h'⟩ := hr.modes j m hj hs
    exact ⟨a.mono h, b.mono h, fun l hl => h' l (h hl)⟩

theorem particular_restrict (h : U ⊆ J) (hp : d.ParticularThrough J 2) :
    d.ParticularThrough U 2 :=
  fun j m hj hs l hl => hp j m hj hs l (h hl)

theorem p4_restrict (h : U ⊆ J) (hp : Pressure.P4 d J) : Pressure.P4 d U :=
  ⟨fun l hl => hp.1 l (h hl), fun l hl => hp.2 l (h hl)⟩

theorem trig_restrict {f : ℝ → ℝ} (h : U ⊆ J) (hp : Pressure.IsTrigOn f J) :
    Pressure.IsTrigOn f U := by
  obtain ⟨w, M, c, A, B, hn, he⟩ := hp
  exact ⟨w, M, c, A, B, hn, fun l hl => he l (h hl)⟩

theorem smooth_Gc (hr : d.RegularOn J) : ContDiffOn ℝ ∞ d.Gc J :=
  ((contDiffOn_pD hr).pow 2).add ((contDiffOn_Yc hr).pow 2)

theorem subarc (hj : IsPreconnected J) (hr : d.RegularOn J) (hm : d.MovesOn J) :
    ∃ U ⊆ J, U.Nonempty ∧ IsOpen U ∧ IsPreconnected U ∧
      (∀ l ∈ U, deriv d.k l ≠ 0) ∧
      ((∀ l ∈ U, 0 < d.Gc l) ∨ (∀ l ∈ U, d.Gc l = 0)) := by
  obtain ⟨s, hs, hne⟩ : ∃ s ∈ J, deriv d.k s ≠ 0 := by
    by_contra! h
    obtain ⟨a, ha, b, hb, hab⟩ := hm
    exact hab (hr.isOpen.is_const_of_deriv_eq_zero hj
      (hr.curvature.differentiableOn (by simp)) (fun _ hl => h _ hl) ha hb)
  have hd : ContDiffOn ℝ ∞ (deriv d.k) J := hr.curvature.deriv_of_isOpen hr.isOpen (by rfl)
  have hc := hd.continuousOn.continuousAt
    (hr.isOpen.mem_nhds hs)
  obtain ⟨r, hr', hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hr.isOpen.mem_nhds hs) (hc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)))
  have hs' := mem_ball_self (x := s) hr'
  by_cases h : ∃ t ∈ ball s r, 0 < d.Gc t
  · obtain ⟨t, ht, hgt⟩ := h
    have hc' := (smooth_Gc hr).continuousOn.continuousAt (hr.isOpen.mem_nhds (hball ht).1)
    obtain ⟨ρ, hρ, hsm⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (isOpen_ball.mem_nhds ht) (hc'.preimage_mem_nhds (Ioi_mem_nhds hgt)))
    exact ⟨ball t ρ, fun _ hl => (hball (hsm hl).1).1, ⟨t, mem_ball_self hρ⟩, isOpen_ball,
      (convex_ball t ρ).isPreconnected, fun _ hl => (hball (hsm hl).1).2,
      .inl fun _ hl => (hsm hl).2⟩
  · refine ⟨ball s r, fun _ hl => (hball hl).1, ⟨s, hs'⟩, isOpen_ball,
      (convex_ball s r).isPreconnected, fun _ hl => (hball hl).2, .inr ?_⟩
    intro l hl
    exact le_antisymm (not_lt.mp fun hp => h ⟨l, hl, hp⟩) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The actual functions differentiated before taking formal germs. -/
noncomputable def coord (d : PressureData) : Fin 8 → ℝ → ℝ :=
  ![d.k, d.σ, d.pD, d.Yc, deriv d.pD, deriv d.Yc, deriv (deriv d.pD), deriv (deriv d.Yc)]

theorem analytic_coords (hr : d.RegularOn J) (ha : d.AnalyticOn J) :
    ∀ i, AnalyticOnNhd ℝ (coord d i) J := by
  have hp : AnalyticOnNhd ℝ d.pD J := fun l hl =>
    ((ha.1.deriv l hl).div (ha.1 l hl) (k_ne hr hl)).add
      (analyticAt_const.mul (ha.2.2 l hl))
  have hY : AnalyticOnNhd ℝ d.Yc J := fun l hl =>
    ((ha.2.1 l hl).sub analyticAt_const).add
      (analyticAt_const.div ((ha.1 l hl).pow 2) (pow_ne_zero 2 (k_ne hr hl)))
  intro i
  fin_cases i
  · exact ha.1
  · exact ha.2.2
  · exact hp
  · exact hY
  · exact hp.deriv
  · exact hY.deriv
  · exact hp.deriv.deriv
  · exact hY.deriv.deriv

theorem propagate (hj : IsPreconnected J) (hr : d.RegularOn J)
    (hm : d.MovesOn J) (ha : d.AnalyticOn J) {s : ℝ} (hs : s ∈ J)
    (hl : d.LowerAlgebraicAt s) : ∀ t ∈ J, d.LowerAlgebraicAt t :=
  fun _ ht i => algebraic_transfer hr.isOpen hj hs ht ha.1 (analytic_coords hr ha i) hm (hl i)

end QS.ParticularAlg
