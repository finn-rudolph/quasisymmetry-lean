module

public import QS.Proofs.FlatFrontierProjection
public import QS.Proofs.FlatFrontierDescent
import QS.Proofs.FamilyTranslationBasic
import QS.Proofs.FlatFrontierEstimatesMean
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Project the zero-azimuth section to its actual level, then apply
the true action. The periods agree exactly, even away from the join. -/

@[expose] public section

namespace QS.FlatFrontierLevel

open Set Filter Topology FlatCollar
open scoped ContDiff

/-- A map on a two-sided neighbourhood of the join, specified in the product chart. -/
structure Param (d : FlatCollar) (a : ℝ) (P : ℝ × E3 → E3) (G : E3 → E3) : Prop where
  width : 0 < a
  le : a ≤ d.ε
  proj : Projection d a P
  smooth : ContDiffOn ℝ ∞ G (d.χ '' region a)
  formula : ∀ u ∈ region a, G (d.χ u) = d.Φ u.2.2 (P (u.1, d.χ (u.1, u.2.1, 0)))

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem exists_param : ∃ a P G, Param d a P G := by
  obtain ⟨b, t, ht⟩ := exists_labelInverse hv
  obtain ⟨P, hP⟩ := exists_projection hv ht
  let a := min b d.ε
  have ha : 0 < a := lt_min ht.width hv.width
  have haε : a ≤ d.ε := min_le_right _ _
  have hab : a ≤ b := min_le_left _ _
  have hp : Projection d a P := by
    refine ⟨fun r hr => hP.smooth r (hr.trans_le hab),
      fun r hr => hP.maps r (hr.trans_le hab), fun r hr => hP.level r (hr.trans_le hab),
      fun r hr => hP.fixes r (hr.trans_le hab)⟩
  let q (u : ℝ × ℝ × ℝ) := (u.1, u.2.1, (0 : ℝ))
  have hbox (u) (hu : u ∈ region a) : q u ∈ d.box := region_box haε (show q u ∈ region a from hu)
  have hm (u) (hu : u ∈ region a) : d.χ (q u) ∈ d.V :=
    hv.sub (hv.chart _ (hbox u hu)).2.2.1
  let g (u : ℝ × ℝ × ℝ) := d.Φ u.2.2 (P (u.1, d.χ (q u)))
  have act := hv.frontier.translation.action
  have hs : ∀ u ∈ region a, ContDiffAt ℝ ∞ g u := by
    intro u hu
    have hc : ContDiffAt ℝ ∞ q u :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const)
    have hχ := (hv.chart _ (hbox u hu)).1.comp u hc
    have hsP := (hp.smooth u.1 hu _ (hm u hu)).comp u (contDiffAt_fst.prodMk hχ)
    have hΦ := act.smooth.contDiffAt
      ((isOpen_univ.prod hv.frontier.band.label.isOpen).mem_nhds
        (show (u.2.2, P (u.1, d.χ (q u))) ∈ univ ×ˢ d.V from
          ⟨trivial, hp.maps u.1 hu _ (hm u hu)⟩))
    exact hΦ.comp u (contDiffAt_snd.snd.prodMk hsP)
  have he : ∀ u ∈ region a, ∀ v ∈ region a, d.χ u = d.χ v → g u = g v := by
    intro u hu v hv' huv
    obtain ⟨hr, hL, hφ⟩ := (hv.fibers u (region_box haε hu) v (region_box haε hv')).mp huv
    have hbase : d.χ (q u) = d.χ (q v) :=
      (hv.fibers _ (hbox u hu) _ (hbox v hv')).mpr ⟨hr, hL, ⟨0, by simp [q]⟩⟩
    let x := P (v.1, d.χ (q v))
    have hx : x ∈ d.V := hp.maps _ hv' _ (hm _ hv')
    have h0 := (act.free x hx (u.2.2 - v.2.2)).mpr (by simpa [SameAngle] using hφ)
    unfold g
    rw [hr, hbase]
    change d.Φ u.2.2 x = d.Φ v.2.2 x
    calc d.Φ u.2.2 x = d.Φ (v.2.2 + (u.2.2 - v.2.2)) x := by congr 1; ring
      _ = _ := by rw [act.add x hx, h0]
  obtain ⟨G, hG, hG'⟩ := descend hv haε g hs he
  exact ⟨a, P, G, ha, haε, hp, hG, hG'⟩

namespace Param

variable {a : ℝ} {P : ℝ × E3 → E3} {G : E3 → E3} (h : Param d a P G)
include h

theorem section_mem {u : ℝ × ℝ × ℝ} (hu : u ∈ region a) : d.χ (u.1, u.2.1, 0) ∈ d.V :=
  hv.sub (hv.chart _ (region_box h.le (show (u.1, u.2.1, 0) ∈ region a from hu))).2.2.1

theorem maps_level {u : ℝ × ℝ × ℝ} (hu : u ∈ region a) :
    G (d.χ u) ∈ d.V ∧ d.Ψ (G (d.χ u)) = u.1 := by
  have hx := h.section_mem hv hu
  have hm := h.proj.maps u.1 hu _ hx
  have hΦ := Translation.act_mem hv.frontier.band hv.frontier.translation hm u.2.2
  obtain ⟨p, -, -, hp⟩ := hv.radial
  rw [h.formula _ hu]
  refine ⟨hΦ.1, ?_⟩
  rw [hp _ hΦ.1, hΦ.2, ← hp _ hm]
  exact h.proj.level u.1 hu _ hx

theorem equivariant {u : ℝ × ℝ × ℝ} (hu : u ∈ region a) (φ : ℝ) :
    G (rotatePoint d.o d.e φ (d.χ u)) = d.Φ φ (G (d.χ u)) := by
  have hu' : u + (0, 0, φ) ∈ region a := by simpa [region] using hu
  rw [d.chart_rotate hv (region_box h.le hu).1 φ, h.formula _ hu', h.formula _ hu]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [add_comm _ φ, hv.frontier.translation.action.add _ (h.proj.maps u.1 hu _ (h.section_mem hv hu))]

end Param

end QS.FlatFrontierLevel
