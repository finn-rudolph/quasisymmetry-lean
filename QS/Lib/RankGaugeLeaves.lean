module

public import QS.Lib.RankGaugePeriod
import QS.Proofs.PrimitiveRankLabel
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The chart contains all sufficiently small complete physical tori, without
any circularity assumption on the level sets of H in the strength disk. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Set Filter Topology RankOne
open scoped ContDiff

def FullLeaves (i : Input) (c : DiskScale) (d : Disk) : Prop :=
  ∃ t ∈ i.I, ∃ H : ℝ → ℝ, StrictMonoOn H (i.I ∩ Iic t) ∧
    ∀ v ∈ i.I ∩ Iic t, 0 < H v ∧
      d.X '' {u ∈ d.domain | d.H u.2 = H v} =
        spatial c i.ε '' leaf (i.U \ i.Γ) i.s v

namespace Shift.Local

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {r : ℝ} (h : C.Local r)
include h

theorem image_open : IsOpen (C.point '' (C.disk r).domain) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have hv := h.valid _ hu.2
  have hs := (Valid.point_smooth (u := u) hv).hasStrictFDerivAt_fderiv (by simp)
  rw [← hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (Valid.point_bij (u := u) hv).2)]
  exact image_mem_map ((open_domain _).mem_nhds hu)

theorem image_core : i.Γ ⊆ C.point '' (C.disk r).domain := by
  intro y hy
  have he : spatial D.units i.ε y ∈ range (C.disk r).axis := by
    rw [C.core]; exact ⟨_,hy,rfl⟩
  obtain ⟨l,hl⟩ := he
  refine ⟨(l,0),⟨trivial,h.zero⟩,?_⟩
  exact (smul_right_injective _ D.pos.ne') ((smul_right_injective _ i.ep) hl)

theorem full_leaves : FullLeaves i D.units (C.disk r) := by
  obtain ⟨t,ht,g,hg,hlabel⟩ := R.leaves
  obtain ⟨T,hT,hm⟩ := i.fill.shrinking _ h.image_open h.image_core
  have hd := div_pos i.ap D.pos
  refine ⟨min t T,PrimitiveRank.min_mem_of_mem ht hT,fun v => g v / (i.A₀/D.d),?_,?_⟩
  · exact fun _ hv _ hw hvw => (div_lt_div_iff_of_pos_right hd).2 (hg
      ⟨hv.1,le_trans hv.2 (min_le_left _ _)⟩ ⟨hw.1,le_trans hw.2 (min_le_left _ _)⟩ hvw)
  intro v hv
  have hvt : v ∈ i.I ∩ Iic t := ⟨hv.1,le_trans hv.2 (min_le_left _ _)⟩
  have hsub : leaf (i.U \ i.Γ) i.s v ⊆ C.point '' (C.disk r).domain := by
    intro y hy
    exact hm (Or.inr ⟨hy.1,hy.2.le.trans (le_trans hv.2 (min_le_right _ _))⟩)
  have he {u : Cover} (hu : u ∈ (C.disk r).domain)
      (hy : C.point u ∈ leaf (i.U \ i.Γ) i.s v) :
      D.H u.2 = g v / (i.A₀ / D.d) := by
    have heq : i.signed (C.point u) = g (i.s (C.point u)) :=
      (hlabel _ (Valid.coord_mem (u := u) (h.valid _ hu.2)) hy.1.2).2
    rw [hy.2,Valid.label (u := u) (h.valid _ hu.2)] at heq
    exact (eq_div_iff hd.ne').mpr (by rw [mul_comm]; exact heq)
  have hp : 0 < g v / (i.A₀ / D.d) := by
    obtain ⟨y,hy⟩ := (i.fill.label.connected _ hv.1).nonempty
    obtain ⟨u,hu,rfl⟩ := hsub hy
    have hn : u.2 ≠ 0 := by
      intro hh
      have hu' : u = (u.1,0) := Prod.ext rfl hh
      exact hy.1.2 (by rw [hu']; exact C.axis_mem _)
    rw [← he hu hy]
    exact (h.strict hu.2 hn).1
  refine ⟨hp,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u,⟨hu,huv⟩,rfl⟩
    change D.H u.2 = g v / (i.A₀ / D.d) at huv
    have hu' := h.valid _ hu.2
    have hs := Valid.label (u := u) hu'
    rw [huv,mul_div_cancel₀ _ hd.ne'] at hs
    have hn : C.point u ∉ i.Γ := by
      intro hΓ
      have hh : i.signed (C.point u) = 0 := by simp [Input.signed,i.core.value _ hΓ]
      rw [hs] at hh
      rw [hh,zero_div] at hp
      exact lt_irrefl _ hp
    have hl := hlabel _ (Valid.coord_mem (u := u) hu') hn
    exact ⟨C.point u,⟨⟨h.maps_point hu,hn⟩, hg.injOn hl.1 hvt (hl.2.symm.trans hs)⟩,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hsub hy
    exact ⟨u,⟨hu,he hu hy⟩,rfl⟩

end Shift.Local
end QS.RankDisk.Gauge
