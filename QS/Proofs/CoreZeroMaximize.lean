module

public import QS.Proofs.CoreZeroChange
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Attainment of positive records on the punctured family of support faces. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


def slices (i : Bool) (u t : ℝ) : Set (ℝ × E3) :=
  {p | p.1 ∈ Icc u t ∧ p.2 ∈ b.face i p.1}

variable {b} {t u v C : ℝ} {i : Bool} {x : E3}

theorem between (hu : u ∈ b.I) (hv : v ∈ b.I) : Icc u v ⊆ b.I :=
  b.fill.label.interval_connected.out hu hv

theorem Disk.slices_compact (d : b.Disk t) (i : Bool) (hu : u ∈ b.I) :
    IsCompact (b.slices i u t) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro p hp
  have hc : IsCompact (Icc u t ×ˢ b.solid t) := isCompact_Icc.prod (b.fill.enclosed t d.label).1
  obtain ⟨⟨v,x⟩,⟨hv,hx⟩,φ,up,lim⟩ := hc.tendsto_subseq (x := p) (fun n =>
    ⟨(hp n).1, b.solid_inc (hp n).1.2 (b.level_solid _ (hp n).2.1)⟩)
  refine ⟨(v,x),⟨hv,?_⟩,φ,up,lim⟩
  exact d.cluster (between hu d.label hv) hv.2 lim.fst_nhds
    (Eventually.of_forall fun n => between hu d.label (hp (φ n)).1)
    (Eventually.of_forall fun n => (hp (φ n)).2) hx lim.snd_nhds

theorem Disk.maximize (d : b.Disk t) (i : Bool) (f : ℝ × E3 → ℝ)
    (hcont : ∀ u ∈ b.I, ContinuousOn f (b.slices i u t))
    (hpos : ∃ v ∈ b.I, v ≤ t ∧ ∃ x ∈ b.face i v, 0 < f (v,x))
    (small : ∀ ε : ℝ, 0 < ε → ∃ u ∈ b.I, ∀ q ∈ b.I, q < u → q ≤ t →
      ∀ y ∈ b.face i q, f (q,y) ≤ ε) :
    ∃ v ∈ b.I, v ≤ t ∧ ∃ x ∈ b.face i v, 0 < f (v,x) ∧
      ∀ q ∈ b.I, q ≤ t → ∀ y ∈ b.face i q, f (q,y) ≤ f (v,x) := by
  obtain ⟨v,hv,ht,x,hx,hp⟩ := hpos
  obtain ⟨u,hu,est⟩ := small _ hp
  have m := PrimitiveRank.min_mem_of_mem hu hv
  have m0 : (v,x) ∈ b.slices i (min u v) t := ⟨⟨min_le_right _ _,ht⟩,hx⟩
  obtain ⟨⟨r,z⟩,⟨hr,hz⟩,hm⟩ := (d.slices_compact i m).exists_isMaxOn ⟨_,m0⟩ (hcont _ m)
  refine ⟨r,between m d.label hr,hr.2,z,hz,hp.trans_le (hm m0),?_⟩
  intro q hq ht' y hy
  rcases lt_or_ge q (min u v) with hl | hl
  · exact (est q hq (hl.trans_le (min_le_left _ _)) ht' _ hy).trans (hm m0)
  exact hm (show (q,y) ∈ b.slices i (min u v) t from ⟨⟨hl,ht'⟩,hy⟩)

theorem Disk.cont_radius (d : b.Disk t) (i : Bool) :
    ContinuousOn (b.radius i) (b.I ∩ Iic t) := by
  intro v hv
  have := nhdsWithin_neBot_of_mem hv
  apply tendsto_def.mpr
  intro O ho
  have test : ∀ᶠ q in 𝓝[b.I ∩ Iic t] v, ∀ y ∈ b.face i q, b.side i y ∈ O := by
    apply d.transfer (l := 𝓝[b.I ∩ Iic t] v) hv.1 hv.2 i nhdsWithin_le_nhds self_mem_nhdsWithin
    intro q y x _ _ hx lim
    have h := (b.smooth_side i).continuousOn.continuousAt
      (b.fill.equilibrium.isOpen.mem_nhds hx.1.1.1)
    exact (h.tendsto.comp lim).eventually (show O ∈ 𝓝 (b.side i x) by rwa [hx.2])
  filter_upwards [test,self_mem_nhdsWithin] with q hq hm
  obtain ⟨y,hy⟩ := d.faces hm.1 hm.2 i
  change b.radius i q ∈ O
  rw [← hy.2]
  exact hq y hy

theorem Disk.cont_width (d : b.Disk t) : ContinuousOn b.width (b.I ∩ Iic t) :=
  (d.cont_radius true).add (d.cont_radius false)

theorem Disk.any_live (d : b.Disk t) (i : Bool) {r : ℝ} (hn : b.NoShell r) (ht : t ≤ r) :
    ∃ v ∈ b.I, v ≤ t ∧ ∃ x ∈ b.face i v, 0 < b.steepness x := by
  obtain ⟨v,hv,hlt,ha,_⟩ := hn.before d.label ht (Eventually.of_forall fun _ => trivial)
  obtain ⟨x,hx⟩ := d.faces hv hlt.le i
  exact ⟨v,hv,hlt.le,x,hx, by
    rw [steep_eq hx.1]; exact div_pos (abs_pos.mpr ha) (d.rate_pos hlt.le hx.1)⟩

theorem Disk.small_steep (d : b.Disk t) (ε : ℝ) (hp : 0 < ε) :
    ∃ u ∈ b.I, ∀ x ∈ b.solid u, b.steepness x ≤ ε := by
  have sub : b.Γ ⊆ interior {x | b.steepness x < ε} := by
    intro x hx
    have p : b.steepness x < ε := by simp [steepness,b.core.critical _ hx,hp]
    exact mem_interior_iff_mem_nhds.mpr ((d.cont_steep (Or.inl hx)).eventually (gt_mem_nhds p))
  obtain ⟨u,hu,h⟩ := b.fill.shrinking _ isOpen_interior sub
  exact ⟨u,hu,fun _ hx => le_of_lt (interior_subset (h hx))⟩

end

end QS.CoreZero.Background
