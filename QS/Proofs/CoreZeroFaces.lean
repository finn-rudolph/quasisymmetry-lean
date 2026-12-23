module

public import QS.Proofs.CoreZeroRecords
public import QS.Proofs.CoreZeroSelect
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

/-! The two support faces of a solid. Work directly in the ambient space, without a choice of
coordinates on a transverse disk. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

def solid (t : ℝ) := inside b.U b.Γ b.s t
def level := leaf b.off b.s
def X (x : E3) := invF b.B x - b.F₀⁻¹
def Jbar := current b.B b.Φ
def side (i : Bool) := if i then b.X else -b.X
def radius (i : Bool) (v : ℝ) := sSup (b.side i '' b.solid v)
def width (v : ℝ) := b.radius true v + b.radius false v
def face (i : Bool) (v : ℝ) := b.level v ∩ {x | b.side i x = b.radius i v}

/-- Geometric data for the two faces, reduced to a short closed solid. -/
structure Disk (t : ℝ) : Prop where
  label : t ∈ b.I
  regular : ∀ x ∈ b.solid t, fderiv ℝ b.X x ≠ 0

theorem sx : ContDiffOn ℝ ∞ b.X b.U :=
  (smooth_invF b.fill).sub contDiffOn_const
theorem sj : ContDiffOn ℝ ∞ b.Jbar b.U :=
  (PrimitiveRank.identities_solid b.fill b.core).mean_smooth

theorem smooth_side (i : Bool) : ContDiffOn ℝ ∞ (b.side i) b.U := by
  cases i
  · exact b.sx.neg
  · exact b.sx

theorem core_pt : b.Γ.Nonempty := by
  obtain ⟨γ,_,_,image,_⟩ := b.fill.axis.2
  exact ⟨_, image ▸ mem_range_self (f := γ) 0⟩

theorem solid_sub (v : ℝ) : b.solid v ⊆ b.U := PrimitiveRank.inside_subset_solid b.fill v
theorem level_solid (v : ℝ) : b.level v ⊆ b.solid v := Axial.leaf_subset_inside
theorem solid_inc {u v : ℝ} (h : u ≤ v) : b.solid u ⊆ b.solid v := Axial.inside_mono h
theorem solid_nonempty (v : ℝ) : (b.solid v).Nonempty :=
  b.core_pt.mono fun _ h => Or.inl h

variable {b} {i : Bool} {x : E3} {t u v : ℝ}

theorem side_zero (hx : x ∈ b.Γ) (i : Bool) : b.side i x = 0 := by
  have h : b.X x = 0 := by rw [X, invF, b.core.axial.strength_eq x hx, sub_self]
  cases i <;> simp [side,h]

theorem side_max (b : Background) (i : Bool) (hv : v ∈ b.I) :
    ∃ x ∈ b.solid v, IsMaxOn (b.side i) (b.solid v) x ∧ b.side i x = b.radius i v := by
  have hc := (b.fill.enclosed _ hv).1
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn (b.solid_nonempty v)
    ((b.smooth_side i).continuousOn.mono (b.solid_sub v))
  refine ⟨x,hx,hm,?_⟩
  have hg : IsGreatest (b.side i '' b.solid v) (b.side i x) :=
    ⟨mem_image_of_mem _ hx,by rintro _ ⟨_,hy,rfl⟩; exact hm hy⟩
  exact hg.csSup_eq.symm

theorem side_le (hv : v ∈ b.I) (i : Bool) (hx : x ∈ b.solid v) :
    b.side i x ≤ b.radius i v := by
  obtain ⟨_,_,hm,e⟩ := b.side_max i hv
  exact (hm hx).trans_eq e

theorem side_ne (i : Bool) (hx : fderiv ℝ b.X x ≠ 0) : fderiv ℝ (b.side i) x ≠ 0 := by
  cases i
  · change fderiv ℝ (-b.X) x ≠ 0
    rwa [fderiv_neg, neg_ne_zero]
  exact hx

theorem solid_interior (hv : v ∈ b.I) (hx : x ∈ b.solid u) (hl : u < v) :
    x ∈ interior (b.solid v) := by
  by_contra hn
  have h := Axial.frontier_inside_subset b.fill hv
    (show x ∈ frontier (b.solid v) from ⟨subset_closure (b.solid_inc hl.le hx),hn⟩)
  rcases hx with hh | hh
  · exact h.1.2 hh
  exact hl.not_ge (h.2 ▸ hh.2)

theorem side_strict (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool)
    (hx : x ∈ interior (b.solid v)) : b.side i x < b.radius i v := by
  refine lt_of_le_of_ne (side_le hv i (interior_subset hx)) ?_
  intro he
  have hm : IsMaxOn (b.side i) (b.solid v) x :=
    fun _ hy => (side_le hv i hy).trans_eq he.symm
  exact side_ne i (d.regular _ (b.solid_inc hl (interior_subset hx)))
    (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hx)).fderiv_eq_zero

theorem Disk.faces (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool) :
    (b.face i v).Nonempty := by
  obtain ⟨y,hy,_,he⟩ := b.side_max i hv
  exact ⟨y, Axial.frontier_inside_subset b.fill hv
    ⟨subset_closure hy,fun h => (side_strict d hv hl i h).ne he⟩,he⟩

theorem face_compact (b : Background) (hv : v ∈ b.I) (i : Bool) :
    IsCompact (b.face i v) := by
  have h : IsCompact (b.level v) := b.fill.label.compact v hv
  have hc : ContinuousOn (b.side i) (b.level v) :=
    (b.smooth_side i).continuousOn.mono fun _ hy => hy.1.1
  exact h.of_isClosed_subset (hc.preimage_isClosed_of_isClosed h.isClosed
    (isClosed_singleton (x := b.radius i v))) inter_subset_left

theorem Disk.rad_pos (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) (i : Bool) :
    0 < b.radius i v := by
  obtain ⟨z,hz⟩ := b.core_pt
  exact (side_zero hz i).symm.trans_lt (side_strict d hv hl i ((b.fill.enclosed _ hv).2 hz))

theorem Disk.rad_lt (d : b.Disk t) (hu : u ∈ b.I) (hv : v ∈ b.I)
    (hl : v ≤ t) (i : Bool) (h : u < v) : b.radius i u < b.radius i v := by
  obtain ⟨x,hx,_,he⟩ := b.side_max i hu
  exact he.symm.trans_lt (side_strict d hv hl i (solid_interior hv hx h))

theorem rad_mono (b : Background) (hu : u ∈ b.I) (hv : v ∈ b.I) (i : Bool)
    (h : u ≤ v) : b.radius i u ≤ b.radius i v := by
  obtain ⟨x,hx,_,he⟩ := b.side_max i hu
  exact he.symm.trans_le (side_le hv i (b.solid_inc h hx))

theorem Disk.width_pos (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t) : 0 < b.width v :=
  add_pos (d.rad_pos hv hl _) (d.rad_pos hv hl _)

theorem face_peak (hv : v ∈ b.I) (hx : x ∈ b.face i v) : b.LeafPeak x := by
  have hc := b.fill.equilibrium
  have h (y) (hy : y ∈ b.level v) : b.side i y ≤ b.side i x :=
    (side_le hv i (b.level_solid v hy)).trans_eq hx.2.symm
  have hp : 0 < strengthSq b.B x := hc.strengthSq_pos hx.1.1.1
  unfold LeafPeak
  rw [hx.1.2]
  cases i
  · right
    refine IsMaxOn.isLocalMaxOn fun y hy => ?_
    have hh := h y hy
    simp only [side, Bool.false_eq_true, ite_false, Pi.neg_apply, neg_le_neg_iff, X, invF,
      sub_le_sub_iff_right] at hh
    exact (inv_le_inv₀ hp (hc.strengthSq_pos hy.1.1)).mp hh
  · left
    refine IsMinOn.isLocalMinOn fun y hy => ?_
    have hh := h y hy
    simp only [side, ite_true,X,invF,sub_le_sub_iff_right] at hh
    exact (inv_le_inv₀ (hc.strengthSq_pos hy.1.1) hp).mp hh

end

end QS.CoreZero.Background
