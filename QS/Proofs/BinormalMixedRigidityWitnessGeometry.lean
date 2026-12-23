module

public import QS.Proofs.BinormalMixedRigidityWitnessLeaf
public import QS.Proofs.BinormalMixedRigidityWitnessPositive
import Mathlib.Topology.Order.Compact

/-! Geometry of the mixed example. The cutoff solid is `Axi.starSolid` in `CoreExampleStar`. The
sublevel topology follows by the same argument. Only weighted radial monotonicity is required. -/

public section

namespace QS.BinormalMixedRigidityWitness

open Real CoreExample CoreExample.Axi FillingExample RotationExample
open scoped ContDiff

namespace Region

variable {A : Axi} {r b : ℝ} (h : Region A r b)
include h

theorem positive {x : E3} (hx : x ∈ meridianDisk r) (hxΓ : x ∉ Γ) :
    0 < A.psi x := by
  rw [psi_eq_g]
  exact h.g_pos (sq_ne_zero_of_not_Γ hxΓ) hx

theorem regular {x : E3} (hx : x ∈ A.starSolid r b \ Γ) :
    gradient A.psi x ≠ 0 := by
  have ht : A.psi x ∈ Set.Ioo 0 b := ⟨h.positive (le_of_lt hx.1.2.1) hx.2,hx.1.2.2⟩
  have hc : Leaf.Hyp A r (A.psi x) (radius A r (A.psi x)) := ⟨h.good,level h ht,h.toLocal⟩
  have hmem : x ∈ leaf (A.starSolid r b \ Γ) A.psi (A.psi x) := ⟨hx,rfl⟩
  rw [← hc.range_chart ht.2] at hmem
  obtain ⟨u,hu⟩ := hmem
  exact hu ▸ hc.gradient_chart_ne u

theorem varying {t : ℝ} (ht : t ∈ Set.Ioo 0 b) :
    ∃ x ∈ leaf (A.starSolid r b \ Γ) A.psi t, ∃ y ∈ leaf (A.starSolid r b \ Γ) A.psi t,
      ‖A.field x‖ ≠ ‖A.field y‖ :=
  varying_star h.good h.zero h.pos h.small h.boundary h.mid ht

theorem charts (t : ℝ) (ht : t ∈ Set.Ioo 0 b) :
    ∃ (X : ℝ × ℝ → E3) (c : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (A.starSolid r b \ Γ) A.psi t) (rankOneField A.psi)
        A.psi X 1 0 c ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1 := by
  obtain ⟨X,hX⟩ := Leaf.exists_rotChart h ht
  exact ⟨X,_,hX.rep h.good (fun _ hx => hx.1.1.1) (fun _ hx => h.regular hx.1)
    (h.varying ht),hX.orbit⟩

theorem geometry : RankOneGeometry A.psi (A.starSolid r b) b where
  pos := h.height
  q_pos := fun x hx => hx.1
  solid := isOpenSolidTorus_starSolid h.meridian
  isOpen := isOpen_starSolid h.good
  rot_mem := fun v x hx => ⟨by rw [q_rot]; exact hx.1, by rw [q_rot, rotatePoint_apply2]; exact hx.2.1,
    by rw [psi_rot]; exact hx.2.2⟩
  axis := fun x hx => ⟨by rw [hx.1]; exact one_pos, by rw [hx.1, hx.2]; nlinarith [h.pos],
    by rw [psi_on_Γ h.zero hx]; exact h.height⟩
  image_eq := by
    ext t
    constructor
    · rintro ⟨x, ⟨hxW, hxΓ⟩, rfl⟩
      exact ⟨h.positive (le_of_lt hxW.2.1) hxΓ, hxW.2.2⟩
    · intro ht
      obtain ⟨x,hx,_⟩ := h.varying ht
      exact ⟨x,hx.1,hx.2⟩
  regular := fun _ hx => h.regular hx
  compact := fun t ht => by
    rw [leaf_star_eq h.zero h.boundary ht h.small]
    exact isCompact_star_sub h.good h.small isClosed_singleton
  connected := fun t ht => by
    obtain ⟨X, c, hX, -⟩ := h.charts t ht
    rw [← hX.1.range_eq]
    exact isConnected_range hX.1.contDiff.continuous
  enclosed := fun t ht => by
    refine ⟨by rw [inside_star_eq h.zero h.boundary ht h.small]; exact isCompact_star_sub h.good h.small isClosed_Iic,
      fun x hx => ?_⟩
    have hO : IsOpen (A.starSolid r t) := isOpen_starSolid h.good
    refine interior_maximal (fun y hy => ?_) hO (Set.mem_of_mem_of_subset hx ?_)
    · rw [inside_star_eq h.zero h.boundary ht h.small]
      exact ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩
    · intro y hy
      refine ⟨by rw [hy.1]; exact one_pos, by rw [hy.1, hy.2]; nlinarith [h.pos], ?_⟩
      rw [psi_on_Γ h.zero hy]; exact ht.1
  shrinking := fun W' hW' hΓ => by
    have hb := h.height
    have hb2 : b / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
    set K := (meridianDisk r ∩ A.psi ⁻¹' Set.Iic (b / 2)) \ W' with hK
    have hKc : IsCompact K := (isCompact_star_sub h.good h.small isClosed_Iic).diff hW'
    rcases Set.eq_empty_or_nonempty K with hKe | hKne
    · refine ⟨b / 2, hb2, fun x hx => ?_⟩
      rw [inside_star_eq h.zero h.boundary hb2 h.small] at hx
      by_contra hxW
      have : x ∈ K := ⟨hx, hxW⟩
      rw [hKe] at this
      exact this
    · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKne
        ((continuousOn_psi_disk h.good h.small).mono fun x hx => hx.1.1)
      have hm : 0 < A.psi x₀ :=
        h.positive hx₀.1.1 fun hh => hx₀.2 (hΓ hh)
      set t := min (A.psi x₀ / 2) (b / 2)
      have ht : t ∈ Set.Ioo 0 b := ⟨lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      refine ⟨t, ht, fun x hx => ?_⟩
      rw [inside_star_eq h.zero h.boundary ht h.small] at hx
      by_contra hxW
      have hxK : x ∈ K := ⟨⟨hx.1, le_trans (show A.psi x ≤ t from hx.2) (min_le_right _ _)⟩, hxW⟩
      have h1 : A.psi x₀ ≤ A.psi x := hmin hxK
      have h2 : A.psi x ≤ A.psi x₀ / 2 := le_trans (show A.psi x ≤ t from hx.2) (min_le_left _ _)
      linarith
  chart := h.charts

end Region

theorem filling (p₀ : ℝ) : HasRankOneFilling mix.psi id p₀ := by
  obtain ⟨_,_,h⟩ := region_exists
  exact Axi.hasRankOneFilling_of good gs c0 d0 h.geometry id (fun _ hx => hessian hx) p₀

end QS.BinormalMixedRigidityWitness
