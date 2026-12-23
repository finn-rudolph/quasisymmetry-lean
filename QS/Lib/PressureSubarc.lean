module

public import QS.Defs.PressureClock
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! Restriction to an open subarc and propagation back to the original
interval. The amplitude of each tested pair is constant there. -/

public section

namespace QS

variable {J U : Set ℝ} {d : PressureData} {s : ℝ} {j m r : ℕ}

theorem PressureData.RegularOn.mono (h : d.RegularOn J) (hu : U ⊆ J) (ho : IsOpen U) :
    d.RegularOn U where
  isOpen := ho
  transverse := h.transverse
  positive := fun l hl => h.positive l (hu hl)
  curvature := h.curvature.mono hu
  torsion := h.torsion.mono hu
  tilt := h.tilt.mono hu
  modes j m hj hm :=
    let p := h.modes j m hj hm
    ⟨p.1.mono hu, p.2.1.mono hu, fun l hl => p.2.2 l (hu hl)⟩

theorem PressureData.CompatibleOn.mono (h : d.CompatibleOn J) (hu : U ⊆ J) :
    d.CompatibleOn U := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with hp | ⟨h₂, h₄, p, q, hs, hp⟩
  · exact .inl fun j m hj hm l hl => hp j m hj hm l (hu hl)
  · exact .inr ⟨h₂, h₄, p, q, hs, fun j m hj hm hn l hl => hp j m hj hm hn l (hu hl)⟩

theorem PressureData.ParticularThrough.mono (h : d.ParticularThrough J r) (hu : U ⊆ J) :
    d.ParticularThrough U r :=
  fun j m hj hm l hl => h j m hj hm l (hu hl)

theorem Pressure.P5.mono (h : Pressure.P5 d J) (hu : U ⊆ J) : Pressure.P5 d U :=
  ⟨⟨fun l hl => h.1.1 l (hu hl), fun l hl => h.1.2 l (hu hl)⟩, fun l hl => h.2 l (hu hl)⟩

theorem PressureData.ActiveThroughAt.mono {r' : ℕ} (h : d.ActiveThroughAt s r) (hr : r ≤ r') :
    d.ActiveThroughAt s r' := by
  obtain ⟨i, k, hi, hk, ha⟩ := h
  exact ⟨i, k, hi.trans hr, hk, ha⟩

/-- One inactive center suffices for a single pair, even if other pairs are active. -/
theorem PressureData.absentOn_of_inactive (hr : d.RegularOn J) (hj : IsPreconnected J)
    (hs : s ∈ J) (hj4 : j ≤ 4) (hm : TransportPairs.slot j m)
    (h : ¬d.modes.ActiveAt s j m) : d.modes.AbsentOn J j m := by
  let N := fun l => d.modes.a j m l ^ 2 + d.modes.b j m l ^ 2
  obtain ⟨ha, hb, hd⟩ := hr.modes j m hj4 hm
  have hN (l : ℝ) (hl : l ∈ J) : HasDerivAt N 0 l := by
    have da := ((ha.contDiffAt (hr.isOpen.mem_nhds hl)).differentiableAt (by simp)).hasDerivAt
    have db := ((hb.contDiffAt (hr.isOpen.mem_nhds hl)).differentiableAt (by simp)).hasDerivAt
    convert (da.pow 2).add (db.pow 2) using 1
    rw [(hd l hl).1, (hd l hl).2]
    ring
  intro l hl
  have he : N l = N s := hr.isOpen.is_const_of_deriv_eq_zero hj
    (fun x hx => (hN x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hN x hx).deriv) hl hs
  exact sq_add_sq_eq_zero.mp
    (le_antisymm (he.le.trans (le_of_not_gt h)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end QS
