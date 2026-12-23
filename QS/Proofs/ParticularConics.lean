module

public import QS.Statements.ParticularConics
public import QS.Statements.ParticularAlgebraicity
public import QS.Statements.ParticularPlaces
public import QS.Statements.PressureRows
import QS.Proofs.PressureRows
import QS.Proofs.ParticularAlgebraicity
import QS.Proofs.ParticularPlaces
import QS.Lib.PressureRowModelVars
import QS.Lib.ParticularConicAt
import QS.Lib.ParticularConicExtend

/-! `ParticularConics` uses `PressureRows` to remove the absent cubic, `ParticularAlgebraicity` to
find smaller algebraic arcs, and `ParticularPlaces` and the Riccati energy to analyze their
places. The profile difference fixes the signed frequency before restriction to subarcs. -/

namespace QS

namespace ParticularConic

open PressureRowModel Filter Topology

variable {d : PressureData} {J U : Set ℝ}

private theorem restrictRegular (h : d.RegularOn J) (hu : U ⊆ J) (ho : IsOpen U) :
    d.RegularOn U where
  isOpen := ho
  transverse := h.transverse
  positive := fun t ht => h.positive t (hu ht)
  curvature := h.curvature.mono hu
  tilt := h.tilt.mono hu
  torsion := h.torsion.mono hu
  modes j m hj hm := by
    obtain ⟨ha, hb, hr⟩ := h.modes j m hj hm
    exact ⟨ha.mono hu, hb.mono hu, fun t ht => hr t (hu ht)⟩

private theorem restrictParticular (h : d.ParticularThrough J 3) (hu : U ⊆ J) :
    d.ParticularThrough U 3 := fun j m hj hm t ht => h j m hj hm t (hu ht)

private theorem restrictP5 (h : Pressure.P5 d J) (hu : U ⊆ J) : Pressure.P5 d U :=
  ⟨⟨fun t ht => h.1.1 t (hu ht), fun t ht => h.1.2 t (hu ht)⟩, fun t ht => h.2 t (hu ht)⟩

private theorem zeroResidual (h19 : PressureRows) (h : d.RegularOn J)
    (hp : d.ParticularThrough J 3) (h5 : Pressure.P5 d J) :
    Pressure.IsTrigOn (Pressure.C (d.without 3) 4 3) J := by
  refine ⟨1, 0, 0, 0, 0, one_ne_zero, fun s hs => ?_⟩
  have hh : Pressure.C d 4 3 s - Pressure.C (d.without 3) 4 3 s =
      (3 * d.modes.a 3 3 s - d.modes.a 3 1 s) / 5 := ((h19.2 d J h).cubic s hs).2.2
  rw [(h5.2 s hs).2.1, (hp 3 3 le_rfl slot_three_three s hs).1,
    (hp 3 1 le_rfl slot_three_one s hs).1] at hh
  simpa using hh

private theorem moves (hne : J.Nonempty) (ho : IsOpen J)
    (hd : ∀ s ∈ J, deriv d.k s ≠ 0) : d.MovesOn J := by
  obtain ⟨s, hs⟩ := hne
  by_contra hm
  have he : d.k =ᶠ[𝓝 s] fun _ => d.k s := by
    filter_upwards [ho.mem_nhds hs] with t ht
    by_contra e
    exact hm ⟨t, ht, s, hs, e⟩
  exact hd s hs (he.deriv_eq.trans (deriv_const _ _))

theorem patches (h19 : PressureRows) (h20 : ParticularAlgebraicity) (h21 : ParticularPlaces)
    (h : d.RegularOn J) (hp : d.ParticularThrough J 3) (h5 : Pressure.P5 d J)
    {a w : ℝ} (hw : w ≠ 0) (hn : d.profiles.n = a * w)
    (hwb : w = (1 - (ratio d.profiles : ℝ)) * d.profiles.n) : Patches d J a w := by
  intro V hv ho hc hm
  have hV := restrictRegular h hv ho
  have hpV := restrictParticular hp hv
  have h5V := restrictP5 h5 hv
  have h2 : d.ParticularThrough V 2 := fun j m hj => hpV j m (hj.trans (by decide))
  obtain ⟨U, hu, hne, huo, huc, hd, _, ha, halg⟩ :=
    (h20 d V hc hV hm h2 h5V.1 (zeroResidual h19 hV hpV h5V)).2
  have hU := restrictRegular hV hu huo
  have h5U := restrictP5 h5V hu
  have hrel := fun s (hs : s ∈ U) =>
    atCenter h21 huc hU (moves hne huo hd) (restrictParticular hpV hu) h5U ha hs
      (halg s hs) (hd s hs)
  obtain ⟨s, hs⟩ := hne
  refine ⟨s, hu hs, speed_ne hU hw hs (hd s hs), ?_⟩
  filter_upwards [huo.mem_nhds hs] with t ht
  exact patchFits hU (ratesOn_of_riccatiOn hU h5U.1.1) hw hn hwb hrel ht

end ParticularConic

/-- The entire implication from the pressure equations, algebraicity and the classification of
places. -/
public theorem ParticularConics.of_dependencies (h19 : PressureRows) (h20 : ParticularAlgebraicity)
    (h21 : ParticularPlaces) : ParticularConics := by
  intro d J hc h hm hp h5
  obtain ⟨a, w, ha, hw, hn, hwb⟩ := ParticularConic.frequency _ h.transverse
  obtain ⟨A, l₀, hconic⟩ := ParticularConic.extend h hc hm ha hw hn
    (ParticularConic.patches h19 h20 h21 h hp h5 hw hn hwb)
  exact ⟨a, A, w, l₀, hconic⟩

public theorem ParticularConics.proof : ParticularConics :=
  ParticularConics.of_dependencies PressureRows.proof ParticularAlgebraicity.proof
    ParticularPlaces.proof

end QS
