module

public import QS.Proofs.IndependentClockDimensionIsotropic
import QS.Lib.IndependentClockDimensionVertical

/-! Bound the transcendence degree over the norm field by excluding
the three possible moving projective directions at a norm pole. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar LaurentSeries MomentField

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem norm_bound (h : Chart d J s) : NormBound d s := by
  let _ : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  by_contra hn
  obtain ⟨o,m⟩ := h.norm_pole hn
  let y := polarPoint d s
  let B := reals (base d s)
  have hg : Slice.norm y ≠ 0 := by
    rw [← show taylorAt d.Gc s = Slice.norm y from Gc_eq h.regular h.center]
    exact h.norm_ne
  have h₀ : ∀ i ∈ fixedState, i ≠ 4 → i ≠ 5 → i ≠ 12 → i ≠ 43 → y i ∈ B := h.ground
  obtain ⟨j,hj⟩ := Slice.Moving.scale m hg
  have w : Shell.Site B o laurentD.intDeriv y j := ⟨h.orbit,m,hj,h₀⟩
  rcases Slice.families w with v|a|i
  · exact Vertical.exclude ⟨h.orbit,m,v.scale,h₀⟩ v
  · apply a.exclude m.order m.unit _ h.orbit
    rintro _ ⟨i,hi,hp,hy,hg',hx,rfl⟩
    exact h₀ i hi hx hp hy hg'
  exact isotropic_excluded h m i

end QS.IndependentClock
