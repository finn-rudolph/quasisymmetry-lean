module

public import QS.Proofs.TransverseCenterResidual
import QS.Proofs.AlgStarTests
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The shared product tests at the star.
V implies the full differentiated residual law, and the pole
equation also eliminates W when all three slots are nonzero. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast.Branch.Signed.StarSeries

noncomputable section

theorem Chart.Trace.multiplier {A : Type} [CommRing A] [Algebra ℂ A]
    {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
    {K : Type} [Field K] [Algebra ℂ K] (p : Chart.Trace w D χ K)
    (mx : p.φ w.x ≠ 0) (my : p.φ w.y ≠ 0) (hv : p.slots.v ≠ 0)
    {d : ℂ} {v : A} (r : w.c*v = algebraMap ℂ A d * w.x^3 * w.y^2 * (1-w.t^2)) :
    d = 0 := by
  have t := p.varying (z := w.t) (by decide : 0 < 4) hv
  have mt : 1-p.φ w.t^2 ≠ 0 := by
    rw [sub_ne_zero]
    intro e
    rcases sq_eq_one_iff.mp e.symm with r|r
    · apply t 1
      rw [map_one,map_sub,map_one,r,sub_self]
    apply t (-1)
    rw [map_neg,map_one,map_sub,map_neg,map_one,r,sub_self]
  have g := congrArg p.φ r
  simp only [map_mul,map_sub,map_one,map_pow,p.c,zero_mul,p.φ.commutes] at g
  have j := (mul_eq_zero.mp g.symm).resolve_right mt
  have k := (mul_eq_zero.mp j).resolve_right (pow_ne_zero _ my)
  have l := (mul_eq_zero.mp k).resolve_right (pow_ne_zero _ mx)
  exact (algebraMap ℂ (PowerSeries K)).injective (l.trans (map_zero _).symm)

namespace Signed

variable [CharZero LField] {z : Jet LField} {u : Signed z} {h : Path z}
  {K : Type} [Field K] [Algebra ℂ K] {χ : u.R →ₐ[ℂ] ℂ}
  (p : Chart.Trace u.chart (u.D h) χ K)

/-- Multiplication of W by c removes the pole. Thus a genuinely mixed
moving angular branch forces the constant multiplier to vanish. -/
theorem pole_zero (hx : p.φ u.chart.x ≠ 0) (hy : p.φ u.chart.y ≠ 0) (hv : p.slots.v ≠ 0) :
    M.pi z = 0 := by
  have mem : W z ∈ u.R := by
    simpa only [add_sub_cancel_right] using
      sub_mem (u.pole h).mem (u.chart.remainder (u.D h)).2
  let d : ℂ := 9*(z.c.e:ℂ)*z.c.j-36*z.c.higher 1 3
  have e : algebraMap ℂ LField d = M.pi z := by
    simp only [d,M.pi,map_sub,map_mul,map_ofNat,QS.PressurePlace.mapR]
  have r : u.chart.c * (⟨_,mem⟩ : u.R) =
      algebraMap ℂ u.R d * u.chart.x^3 * u.chart.y^2 * (1-u.chart.t^2) := by
    apply Subtype.ext
    change c z * W z = algebraMap ℂ LField d * x z^3 * y z^2 * (1-u.t^2)
    rw [e,W]
    linear_combination M.pi z*x z^3*y z*u.kscale h
  rw [← e,p.multiplier hx hy hv r,map_zero]

theorem mixed_zero (hx : p.slots.x ≠ 0) (hy : p.slots.y ≠ 0) (hv : p.slots.v ≠ 0) :
    M.pi z = 0 := by
  refine pole_zero p ?_ ?_ hv
  · intro e; apply hx; change p.coeff 2 u.chart.x = 0
    rw [Chart.Trace.coeff,e,map_zero]
  intro e; apply hy; change p.coeff 2 u.chart.y = 0
  rw [Chart.Trace.coeff,e,map_zero]

theorem shared_laws : (shared p).Laws := by
  refine ⟨(section_rows p).star_law,residual_law p,?_⟩
  intro x y v
  exact (section_rows p).star_zero (no_pole p (mixed_zero p x y v))

/-- Both products and all five axis tests follow from the common section laws of
`TransverseKernelRigidity` and `ParticularAlgebraicity`. -/
theorem slot_tests (g : u.chart.Star χ) : p.slots.Products ∧ p.slots.Axes :=
  (shared p).tests (p.star_center g _ _) (shared_flow p) (shared_laws p)

end Signed
end
end QS.RankTransverse.V.Fast.Angle
