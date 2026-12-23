module

public import QS.Proofs.TransverseCenterPlane
public import QS.Proofs.TransverseCenterProjection
public import QS.Proofs.TransverseCenterCubic
public import QS.Proofs.TransverseCenterExtra
public import QS.Proofs.TransverseCenterMiddleHigh
public import QS.Proofs.TransverseCenterResultant
public import QS.Proofs.TransverseCenterRightDirect

/-! The normalized section in the V chart, with the finite
pressure tests as separate inputs. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.RankMixed.MixedArc

noncomputable section

variable [CharZero LField] {z : Jet LField} {J : LField}

theorem from_tests (h : Path z) (hj : J^2 = -1)
    (hs : z.orbit ≤ closure (pairBase J z.K z.G)) (a : Axis z J)
    (tests : ∀ u : Signed z, u.chart.Tests (u.D h)) : Center z J := by
  obtain ⟨u,χ,g⟩ := axis hj a
  let _ := u.finite
  have f := u.rules h
  obtain ⟨_,p⟩ := Chart.select (u.two h hj hs) u.cn f (tests u) g
  exact u.center h hj hs (u.val h) f.toBasic p

namespace Signed

variable {u : Signed z} {h : Path z}
  {K : Type} [Field K] [Algebra ℂ K] {χ : u.R →ₐ[ℂ] ℂ}
  (p : Chart.Trace u.chart (u.D h) χ K)

theorem tilt
    (g : u.chart.Star χ) (hx : p.slots.x ≠ 0) (hy : p.slots.y = 0)
    (ha : 16*p.slots.a+p.slots.x^2 = 0) (hv : p.slots.v = 0)
    (hb : p.slots.b = 0) : False := by
  let _ := u.finite
  have f := u.rules h
  have t : p.φ u.chart.t = 1 := by
    have v : p.coeff 4 (u.chart.t-1) = 0 := by
      rw [p.sub,show p.coeff 4 1 = 0 by rw [Chart.Trace.coeff,map_one,
        PowerSeries.coeff_one,ite_eq_right (by decide)],sub_zero]
      exact hv
    have e := p.atRate (n := 4) (p.dt f) (by norm_num [map_ofNat,g.b,g.t]) v
    rwa [map_sub,map_one,sub_eq_zero] at e
  have y := p.atRate (n := 2) (p.dy f) (by norm_num [map_ofNat,g.x,g.a]) hy
  have r := p.tilt_match f g t y ha hb (p.tilt_pressure f (u.auxiliary h) g t y)
  obtain ⟨ψ,k⟩ := Chart.Trace.Tilt.point p r g hx
  exact k.exclude f u.cn (quadratic h k)

theorem extra
    (g : u.chart.Star χ) (hx : p.slots.x = 0) (hy : p.slots.y = 0)
    (hb : p.slots.b = 0) (hv : p.slots.v ≠ 0) (ha : p.slots.a = p.slots.v) : False := by
  have f := u.rules h
  have x := p.moving_x f g hx
  have y := p.atRate (n := 2) (p.dy f) (by norm_num [map_ofNat,g.x,g.a]) hy
  obtain ⟨a,b,s⟩ := p.extra_match f g x y (u.third h) hb ha
  let _ := u.finite
  have e : p.Isolated := ⟨x,y,a,b,s⟩
  exact e.exclude f (u.auxiliary h) u.cn g (p.varying (z := u.chart.t) (by decide : 0 < 4) hv)

include p in
/-- The first angular resonance forces the pole multiplier to vanish.
The sixth and seventh slots of M then suffice without N. -/
theorem middle_excluded (g : u.chart.Side χ 2) : False := by
  have x := p.middle_moving (u.rules h) (u.third h) g
  have f := section_rows p
  have mx : p.φ u.chart.x ≠ 0 := by
    intro e; apply x; rw [Chart.Trace.coeff,e,map_zero]
  have my : p.φ u.chart.y ≠ 0 := by
    intro e
    have a := p.eval e
    rw [g.y] at a
    norm_num at a
  exact f.exclude_middle g x (no_pole p (pole_zero p mx my (f.moving g x)))

theorem right_x (g : u.chart.Side χ 3) : p.coeff 2 u.chart.x = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  by_contra x
  exact (Right.project Right.Compute.direct (right_tests p g) x).impossible

theorem right_coefficients (g : u.chart.Side χ 3) :
    p.coeff 2 u.chart.x = 0 ∧ 51*p.coeff 2 u.chart.y^3 = 0 := by
  have f := u.rules h
  have x := right_x p g
  have hx := p.atRate (n := 2) (p.dx f) (by norm_num [Chart.rate,map_ofNat,g.x,g.a,g.b,g.t]) x
  have r : p.Right := ⟨g,f,hx,u.third h⟩
  exact ⟨x,by rw [r.cubic,mul_zero]⟩

theorem pressure (u : Signed z) (h : Path z) : u.chart.Pressure (u.D h) where
  third := u.third h
  products p := slot_tests p
  tilt p := tilt p
  extra p := extra p
  middle p g := (middle_excluded p g).elim
  right p := right_coefficients p

end Signed

end
end QS.RankTransverse.V.Fast.Angle
