module

public import QS.Proofs.TransverseCenterPlane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Common inputs for the remaining tilted recurrences. The profile
coefficient is fixed in Q and C, and the complete pressure polynomial
has a scalar logarithmic derivative. In the case Π = 0 the polynomial
itself vanishes. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

namespace Chart

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (w : Chart A) (D : Derivation ℂ A A) {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

def polynomial (e k r : ℂ) :=
  w.remainder D + Signed.correction w D (algebraMap ℂ A e)
    (algebraMap ℂ A k) (algebraMap ℂ A r)*w.y

variable {w D}

structure Trace.Section (p : Trace w D χ K) (e k r : ℂ) : Prop where
  rules : w.Rules D
  q : w.Boundary (8*D w.a+qForm w.x w.t w.a w.b w.y (algebraMap ℂ A (2-e)))
  s : w.Boundary (24*D w.s+sForm w.x w.t w.a w.b w.s w.y (algebraMap ℂ A (2-e)) (D w.a))
  m : p.φ (D (w.polynomial D e k r)) = p.φ (w.speedP-w.x)*p.φ (w.polynomial D e k r)

namespace Trace

variable {p : Trace w D χ K} {e k r : ℂ}

theorem boundary {v : A} (p : Trace w D χ K) (h : w.Boundary v) : p.φ v = 0 := by
  obtain ⟨a,b,rfl⟩ := h
  rw [map_add,map_mul,map_mul,p.c,p.l,zero_mul,zero_mul,add_zero]

theorem Section.before_middle (f : p.Section e k r) (g : w.Side χ 2) :
    ∀ n < 6, p.coeff n (w.polynomial D e k r) = 0 :=
  p.below f.m (by norm_num [speedP,rate,map_ofNat,g.x,g.a,g.b,g.t])

theorem Section.before_right (f : p.Section e k r) (g : w.Side χ 3) :
    ∀ n < 10, p.coeff n (w.polynomial D e k r) = 0 :=
  p.below f.m (by norm_num [speedP,rate,map_ofNat,g.x,g.a,g.b,g.t])

end Trace
end Chart

namespace Signed

variable [CharZero LField] {z : Jet LField} {u : Signed z} {h : Path z}
  {K : Type} [Field K] [Algebra ℂ K] {χ : u.R →ₐ[ℂ] ℂ}
  (p : Chart.Trace u.chart (u.D h) χ K)

theorem d_eq (u : Signed z) :
    algebraMap ℂ u.R (2-(z.c.e:ℂ)) = u.profile := by
  apply Subtype.ext
  change algebraMap ℂ LField (2-(z.c.e:ℂ)) = Tilt.d z
  rw [map_sub,map_ofNat,Tilt.d,QS.PressurePlace.mapR]

theorem spin_boundary (u : Signed z) (h : Path z) :
    u.chart.Boundary (24*u.D h u.chart.s + sForm u.chart.x u.chart.t u.chart.a u.chart.b
      u.chart.s u.chart.y u.profile (u.D h u.chart.a)) := by
  apply u.boundary
  have e := spin_image u.R.val u.chart.x u.chart.t u.chart.a u.chart.b u.chart.s
    u.chart.y u.profile (u.D h u.chart.a) (u.D h u.chart.s)
  simp only [Subalgebra.val_apply] at e
  rw [e]
  exact u.s_small h

theorem section_rows :
    p.Section (z.c.e:ℂ) (z.c.higher 2 2:ℂ) (z.c.higher 4 0:ℂ) := by
  refine ⟨u.rules h,?_,?_,u.full_law h p.φ p.c p.l p.stable⟩
  · rw [u.d_eq]
    apply u.boundary
    have e := u.q h.toCorrect
    rw [← u.q_eq h] at e
    exact e
  rw [u.d_eq]
  exact u.spin_boundary h

theorem no_pole (hπ : M.pi z = 0) :
    p.φ (u.chart.polynomial (u.D h) (z.c.e:ℂ) (z.c.higher 2 2:ℂ) (z.c.higher 4 0:ℂ)) = 0 := by
  have eq : u.poleValue h = 0 := by
    apply Subtype.ext
    change W z = 0
    rw [W,hπ,mul_zero,zero_mul,zero_mul,zero_mul]
  have e := u.full_W h p.φ p.c p.l
  rw [eq,map_zero,zero_add] at e
  exact e

end Signed
end
end QS.RankTransverse.V.Fast.Angle
