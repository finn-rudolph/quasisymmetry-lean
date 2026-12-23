module

public import QS.Proofs.TransverseCenterHOne
public import QS.Proofs.TransverseCenterSectionRows
import QS.Proofs.AngularHOneVProof
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The normal projection at x=1. The pivot columns are A,B,S,V,W.
All profile values here are arbitrary, including those for which the
linear angular coefficient vanishes. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

noncomputable section

namespace Chart.HOne

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (w : Chart A) (χ : A →ₐ[ℂ] ℂ)

def first := Ideal.span {w.x-1} ⊔ (Ideal.span {w.c} ⊔ RingHom.ker χ*w.normals)

def second := Ideal.span {w.x-1} ⊔ (w.normals*Ideal.span {w.c} ⊔
    RingHom.ker χ*(w.normals*w.normals))

def fifth (d : ℂ) := 168096940864*d^2+480201974100*d+235197037281
def sixth (d : ℂ) := 227240713397184*d^2+649687482039196*d+318167615745387

/-- Normalize by x=1 in place of u=1. Modulo x−1 these are exactly
the same normal coordinates. -/
structure Projection (d : ℂ) : Prop where
  a : 5*w.a+1-algebraMap ℂ A (5*(26*d/285-353/1520))*w.y ∈ first w χ
  b : 5*w.b-9-algebraMap ℂ A (5*(1497*d/1520+3213/6080))*w.y ∈ first w χ
  s : 25*w.s+102-algebraMap ℂ A (25*(-28993*d/11400-28649/15200))*w.y ∈ first w χ
  t : w.t-1-algebraMap ℂ A (25*d/304+225/1216)*w.y ∈ first w χ
  f : algebraMap ℂ A (fifth d)*(w.y*w.y) ∈ second w χ
  g : algebraMap ℂ A (sixth d)*(w.y*w.y) ∈ second w χ

theorem distinct (d : ℂ) (f : fifth d = 0) (g : sixth d = 0) : False := by
  unfold fifth at f
  unfold sixth at g
  have l : d = (227240713397184*235197037281-168096940864*318167615745387)/
      (168096940864*649687482039196-227240713397184*480201974100) := by
    apply (eq_div_iff (by norm_num)).mpr
    linear_combination 168096940864*g-227240713397184*f
  rw [l] at f
  norm_num at f

variable {w χ}

theorem Projection.conclusion {d : ℂ} (p : Projection w χ d) : w.Quadratic χ := by
  let X := Ideal.span {w.x-1}
  let C := Ideal.span {w.c}
  let Y := Ideal.span {w.y}
  let m := RingHom.ker χ
  let I := X ⊔ ((C ⊔ Y) ⊔ m*w.normals)
  have hc : C ≤ I := le_sup_left.trans (le_sup_left.trans le_sup_right)
  have hy : Y ≤ I := le_sup_right.trans (le_sup_left.trans le_sup_right)
  have hi : first w χ ≤ I :=
    sup_le le_sup_left (sup_le hc (le_sup_right.trans le_sup_right))
  have y : w.y ∈ I := hy (Ideal.subset_span (by simp))
  have v {r z : A} (hz : z-r*w.y ∈ first w χ) : z ∈ I := by
    simpa only [sub_add_cancel] using I.add_mem (hi hz) (I.mul_mem_left r y)
  constructor
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hc (Ideal.subset_span (by simp))
    · exact y
    · exact v p.t
    · exact v p.a
    · exact v p.b
    exact v p.s
  change Y*Y ≤ second w χ
  unfold Y
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem]
  by_contra hn
  have eq {a : ℂ} (ha : algebraMap ℂ A a*(w.y*w.y) ∈ second w χ) : a = 0 := by
    by_contra e
    apply hn
    have hh := (second w χ).mul_mem_left (algebraMap ℂ A a⁻¹) ha
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ e,map_one,one_mul] at hh
  exact distinct d (eq p.f) (eq p.g)

end Chart.HOne

namespace Signed

variable [CharZero LField] {z : Jet LField} {u : Signed z} {ψ : u.R →ₐ[ℂ] ℂ}

/-- The `HOne` case with the corrected V normal rows. The projection of the linear part must hold
for every ℓ. -/
theorem projection (h : Path z) (g : u.chart.HOne ψ) :
    Chart.HOne.Projection u.chart ψ (2-(z.c.e:ℂ)) := by
  have t : u.frame.Point ψ := ⟨g.x,g.t,g.a,g.b,g.s,g.y,g.c,g.l⟩
  have q := AngularHOne.project t (u.laws h)
  have specialize {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A) (χ : A →ₐ[ℂ] ℂ)
      (d : ℂ) (v : AngularHOne.Frame.Projection ⟨w.x,w.t,w.a,w.b,w.s,w.y,w.c,w.l⟩ χ d) :
      Chart.HOne.Projection w χ d :=
    ⟨v.a,v.b,v.s,v.t,(Chart.HOne.second w χ).mul_mem_left _ v.yy,
      (Chart.HOne.second w χ).mul_mem_left _ v.yy⟩
  exact specialize u.chart ψ u.params.d q

theorem quadratic (h : Path z) (g : u.chart.HOne ψ) : u.chart.Quadratic ψ :=
  (projection h g).conclusion

end Signed
end
end QS.RankTransverse.V.Fast.Angle
