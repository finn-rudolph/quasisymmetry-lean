module

public import QS.Proofs.PlaceMixtureCut
import Mathlib.Tactic.Ring

/-! Two uses of the same four columns. The last column is a projection,
so terms strictly between w and f need no separate equations. At 3/5
take u = 0 and f = w². At 3/2 take u = z and f = zw. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Cross

open scoped LaurentSeries WithZero

noncomputable section

def times (μ ν : ℂ) (X Y : Four ℂ) : Four ℂ :=
  ⟨X.a*Y.a,X.a*Y.b+X.b*Y.a,X.a*Y.c+X.c*Y.a,
    X.a*Y.d+X.d*Y.a+μ*(X.b*Y.c+X.c*Y.b)+ν*(X.c*Y.c)⟩

def eul (s r : ℂ) (X : Four ℂ) : Four ℂ := ⟨0,X.b,s*X.c,r*X.d⟩

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y u w : F} {h : Curve F k} {r s μ ν : ℂ} {X Y : Four ℂ}

structure Scales (h : Curve F k) (v : Valuation F ℤᵐ⁰) (z u w f : F)
    (s r μ ν : ℂ) : Prop extends ScaleAt v z f r where
  nr : r ≠ 0
  su : v u < 1
  sw : v w < 1
  uu : v (u*u) < v w
  eu : E h z u = u
  ew : v (E h z w - algebraMap ℂ F s * w) < v w
  low : v (u*w) ≤ v f
  high : v (w*w) ≤ v f
  square : Cut h v z f r (u*u)
  cross : Cut h v z f r (u*w-algebraMap ℂ F μ*f)
  last : Cut h v z f r (w*w-algebraMap ℂ F ν*f)

def Test (h : Curve F k) (v : Valuation F ℤᵐ⁰) (z u w f : F) (r : ℂ)
    (x : F) (X : Four ℂ) : Prop :=
  v (x - algebraMap ℂ F X.a - (algebraMap ℂ F X.b*u+algebraMap ℂ F X.c*w)) < v w ∧
  Cut h v z f r (x - algebraMap ℂ F X.d * f)

namespace Scales

variable (l : Scales h v z u w f s r μ ν)
include l

theorem wp : 0 < v w := lt_of_le_of_lt zero_le l.uu

theorem const (a : ℂ) : Test h v z u w f r (algebraMap ℂ F a) (Four.scalar a) := by
  refine ⟨by simpa [Four.scalar] using l.wp,?_⟩
  simp only [Four.scalar,map_zero,zero_mul,sub_zero]
  exact Cut.eigen l.nf (a := 0) (by simp [E_const]) l.nr.symm

omit l in
theorem plus (hx : Test h v z u w f r x X) (hy : Test h v z u w f r y Y) :
    Test h v z u w f r (x+y) (Four.plus X Y) := by
  simp only [Test,Four.plus,map_add]
  constructor
  · convert v.map_add_lt hx.1 hy.1 using 2; ring
  · convert hx.2.plus hy.2 using 1; ring

theorem euler (hx : Test h v z u w f r x X) :
    Test h v z u w f r (E h z x) (eul s r X) := by
  constructor
  · have hh := (E_le h l.place l.nz l.sz _).trans_lt hx.1
    rw [E_sub,E_sub,E_add,E_mul,E_mul,E_const,E_const,E_const,l.eu] at hh
    convert v.map_add_lt hh (smaller (l.place.const_le X.c) l.ew) using 2
    simp only [eul,map_mul,map_zero]
    ring
  have h₀ : Cut h v z f r (E h z x - algebraMap ℂ F r * x) :=
    ⟨x,by simpa using l.fp⟩
  convert h₀.plus (hx.2.smul l.place r) using 1
  simp only [eul,map_mul]
  ring

theorem limit (hx : Test h v z u w f r x X) : HasLimit v x X.a := by
  have h₀ := v.map_add_lt (hx.1.trans l.sw)
    (v.map_add_lt (mul_small (l.place.const_le X.b) l.su) (mul_small (l.place.const_le X.c) l.sw))
  rwa [sub_add_cancel] at h₀

theorem last_zero (hx : Test h v z u w f r 0 X) : X.d = 0 := by
  have he := hx.2
  rw [zero_sub,← neg_mul,← map_neg] at he
  exact neg_eq_zero.mp (l.unique he)

def lin (u w : F) (X : Four ℂ) := algebraMap ℂ F X.b*u + algebraMap ℂ F X.c*w

theorem err_mul (X : Four ℂ) (hx : v x < v w) : v (lin u w X*x) < v f := by
  have hu : v (u*x) < v f := by
    by_cases hz : u = 0
    · simpa [hz] using l.fp
    apply lt_of_lt_of_le _ l.low
    rw [map_mul,map_mul]
    exact mul_lt_mul_of_pos_left hx (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hz))
  have hw : v (w*x) < v f := by
    apply lt_of_lt_of_le _ l.high
    rw [map_mul,map_mul]
    exact mul_lt_mul_of_pos_left hx l.wp
  rw [lin,add_mul,mul_assoc,mul_assoc]
  exact v.map_add_lt (smaller (l.place.const_le _) hu) (smaller (l.place.const_le _) hw)

theorem cross_mul (X Y : Four ℂ) : Cut h v z f r
    (lin u w X*lin u w Y - algebraMap ℂ F (μ*(X.b*Y.c+X.c*Y.b)+ν*(X.c*Y.c))*f) := by
  convert ((l.square.smul l.place (X.b*Y.b)).plus
    (l.cross.smul l.place (X.b*Y.c+X.c*Y.b))).plus (l.last.smul l.place (X.c*Y.c)) using 1
  simp only [lin,map_mul,map_add]
  ring

theorem prod (hx : Test h v z u w f r x X) (hy : Test h v z u w f r y Y) :
    Test h v z u w f r (x*y) (times μ ν X Y) := by
  let c := algebraMap ℂ F
  let b := lin u w X
  let d := lin u w Y
  have hx' : v (x-c X.a-b) < v w := hx.1
  have hy' : v (y-c Y.a-d) < v w := hy.1
  constructor
  · have hw : v (w*w) < v w := by rw [map_mul]; exact mul_lt_of_lt_one_left l.wp l.sw
    have hu : v (u*w) < v w := by rw [map_mul]; exact mul_lt_of_lt_one_left l.wp l.su
    have hb : v (c Y.a+d) ≤ 1 := v.map_add_le (l.place.const_le _) (v.map_add_le
      (reg_mul (l.place.const_le _) l.su.le) (reg_mul (l.place.const_le _) l.sw.le))
    have hh := v.map_add_lt (smaller ((l.limit hx).reg l.place) hy') (smaller hb hx')
    convert v.map_add_lt hh (v.map_add_lt (v.map_add_lt
      (smaller (l.place.const_le (X.b*Y.b)) l.uu)
      (smaller (l.place.const_le (X.b*Y.c+X.c*Y.b)) hu))
      (smaller (l.place.const_le (X.c*Y.c)) hw)) using 2
    simp only [times,b,d,lin,c,map_add,map_mul]
    ring
  have ht : v ((x-c X.a-b)*(y-c Y.a-d)) < v f := by
    apply lt_of_lt_of_le _ l.high
    rw [map_mul,map_mul]
    exact (mul_le_mul_left hx'.le _).trans_lt (mul_lt_mul_of_pos_left hy' l.wp)
  have he : Cut h v z f r (c (-(X.a*Y.a))) := by
    simpa [Four.scalar,c] using (l.const (-(X.a*Y.a))).2
  have hu := ((hx.2.smul l.place Y.a).plus (hy.2.smul l.place X.a)).plus he
  convert (hu.plus (l.cross_mul X Y)).plus (Cut.small (v.map_add_lt
    (v.map_add_lt (l.err_mul X hy') (l.err_mul Y hx')) ht)) using 1
  simp only [times,b,d,lin,c,map_add,map_mul,map_neg]
  ring

end Scales
end
end QS.PressurePlace.LiftJet.Cross
