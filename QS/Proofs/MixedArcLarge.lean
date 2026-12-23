module

public import QS.Proofs.MixedArcGenericFast
public import QS.Proofs.MixedArcMediumEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! When m and w are independent, the degree of y exceeds one half at the pole of w over m. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

structure Large (v : Place K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (b : ℚ) : Prop where
  s : Generic v I c w iw m f x y F
  hy : v.Exact y (-b)
  half : 1/2 < b
  hx : v.Bound x (-(max 0 (b-1)))

namespace Generic

variable (s : Generic v I c w iw m f x y F)
include s

theorem bound_x {r : ℚ} (hr : r ≤ 0) (hy : v.Bound y (r-1)) : v.Bound x r := by
  rcases v.cases_bound x r with hb|⟨d,hx,hd⟩
  · exact hb
  have hm : v.Small (v.D m) d := by
    rw [s.sys.arc.dm]
    exact (v.one.bound.small (by linarith)).add
      ((((v.num 2).bound.mul hy).mul s.hiw.bound).small (by linarith))
  exact (s.fast hx hm (by linarith)).elim

theorem large : ∃ b : ℚ, Large v I c w iw m f x y F b := by
  rcases v.cases_bound y (-1/2) with hb|⟨d,hy,hd⟩
  · have hh : Medium v I c w iw m f x y F :=
      ⟨s,s.bound_x le_rfl (hb.mono (by norm_num)),hb⟩
    exact hh.impossible.elim
  exact ⟨-d,s,by simpa using hy,by linarith,
    s.bound_x (by linarith [le_max_left (0:ℚ) (-d-1)])
      (hy.bound.mono (by linarith [le_max_right (0:ℚ) (-d-1)]))⟩

end Generic

namespace Large

variable {b : ℚ} (z : Large v I c w iw m f x y F b)
include z

theorem shift {a : K} {q : ℚ} (ma : a ∈ F) (ha : v.Bound a q) :
    v.Bound (v.D a) (q-max 0 (b-1)) := by
  have hm : v.Bound (v.D m) (-(max 0 (b-1))) := by
    rw [z.s.sys.arc.dm]
    exact (v.one.bound.mono (by linarith [le_max_left (0:ℚ) (b-1)])).add
      ((((v.num 2).bound.mul z.hy.bound).mul z.s.hiw.bound).mono
        (by linarith [le_max_right (0:ℚ) (b-1)]))
  simpa only [sub_eq_add_neg] using z.s.shift z.hx hm ma ha

theorem shear :
    fa v.D c w m x y =
      x*v.D (v.D y)-y*v.D (v.D x)-2*x*v.D x*y+2*x^2*v.D y-w*x*y+w*v.D y/4-
        3*algebraMap ℝ K c.e*x/2 := by
  have he : fE w x y = x^2+y^2+w/4 := by simp only [fE,fG,map_inv₀,map_ofNat,div_eq_mul_inv]
  have h : v.D (fE w x y) = -(algebraMap ℝ K c.e*w*m)/2 := by
    have h0 := z.s.sys.arc.q
    simp only [fQ,map_mul,map_ofNat] at h0
    linear_combination h0/4
  simp only [he,v.hd.add,v.hd.sq,v.hd.div_ofNat,z.s.sys.arc.dw] at h
  simp only [fa,fS,he,fG,v.hd.add,v.hd.sub,v.hd.mul,v.hd.sq,v.hd.div_ofNat,
    z.s.sys.arc.dw,map_div₀,map_mul,map_ofNat]
  linear_combination 3*y*h

end Large

end
end QS.RankMixed.MixedArc
