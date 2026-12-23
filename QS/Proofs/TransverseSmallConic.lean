module

public import QS.Proofs.TransverseInvPathBase
public import QS.Proofs.TransverseSmallConicScale
public import QS.Proofs.TransverseSmallConicRank
import Mathlib.Tactic.Ring

/-! Angular conic with small p. The formal motion keeps the full leading variation even at u = 0.
Only after transport do we change to the p chart and use the angular rank theorem of
`ParticularAlgebraicity`. -/

@[expose] public section

namespace QS.RankTransverse.V

open MixedArc Fast Fast.Projective

noncomputable section

namespace Fast.Projective.SmallConic

open Spin.Motion

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
  {z : Jet F} {v : Place F} {W r : F}

structure Lift (h : Frame z v W r) where
  u : h.series.L
  t : h.series.L
  b : h.series.L
  a : h.series.L
  l : h.series.L
  c : h.series.L
  x : h.series.L
  n : h.series.L
  i : h.series.L
  U : Spin.Motion h.series W 1 1 z.p u
  T : Spin.Motion h.series W 1 1 z.T t
  B : Spin.Motion h.series W 1 1 (angular z) b
  A : Spin.Motion h.series W r 1 (radial z) a
  L : Spin.Motion h.series W r 2 (ell z) l
  C : Spin.Motion h.series W r 2 (defect z) c
  X : Spin.Motion h.series W r 1 z.X x
  N : Spin.Motion h.series W r 1 z.r n
  I : Spin.Motion h.series W r 1 (algebraMap ℝ F z.c.I) i

theorem Frame.lift (h : Frame z v W r) : Nonempty (Lift h) := by
  obtain ⟨_,u⟩ := h.leading .p
  obtain ⟨_,t⟩ := h.leading .t
  obtain ⟨_,b⟩ := h.leading .b
  obtain ⟨_,a⟩ := h.normal .a
  obtain ⟨_,l⟩ := h.normal .l
  obtain ⟨_,c⟩ := h.normal .c
  obtain ⟨_,x⟩ := h.normal .x
  obtain ⟨_,n⟩ := h.normal Grade.r.up
  obtain ⟨_,i⟩ := h.normal (Grade.real z.c.I).up
  exact ⟨⟨_,_,_,_,_,_,_,_,_,u,t,b,a,l,c,x,n,i⟩⟩

namespace Lift

variable {h : Frame z v W r} (s : Lift h)
include s

theorem pressure : row s.u s.t s.b s.a s.l s.c s.x s.n s.i = 0 := by
  have H : Spin.Motion h.series W r 4 (linearM z)
      (row s.u s.t s.b s.a s.l s.c s.x s.n s.i) := by
    have u3 : Spin.Motion h.series W 1 3 (z.p^3) (s.u^3) := by
      rw [pow_succ,pow_succ s.u]
      exact s.U.sq.mul s.U
    have b3 : Spin.Motion h.series W 1 3 (angular z^3) (s.b^3) := by
      rw [pow_succ,pow_succ s.b]
      exact s.B.sq.mul s.B
    have a₀ := ((num 22).mul u3).sub (((num 14).mul s.U).mul s.T.sq)
    have a₁ := (a₀.sub ((((num 40).mul s.U).mul s.T).mul s.B)).add (s.U.mul s.B.sq)
    have a := ((num 4).mul a₁).mul s.A
    have l := ((((num 64).neg.mul s.T).mul s.U).sub (((num 20).mul s.B).mul s.U)).mul s.L
    have c := (((num 16).mul s.U.sq).add (((num 4).mul s.T).mul s.B)).mul s.C
    have x₀ := ((num 20).mul u3).sub (((num 20).mul s.U).mul s.T.sq)
    have x₁ := x₀.sub ((((num 54).mul s.U).mul s.T).mul s.B)
    have x := (x₁.sub (((num 2).mul s.U).mul s.B.sq)).mul s.X
    have n₀ := (((num 88).neg.mul s.T.sq).mul s.B).sub (((num 60).mul s.T).mul s.B.sq)
    have n₁ := (n₀.sub (((num 424).mul s.T).mul s.U.sq)).sub ((num 8).mul b3)
    have n := (n₁.sub (((num 134).mul s.B).mul s.U.sq)).mul s.N
    have i₀ := (((num 16).mul s.T.sq).mul s.B).add (((num 8).mul s.T).mul s.B.sq)
    have i₁ := (i₀.add (((num 64).mul s.T).mul s.U.sq)).add (((num 32).mul s.B).mul s.U.sq)
    exact ((((a.add l).add c).add x).add n).add (i₁.mul s.I)
  exact H.eq (h.drop₁ (pressure_row h.toCorrect)) rfl

theorem system : System h.series.δ s.u s.t s.b s.a s.l s.c s.x s.n s.i := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,s.pressure⟩
  · exact (s.B.add ((num 2).mul s.T)).sq.off (h.drop₀ .c)
      ((num 2).mul (s.U.sq.add s.T.sq))
  · apply s.U.diff.off _ (s.T.mul s.B).neg
    apply h.drop₀
    change Grade z 2 1 (z.D z.p - -(z.T*angular z))
    rw [hp,sub_neg_eq_add,sub_add_cancel]
    exact .mul .p .a
  · apply s.T.diff.off _ (s.U.mul s.B)
    apply h.drop₀
    change Grade z 2 1 (z.D z.T-z.p*angular z)
    rw [ht,add_sub_cancel_left]
    exact .mul .t .a
  · apply s.B.diff.off _ (((num 2).mul s.U).mul s.B).neg
    rw [sub_neg_eq_add]
    exact h.drop₀ .l
  · have m := (((num 4).mul s.U).mul s.A).add (s.U.mul s.X)
    exact ((num 2).mul s.A.diff).off (h.drop₁ (radial_row h.toCorrect))
      (m.add ((((num 3).mul s.T).add s.B).mul s.N))
  · have m := (((num 26).mul s.U.sq).sub ((num 10).mul s.T.sq)).sub
      (((num 9).mul s.T).mul s.B)
    exact ((num 2).mul s.L.diff).off (h.drop₁ (angular_row h.toCorrect))
      (((s.U.mul s.B).mul s.X).add ((m.sub ((num 4).mul s.B.sq)).mul s.N))
  · apply s.C.diff.off _ (((num 2).mul (s.B.add ((num 2).mul s.T))).mul (s.L.sub (s.B.mul s.A)))
    apply h.drop₁
    change Grade z 3 2 (z.D (defect z)-_)
    rw [defect_eq h.toCorrect,add_sub_cancel_left]
    exact ((Grade.num 2).mul .a).mul .c
  · apply s.X.diff.off _ (((num 2).mul s.T).mul s.N)
    apply h.drop₁
    change Grade z 2 2 (z.D z.X-2*z.T*z.r)
    rw [h.dX, show z.X^2+2*z.r*z.T-z.r^2-2*z.T*z.r = z.X^2-z.r^2 by ring]
    exact (Grade.x.pow 2).sub (Grade.r.pow 2).up.up
  · apply s.N.diff.off _ (((num 2).mul s.U).mul s.N).neg
    apply h.drop₁
    change Grade z 2 2 (z.D z.r - -(2*z.p*z.r))
    rw [h.dr,show -(2*z.r*(z.p-z.X))- -(2*z.p*z.r) = 2*z.X*z.r by ring]
    exact ((Grade.num 2).mul .x).mul Grade.r.up
  exact s.I.diff.eq (show Spin.Motion h.series W r 2 0 0 from
    ⟨_,Spin.Lead.zero,map_zero _⟩) (h.der.const _)

/-- The rank test kills n first. Since I = (IK)(1/K), its variation i
then vanishes too. The full vanishing contradicts the choice of r. -/
theorem impossible : False := by
  let := h.series.v.char
  let := charZero_of_injective_algebraMap (algebraMap h.series.Res h.series.L).injective
  have b := s.B.nz h.b.ne (by simpa using h.ne)
    (by rw [one_mul,pow_one]; exact h.b.ord_eq)
  have he := h.moving
  have m := ((s.T.mul s.B).sub ((num 2).mul s.U.sq)).nz he.ne
    (by simpa using pow_ne_zero 2 h.ne) (by
      rw [one_mul]
      exact he.ord_eq.trans (by simpa using! ((v.exact_ord h.ne).pow 2).ord_eq.symm))
  have hi : s.n = 0 → s.i = 0 := by
    obtain ⟨k,hk⟩ := h.leading (Grade.real z.c.I |>.mul .k)
    have e := s.I.eq (hk.mul s.N) (by rw [mul_assoc,h.unit,mul_one])
    intro hz
    rw [e,hz,mul_zero]
  obtain ⟨ha,hl,hc,hx,hn⟩ := s.system.vanish b m hi
  have aux {a : h.series.L} {n : ℕ} {f : F} (l : Spin.Motion h.series W r n f a)
      (p : r = f/W^n) (e : a = 0) : False := by
    have d := (eq_div_iff (pow_ne_zero n h.ne)).mp p
    have y := mul_ne_zero h.nr (pow_ne_zero n h.ne)
    exact l.nz (d ▸ y) y (by rw [d]) e
  rcases h.pivot with p|p|p|p|p
  · exact aux s.X (by rw [pow_one]; exact p) hx
  · exact aux s.A (by rw [pow_one]; exact p) ha
  · exact aux s.L p hl
  · exact aux s.C p hc
  exact aux s.N (by rw [pow_one]; exact p) hn

end Lift
end Fast.Projective.SmallConic

/-- Exclude the first alternative of `Fast.Chart.exceptional` under the
original choice of W in `Fast.Other`. No algebraicity input is needed. -/
theorem Correct.small_conic {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
    {z : Jet F} {J W : F} {v : Place F} (h : Correct z) (q : Generic z J v)
    (hw : W ∈ ({z.X,z.T,radial z,angular z} : Set F)) (nw : W ≠ 0)
    (pole : v.ord W < 0) (m : (chart z W).bounded v)
    (hu : v.Small (chart z W).u 0) (a : (chart z W).conic v) : False := by
  obtain ⟨_,s⟩ := SmallConic.frame h q hw nw pole m hu a
  obtain ⟨l⟩ := s.lift
  exact l.impossible

theorem Path.small_conic {z : Jet LField} {J W : LField} {v : Place LField}
    (h : Path z) (q : Generic z J v)
    (hw : W ∈ ({z.X,z.T,radial z,angular z} : Set LField)) (nw : W ≠ 0)
    (pole : v.ord W < 0) (m : (chart z W).bounded v)
    (hu : v.Small (chart z W).u 0) (a : (chart z W).conic v) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℝ LField).injective
  exact h.toCorrect.small_conic q hw nw pole m hu a

end
end QS.RankTransverse.V
