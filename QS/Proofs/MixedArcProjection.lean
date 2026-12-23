module

public import QS.Proofs.MixedArcConeField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The surviving projection chart has x and y algebraic over the three independent coordinates, with genuinely larger, cancelling poles. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {v : Place K} {I L N w G iw m f x y : K} {D : K → K} {c : Profile}

namespace Cone

variable (q : Cone v I L N w (x^2+y^2) m) (s : System v.D I c w iw m f x y)
  (h : ClosedArc v.D I w m f x y (closure (cube I L N m)))

include q s h

theorem ordinary (hx : v.Bound x (-1)) : False := by
  obtain ⟨T,J,hf⟩ := s.flow
  have hy := y_bound q.hg hx
  have dx := q.rate s (by norm_num : (-1:ℚ) ≤ -1) hx (in_closure.mp h.mx) hx
  have dy := q.rate s (by norm_num : (-1:ℚ) ≤ -1) hx (in_closure.mp h.my) hy
  have ht : v.Bound T (-1) := by
    rw [hf.T_def]
    have h1 := (hx.mul dy).sub (hy.mul (dx.add ((q.hw.bound.div (v.num 4)).mono (by norm_num))))
    exact ((h1.div q.hg).mono (by norm_num)).add (((v.num 2).bound.mul hy).mono (by norm_num))
  have hS : v.Bound (fS v.D w x y) (-3) := by
    rw [hf.S]
    exact ((q.hg.bound.mul ht).mono (by norm_num)).add (((q.hw.bound.mul hy).div (v.num 2)).mono (by norm_num))
  have hA := q.rate s (by norm_num : (-1:ℚ) ≤ -1) hx (in_closure.mp h.mS) hS
  have ha : v.Bound (fa v.D c w m x y) (-4) := by
    have hl := ((q.hw.bound.mul q.hm.bound).mul hy).sub (hx.mono (by norm_num))
    exact (hA.mono (by norm_num)).add (((v.real _).mul hl).mono (by norm_num))
  let u : Scale K := ⟨v,0,le_rfl⟩
  have p : Orbit u c w iw m f x y T J := ⟨s.arc,hf,q.hw,q.hg,hx,hy,q.hm.bound,
    ht.mono (by norm_num [Scale.wt,u]),ha.mono (by norm_num [Scale.wt,u])⟩
  exact p.simultaneous_false s.he s.hv q.hm rfl

theorem large :
    ∃ d : ℚ, d < -1 ∧ v.Exact x d ∧ v.Exact y d := by
  rcases v.cases_bound x (-1) with hx|⟨d,hx,hd⟩
  · exact (q.ordinary s h hx).elim
  have hg := q.hg.bound.small (q := 2*d) (by linarith)
  have he := (hx.pow 2).neg
  have hy : v.Exact (y^2) (2*d) := by
    apply Place.Exact.of_diff (a := -(x^2))
    · simpa using he
    · rw [sub_neg_eq_add,add_comm]; exact hg
  have hy0 : y ≠ 0 := fun h0 => hy.ne (by rw [h0]; norm_num)
  have heq := ((v.exact_ord hy0).pow 2).eq hy
  push_cast at heq
  exact ⟨d,hd,hx,hy0,by linarith⟩

end Cone

/-- The projection problem is now reduced to one large-angle chart.
The two ratios remain algebraically independent and of order zero. -/
structure HighProjection (v : Place K) (I L N : K) (c : Profile)
    (w iw m f x y : K) (d : ℚ) : Prop where
  system : System v.D I c w iw m f x y
  cone : Cone v I L N w (x^2+y^2) m
  field : ClosedArc v.D I w m f x y (closure (cube I L N m))
  large : d < -1
  hx : v.Exact x d
  hy : v.Exact y d

theorem high_projection (s : System D I c w iw m f x y)
    (hm : Transcendental (base I w (x^2+y^2)) m) :
    ∃ (v : Place K) (L N : K) (d : ℚ), v.D = D ∧ HighProjection v I L N c w iw m f x y d := by
  let L := w/(x^2+y^2)
  let N := (x^2+y^2)/m^2
  have ht : Triple I L N m := coordinates s.trans_w s.norm_trans hm
  by_cases hx : IsAlgebraic (cube I L N m) x
  · obtain ⟨o,ho,hk,om⟩ := exists_order_pole ht.pole
    have hle : IntermediateField.adjoin ℝ ({I} : Set K) ≤ base I L N := by
      apply IntermediateField.adjoin.mono
      simp
    let v := constantsPlace s.hC.deriv s.hC.deriv_I o ho (fun a ha => hk a (hle ha))
    have q := cone_of_trivial (v := v) ht hk s.hw s.hG ⟨hm.ne_zero,om⟩
    have h := q.closed_of_angle s hx
    obtain ⟨d,hd,hx',hy⟩ := q.large s h
    exact ⟨v,L,N,d,rfl,s,q,h,hd,hx',hy⟩
  · exact (independent_false s ht hx).elim

end
end QS.RankMixed.MixedArc
