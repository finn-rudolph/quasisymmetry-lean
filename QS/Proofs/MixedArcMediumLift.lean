module

public import QS.Proofs.MixedArcMediumRows
public import QS.Proofs.MixedArcMediumSpin
public import QS.Proofs.MixedArcImage
public import QS.Proofs.MixedArcSecondEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Realize both residue balances under the specialization map. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

universe u
variable {K : Type u} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}


namespace Medium

variable (q : Medium v I c w iw m f x y F)
include q


open Specialize

variable {R : Type u} [Field R] [Algebra ℝ R] [CharZero R]
    {ψ : regular q.p →ₐ[ℝ] R} {δ : R → R} (r : Reduction ψ δ)

theorem balance : ∃ H, HalfBalance δ c (r.val m) (r.val x) H (r.val f) (r.val (iw*y^2)) := by
  have rm := r.lift q.rm
  have rx := r.lift q.rx
  have ru := r.lift q.ru
  have rf := r.lift q.rf
  have he := r.const c.e
  refine ⟨r.val (v.D y/y-x),rm.deriv.equiv r.unit q.dm,
    ru.deriv.equiv ((rx.add (he.mul rm)).neg.half.sub (((r.num 2).mul rx).mul ru)) q.du,?_,?_,?_⟩
  · rcases q.hy.cases with hy|hy
    · left
      apply r.van
      exact ⟨q.ru.mem,by
        rw [sq]
        exact (q.s.hiw.bound.mulS (hy.mul hy.bound)).mono (by norm_num)⟩
    right
    have hz : q.p.Reg (v.D y/y) :=
      ⟨div_mem (q.s.field.deriv _ q.s.field.my) q.s.field.my,
        (q.ry.deriv.bd.div hy).mono (by norm_num)⟩
    have rh := r.lift (hz.sub q.rx)
    constructor
    · apply ru.deriv.equiv (((r.num 2).mul ru).mul rh)
      have hi : v.D iw = -2*x*iw := by
        rw [eq_inv_of_mul_eq_one_right q.s.sys.arc.inv,v.hd.inv q.s.sys.hw,q.s.sys.arc.dw]
        have := q.s.sys.hw
        field_simp
      convert v.tiny 0 using 1
      · rfl
      change v.D (iw*y^2)-2*(iw*y^2)*(v.D y/y-x) = 0
      rw [v.hd.mul,v.hd.sq,hi]
      have := hy.ne
      field_simp
      ring
    · exact (((rh.deriv.sub ((r.num 3).mul rx.deriv)).add (rh.pow 2)).sub
        ((r.num 9).mul (rx.pow 2))).equiv ((r.num 2).mul he) (q.slope hy)
  · have hb : r.Image (quadRemainder c m (iw*y^2) x)
        (quadRemainder c (r.val m) (r.val (iw*y^2)) (r.val x)) :=
      (((((((r.num 9).mul (r.const _)).mul (rm.pow 2)).add
        ((r.const _).mul rm)).add ((r.num 3).mul (r.const _))).sub
        ((((r.num 4).mul he).mul rm).mul ru)).sub
        (((r.num 16).mul (ru.pow 2)).mul rx)).sub (((r.num 16).mul ru).mul rx)
    exact ((((r.num 3).mul he).mul rf).sub
      (((r.num 12).mul (r.const (c.higher 0 4))).mul (rm.pow 3))).equiv hb q.solve
  · exact rf.deriv.equiv (((r.const c.a₃).neg.half).sub
      ((((r.num 3).mul he).mul (rm.pow 2)).half)) q.df

end Medium

end
end QS.RankMixed.MixedArc
