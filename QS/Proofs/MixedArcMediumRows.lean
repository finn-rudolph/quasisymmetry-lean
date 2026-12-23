module

public import QS.Data.MixedArcOrders
public import QS.Proofs.MixedArcMedium
public import QS.Proofs.MixedArcSecondBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Eliminate y Dy from the leading f equation using the radial derivative. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}


namespace Medium

variable (q : Medium v I c w iw m f x y F)
include q


theorem inputs : HalfInputs v w iw m (fun n => v.D^[n] x) (fun n => v.D^[n] y) := by
  have h (a : K) (r : ℚ) (ha : q.p.Term r a) (n : ℕ) : q.p.Term r (v.D^[n] a) := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv
  exact ⟨q.s.hw.bound,q.s.hiw.bound,q.s.hm.bound,
    fun n => (h _ _ q.rx n).bd,fun n => (h _ _ q.ry n).bd⟩

theorem df : v.Small (v.D f - (-(algebraMap ℝ K c.a₃)/2-3*algebraMap ℝ K c.e*m^2/2)) 0 := by
  rw [q.s.sys.arc.df]
  exact q.inputs.fd2_half c

-- Substitute the leading terms and the undivided radial law.
set_option maxHeartbeats 1300000 in
theorem solve : v.Small (3*algebraMap ℝ K c.e*f-12*algebraMap ℝ K (c.higher 0 4)*m^3 -
    quadRemainder c m (iw*y^2) x) 0 := by
  let a := 8/3-8*algebraMap ℝ K c.P+160*(iw*y^2)
  let b := 6*algebraMap ℝ K (c.higher 3 1)+(2/3-2*algebraMap ℝ K c.P)*x -
         6*algebraMap ℝ K c.e*f+12*algebraMap ℝ K (c.higher 2 2)*m +
         (14/3-8*algebraMap ℝ K c.P)*algebraMap ℝ K c.e*m +
         18*algebraMap ℝ K (c.higher 1 3)*m^2+24*algebraMap ℝ K (c.higher 0 4)*m^3
  have hab : v.Bound a 0 := by
    unfold a
    exact ((((v.num 8).bound.div (v.num 3)).mono (by norm_num)).sub
      (((v.num 8).bound.mul (v.real c.P)).mono (by norm_num))).add
        (((v.num 160).bound.mul q.ru.bd).mono (by norm_num))
  have he := norm_deriv v.hd q.s.sys.arc
  rw [v.hd.add,v.hd.sq,v.hd.sq] at he
  have hr := q.inputs.r31_half (f := f) c
  rw [q.s.sys.arc.r31] at hr
  have h1 := (hr.mul q.s.hiw.bound).mono (q := 0) (by norm_num)
  have h2 := (((hab.mul q.s.hiw.bound).mul q.hx).mul q.rx.deriv.bd).small (q := 0) (by norm_num)
  have h3 := ((h1.sub h2).div (v.num 2)).mono (q := 0) (by norm_num)
  convert h3 using 1
  unfold quadRemainder
  simp only [p,a,b,Function.iterate_zero_apply,Function.iterate_one,map_add,map_sub,map_mul,map_ofNat]
  linear_combination a/4*iw*he + (b/2-a/8*(x+algebraMap ℝ K c.e*m))*q.s.sys.arc.inv

theorem rf : q.p.Reg f := by
  have h := q.solve.bound
  have hb : q.p.Reg (quadRemainder c m (iw*y^2) x) :=
    (((((((q.p.num 9).prod (q.p.real _)).prod (q.rm.power 2)).add
     ((q.p.real _).prod q.rm)).add ((q.p.num 3).prod (q.p.real _))).sub
     ((((q.p.num 4).prod (q.p.real _)).prod q.rm).prod q.ru)).sub
     (((q.p.num 16).prod (q.ru.power 2)).prod q.rx)).sub (((q.p.num 16).prod q.ru).prod q.rx)
  have hu := (h.add hb.bd).add ((((v.num 12).bound.mul (v.real (c.higher 0 4))).mul
    (q.s.hm.bound.pow 3)).mono (by norm_num))
  rw [sub_add_cancel,sub_add_cancel] at hu
  exact ⟨q.s.field.mf,(hu.cancel ((v.num 3).mul (v.real_ne q.s.sys.he))).mono (by norm_num)⟩

end Medium

end
end QS.RankMixed.MixedArc
