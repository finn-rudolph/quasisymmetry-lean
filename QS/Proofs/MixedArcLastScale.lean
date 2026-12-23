module

public import QS.Proofs.MixedArcLargeLow
public import QS.Data.MixedArcOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Compute Dy and D²y to order zero at the last possible angular ratio. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

namespace Large

variable (z : Large v I c w iw m f x y F 1)
include z


theorem speed {a : K} (ma : a ∈ F) (ha : v.Bound a d) : v.Bound (v.D a) d := by
  simpa using z.shift ma ha

theorem slow {a : K} (ma : a ∈ F) (ha : v.Small a d) : v.Small (v.D a) d := by
  obtain ⟨r,hr,h⟩ := ha.strong
  exact (z.speed ma h).small hr

theorem dmass : v.Small (v.D m+3) 0 := by
  convert ((((v.num 2).bound.mulS z.ratio).mul z.s.hiw.bound).mono (q := 0) (by norm_num)) using 1
  rw [z.s.sys.arc.dm]
  linear_combination -4*z.s.sys.arc.inv

theorem dy0 : v.Bound (v.D y) 0 := by
  have h1 := z.bounded.mul (z.speed z.s.field.mx z.bounded)
  have h2 := (z.s.hw.bound.mul (z.bounded.add
    (((v.real c.e).mul z.s.hm.bound).mono (by norm_num)))).div (v.num 4)
  rw [z.dy]
  exact (((h1.mono (q := -1) (by norm_num)).add (h2.mono (by norm_num))).neg.mul
    z.hy.inv.bound).mono (by norm_num)

theorem dy1 : v.Small (v.D y-algebraMap ℝ K c.e*m/8) 0 := by
  have hn := norm_deriv v.hd z.s.sys.arc
  rw [v.hd.add,v.hd.sq,v.hd.sq] at hn
  have h1 := (z.ratio.mul z.dy0).mono (q := -1) (by norm_num)
  have h2 := (z.bounded.mul (z.speed z.s.field.mx z.bounded)).small (q := -1) (by norm_num)
  have h3 := ((z.s.hw.bound.mulS z.vanish).div (v.num 4)).mono (q := -1) (by norm_num)
  have hh : v.Small (2*w*(v.D y-algebraMap ℝ K c.e*m/8)) (-1) := by
    convert (h1.add h2).add h3 using 1
    linear_combination -hn/2
  exact (hh.cancel ((v.num 2).mul z.s.hw)).mono (by norm_num)

theorem dy2 : v.Small (v.D (v.D y)+3*algebraMap ℝ K c.e/8) 0 := by
  have h1 := z.slow (sub_mem (z.s.field.deriv _ z.s.field.my)
    (div_mem (mul_mem (F.algebraMap_mem c.e) z.s.field.mm) (ofNat_mem _ 8))) z.dy1
  convert h1.add ((((v.real c.e).mulS z.dmass).div (v.num 8)).mono (by norm_num)) using 1
  rw [v.hd.sub,v.hd.div_ofNat,v.hd.mul,v.hd.const]
  ring

theorem fs : v.Small f (-2) := by
  have hh : v.Bound (32*iw*x*y^4+6*algebraMap ℝ K c.e*w*f) (-2) := by
    exact z.low.rem.bd.mono (by norm_num)
  have h1 := (((((v.num 32).bound.mul z.s.hiw.bound).mulS z.vanish).mul
    (z.hy.bound.pow 4)).mono (q := -3) (by norm_num))
  have h2 := (hh.small (q := -3) (by norm_num)).sub h1
  rw [add_sub_cancel_left] at h2
  exact (h2.cancel (((v.num 6).mul (v.real_ne z.s.sys.he)).mul z.s.hw)).mono (by norm_num)

theorem inputs :
    LastInputs v w iw m f (fun n => v.D^[n] x) (fun n => v.D^[n] y) := by
  have hx (n : ℕ) : v.D^[n] x ∈ F ∧ v.Small (v.D^[n] x) 0 := by
    induction n with
    | zero => exact ⟨z.s.field.mx,z.vanish⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨z.s.field.deriv _ ih.1,z.slow ih.1 ih.2⟩
  have hy (n : ℕ) : v.D^[n+1] y ∈ F ∧ v.Bound (v.D^[n+1] y) 0 := by
    induction n with
    | zero => exact ⟨z.s.field.deriv _ z.s.field.my,z.dy0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨z.s.field.deriv _ ih.1,z.speed ih.1 ih.2⟩
  exact ⟨z.s.hw.bound,z.s.hiw.bound,z.s.hm.bound,z.fs,fun n => (hx n).2,z.hy.bound,fun n => (hy n).2⟩

end Large

end
end QS.RankMixed.MixedArc
