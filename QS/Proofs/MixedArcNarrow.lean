module

public import QS.Proofs.MixedArcLineCoeff
public import QS.Data.MixedArcOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A small coefficient B forces Dx and y to have strictly lower degrees than x² and x. Row 31 then has just two principal terms. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux


structure Narrow (v : Place K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (B R : K) : Prop where
  z : LineAt v I c w iw m f x y F B R (x/w^2)
  hb : v.Small B 0

namespace Narrow

variable (p : Narrow v I c w iw m f x y F B R)
include p


theorem hm : v.Bound m 0 := (p.z.finite p.hb.bound).1

theorem hy : v.Small y (-2) := by
  rw [p.z.s.eq]
  exact ((p.hb.mul p.z.xp.bound).mono (by norm_num)).sub
    ((p.z.hw.bound.div (v.num 2)).small (by norm_num))

theorem dx : v.Small (v.D x) (-4) := by
  have h := p.z.xp.bound
  have hr := (p.z.finite p.hb.bound).2
  have he := p.z.xp.add ((p.hb.mul p.hy.bound).mono (by norm_num))
  have h0 := h.add (((v.real c.e).mul p.hm).mono (by norm_num))
  have h1 := ((p.z.hw.bound.mul h0).neg.div (v.num 4)).small (q := -6) (by norm_num)
  have h2 := ((hr.mul (h.pow 2)).mono (q := -4) (by norm_num)).sub
    ((p.z.hw.bound.mul h).small (by norm_num))
  have h3 := h1.sub ((p.hy.mul h2.bound).mono (by norm_num))
  rw [← p.z.s.dx] at h3
  exact (h3.cancel he).mono (by norm_num)

theorem step {a : K} {q : ℚ} (ma : a ∈ F) (ha : v.Small a q) :
    v.Small (v.D a) (q-2) :=
  (p.z.shiftS p.z.xp.bound (p.z.du p.dx.bound) ma ha).mono (by linarith)

theorem iterate {a : K} {q : ℚ} (ma : a ∈ F) (ha : v.Small a q) (n : ℕ) :
    v.Small (v.D^[n] a) (q-2*n) := by
  induction n generalizing a q with
  | zero => simpa using ha
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (p.z.s.field.deriv _ ma) (p.step ma ha)).mono (by push_cast;linarith)

theorem inputs : NarrowInputs v w iw m f (fun n => v.D^[n] x) (fun n => v.D^[n] y) := by
  refine ⟨p.z.hw.bound,p.z.hiw.bound,p.hm,p.z.xp.bound,?_,?_⟩
  · intro n
    rw [Function.iterate_succ_apply]
    exact (p.iterate (p.z.s.field.deriv _ p.z.s.field.mx) p.dx n).mono (by linarith)
  · intro n
    exact (p.iterate p.z.s.field.my p.hy n).mono (by linarith)

theorem rem : v.Small (32*iw*x^5 - 6*algebraMap ℝ K c.e*w*f) (-9) := by
  have h := (p.inputs.r31_sum c).neg
  rw [p.z.s.sys.arc.r31,zero_sub,neg_neg,Function.iterate_zero_apply] at h
  exact h

theorem impossible : False := by
  have h := p.z.s.field
  have hi : v.D iw = -2*x*iw := by
    rw [eq_inv_of_mul_eq_one_right p.z.s.sys.arc.inv,v.hd.inv p.z.hw.ne,p.z.s.sys.arc.dw]
    have := p.z.hw.ne
    field_simp
  have m1 := mul_mem (mul_mem (ofNat_mem F 32) p.z.miw) (pow_mem h.mx 5)
  have m2 := mul_mem (mul_mem (mul_mem (ofNat_mem F 6) (F.algebraMap_mem c.e)) h.mw) h.mf
  have h1 := (p.step (sub_mem m1 m2) p.rem).mono (q := -11) (by norm_num)
  have h2 := h1.sub ((((v.num 2).bound.mul p.z.xp.bound).mulS p.rem).mono (by norm_num))
  have h3 := h2.sub (((((v.num 160).bound.mul p.z.hiw.bound).mul (p.z.xp.bound.pow 4)).mulS
    p.dx).mono (by norm_num))
  have df := p.inputs.fd2_sum c
  rw [sub_zero,← p.z.s.sys.arc.df] at df
  have hh : v.Small (-(128*iw*x^6)) (-11) := by
    convert h3.add (((((v.num 6).bound.mul (v.real c.e)).mul p.z.hw.bound).mulS df).mono
      (by norm_num)) using 1
    simp only [v.hd.sub,v.hd.mul,v.hd.pow,v.hd.ofNat,v.hd.const,hi,p.z.s.sys.arc.dw]
    push_cast
    ring
  exact (((v.num 128).mul p.z.hiw).mul (p.z.xp.pow 6)).neg.absurd (hh.mono (by norm_num))

end Narrow

end
end QS.RankMixed.MixedArc
