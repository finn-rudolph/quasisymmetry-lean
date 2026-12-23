module

public import QS.Proofs.TransverseGradingChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Closure of the fast chart under Δ and positivity of its fixed point. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading.Site

open QS.ParticularAlg.Fast.Branch QS.MomentField

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] [Algebra ℂ F]
  {B : Subalgebra ℂ F} {z : Jet F} (w : Site z B) (h : Correct z)
include h

theorem linX : Van w.m 2 (Δ z (x z)-x z) := w.linear w.vx ((w.slots h).dx h)
theorem linT : Van w.m 2 (Δ z (-t z)-b z) := by
  rw [(deriv h).neg]
  apply ((w.linear w.vb.neg (by rw [← sub_eq_add_neg]; exact (w.slots h).dt h))).neg.congr
  ring

def la : B := 8*w.X+12*w.A+w.Y
def ls : B := -12*w.T+12*w.B₁+7*w.S
def ly : B := -8*w.X-8*w.A

omit h [CharZero F] in
theorem va' : Van w.m 1 w.la.val :=
  ((w.vx.scale (ofNat_mem _ 8)).add (w.va.scale (ofNat_mem _ 12))).add w.vy

omit h [CharZero F] in
theorem vs' : Van w.m 1 w.ls.val :=
  (((w.vt.neg).scale (neg_mem (ofNat_mem _ 12))).add (w.vb.scale (ofNat_mem _ 12))).add
    (w.vs.scale (ofNat_mem _ 7))

omit h [CharZero F] in
theorem vy' : Van w.m 1 w.ly.val :=
  (w.vx.scale (neg_mem (ofNat_mem _ 8))).sub (w.va.scale (ofNat_mem _ 8))

theorem linA : Van w.m 2 (4*Δ z (a z)-w.la.val) := by
  apply ((w.j_low.mul w.va').sub (((w.slots h).da h).scale w.j.2)).congr
  rw [show w.la.val = 8*x z+12*a z+y z from rfl]
  rw [w.time]
  ring

theorem linB : Van w.m 2 (Δ z (b z)-(b z-s z)) := by
  apply w.linear (w.vb.sub w.vs)
  exact ((w.slots h).db h).congr (by ring)

theorem linS : Van w.m 2 (Δ z (s z)-w.ls.val) := by
  apply w.linear w.vs'
  apply ((w.slots h).ds h).congr
  change _ = _ + (-12*(-t z)+12*b z+7*s z)
  ring

theorem linY : Van w.m 2 (Δ z (y z)-w.ly.val) := by
  apply w.linear w.vy'
  apply ((w.slots h).dy h w.vy).congr
  change _ = _ + (-8*x z-8*a z)
  ring

theorem linC : Van w.m 2 (Δ z (c z)-c z) := w.linear w.vc ((w.slots h).dc h)

omit h [CharZero F] in
private theorem small {x y : F} (l : Van w.m 1 y) (e : Van w.m 2 (x-y)) : Van w.m 1 x :=
  ((e.mono (by decide : 1 ≤ 2)).add l).congr (sub_add_cancel _ _)

private theorem denom_low : Van w.m 1 (Δ z (denom (x z) (-t z) (y z))) := by
  have dx := w.small w.vx (w.linX h)
  have dt := w.small w.vb (w.linT h)
  have dy := w.small w.vy' (w.linY h)
  have d := deriv h
  have e := (w.Y-4).property
  have f := (1+w.T^2).property
  have g := (1-w.X).property
  have dt₂ := dt.scale (mul_mem (ofNat_mem _ 2) w.vt.neg.mem)
  have dx₂ := dx.neg.scale (mul_mem (ofNat_mem _ 2) (show 1-x z ∈ B from g))
  rw [denom,d.mul,d.mul,d.sub,d.ofNat,d.add,d.one,d.sq,d.sq,d.sub,d.one,sub_zero,
    zero_add,zero_sub]
  exact (((dy.times f).add (dt₂.scale e)).times (pow_mem g 2)).add (dx₂.scale (mul_mem e f))

theorem stable (v : B) : Van w.m 1 (Δ z v.val) := by
  have hv : v ∈ Algebra.adjoin ℂ ({w.X,w.T,w.A,w.B₁,w.S,w.Y,w.C,w.u} : Set B) := by
    rw [w.generate]; exact Algebra.mem_top
  induction hv using Algebra.adjoin_induction with
  | mem l hl =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact w.small w.vx (w.linX h)
    · exact w.small w.vb (w.linT h)
    · apply ((w.small w.va' (w.linA h)).frac 4).congr
      exact mul_div_cancel_left₀ _ (by norm_num : (4:F) ≠ 0)
    · exact w.small (w.vb.sub w.vs) (w.linB h)
    · exact w.small w.vs' (w.linS h)
    · exact w.small w.vy' (w.linY h)
    · exact w.small w.vc (w.linC h)
    · rw [root_diff (deriv h) w.root]
      exact ((w.denom_low h).scale (w.scalar _)).times (pow_mem w.u.2 _)
  | algebraMap c =>
    change Van w.m 1 (Δ z (algebraMap ℂ F c))
    rw [Δ,w.const,neg_zero,zero_div]
    exact ⟨0,zero_mem _,rfl⟩
  | add v u _ _ hv hu =>
    rw [Subalgebra.coe_add,(deriv h).add]
    exact hv.add hu
  | mul v u _ _ hv hu =>
    rw [Subalgebra.coe_mul,(deriv h).mul]
    exact (hv.times u.2).add (hu.scale v.2)

def D (h : Correct z) : Derivation ℂ B B where
  toFun v := ⟨_,(w.stable h v).mem⟩
  map_add' v u := Subtype.ext ((deriv h).add v.val u.val)
  map_one_eq_zero' := Subtype.ext (deriv h).one
  map_smul' k v := by
    apply Subtype.ext
    rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def]
    change Δ z (algebraMap ℂ F k*v.val) = algebraMap ℂ F k * Δ z v.val
    rw [(deriv h).mul,show Δ z (algebraMap ℂ F k) = 0 by rw [Δ,w.const,neg_zero,zero_div],
      zero_mul,zero_add]
  leibniz' v u := by
    apply Subtype.ext
    change Δ z (v.val*u.val) = v.val*Δ z u.val+u.val*Δ z v.val
    rw [(deriv h).mul,mul_comm (Δ z v.val),add_comm]

theorem fixed (v : B) : w.χ (w.D h v) = 0 := by
  have hv : Van w.m 1 (w.D h v).val := w.stable h v
  exact (show w.D h v ∈ w.m by simpa only [pow_one] using hv.ideal)

def point (h : Correct z) (hs : Two B) : Fixed B :=
  let _ := w.finite
  fixedPoint w.χ (w.D h) (w.fixed h) hs

theorem positive (hs : Two B) : (w.point h hs).Positive := by
  let p := w.point h hs
  have hz (v : B) (e : Van w.m 2 v.val) : p.q 2 v = 0 := p.vanish.mpr e.ideal
  apply Fixed.Matrix.positive (x := w.X) (v := w.T) (a := w.A) (b := w.B₁)
    (s := w.S) (y := w.Y) (c := w.C)
  refine ⟨w.members,span w.generate (Subtype.ext w.root) w.members,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fixed.jet_q,← sub_eq_zero,← map_sub]; exact hz _ (w.linX h)
  · rw [Fixed.jet_q,← sub_eq_zero,← map_sub]; exact hz _ (w.linT h)
  · have e := hz (p.D w.A*4-w.la) (by
      change Van w.m 2 (Δ z (a z)*4-w.la.val)
      rw [mul_comm]; exact w.linA h)
    simp only [la,map_sub,map_mul,map_add,map_ofNat] at e
    rw [Fixed.jet_q,mul_comm]
    exact sub_eq_zero.mp e
  · rw [Fixed.jet_q,← map_sub,← sub_eq_zero,← map_sub]; exact hz _ (w.linB h)
  · have e := hz (p.D w.S-w.ls) (w.linS h)
    simp only [ls,map_sub,map_neg,map_mul,map_add,map_ofNat] at e
    exact sub_eq_zero.mp e
  · have e := hz (p.D w.Y-w.ly) (w.linY h)
    simp only [ly,map_sub,map_neg,map_mul,map_ofNat] at e
    exact sub_eq_zero.mp e
  · rw [Fixed.jet_q,← sub_eq_zero,← map_sub]; exact hz _ (w.linC h)

end
end QS.RankTransverse.V.Fast.Grading.Site
