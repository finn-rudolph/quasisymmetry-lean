module

public import QS.Lib.ParticularAlgFixed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The bounded-component pole of X. The only boundary inputs are
the H2 value of the rotation and constancy of the corresponding
polar coordinate. In particular the matching equation and d=3 are
consequences of Q₂. -/

@[expose] public section

namespace QS.ParticularAlg.Speed

open Tilt TaylorField LaurentSeries

noncomputable section

def torque (k n p T : Germ) := 4*n*norm p T*k⁻¹^2 * beta p T

structure Forced (k n x p T i b pp d f H : Germ) : Prop extends Prescribed k n x p T i b pp d f where
  rn : RealConst n
  ri : RealConst i
  rb : RealConst b
  rp : RealConst pp
  rd : RealConst d
  rf : RealConst f
  rH : RealConst H
  G : norm p T = H-k^2/4

structure Horizon (k n p T x j F : Germ) (V : ValuationSubring Germ) : Prop where
  sign : Sign j
  fixed : Fixed F
  bounded : V.valuation p ≤ 1
  boundedT : V.valuation T ≤ 1
  polar : Near V.valuation (p+j*T) F
  rotation : Near V.valuation (torque k n p T*x⁻¹) (j*n)

variable {k n x p T i b pp d f H j F : Germ} {V : ValuationSubring Germ}

def slope (k n p T i b H : Germ) := 4*(i^2-H)*p + 12*b*T + 6*n*k^2*b

def offset (k n p T i b pp d f : Germ) :=
  -12*n*b*p*k⁻¹^2 + 4*n*((i^2-3*norm p T)*k⁻¹^2-d)*T + constantPart k n i pp d f (norm p T)

namespace Forced

variable (r : Forced k n x p T i b pp d f H)
include r

theorem rot :
    torque k n p T = (d-3)*k^2*x^2 + slope k n p T i b H*x + offset k n p T i b pp d f := by
  rw [torque, r.toPrescribed.forced r.rH.fixed.D r.G]
  unfold slope offset forcedRhs
  ring

theorem part : constantPart k n i pp d f (norm p T) ∈ alg k := by
  have hn := r.hm
  have hk := self_mem k
  have hv := inv_mem hk
  have hi := r.ri.fixed.mem k
  have hg := r.hG
  unfold constantPart
  exact sub_mem (sub_mem (add_mem (mul_mem (pow_mem hn 2)
    (add_mem (add_mem (add_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem hk 2))
      (mul_mem (ofNat_mem _ 2) (pow_mem hv 2)))
      (mul_mem (mul_mem (ofNat_mem _ 8) hg) (pow_mem hv 4)))
      (mul_mem (r.rd.fixed.mem k) (pow_mem hv 2))) (mul_mem (pow_mem hk 2) (r.rf.fixed.mem k)))
      (mul_mem (ofNat_mem _ 2) (sub_mem hg (pow_mem hi 2)))))
      (mul_mem (mul_mem (ofNat_mem _ 4) hn) hi))
      (mul_mem (ofNat_mem _ 2) (r.rp.fixed.mem k)))
    (mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 8) hn) hi) hg) (pow_mem hv 2))

theorem line (h : Pole k x V) (w : Horizon k n p T x j F V) :
    d = 3 ∧ Near V.valuation (slope k n p T i b H) (j*n) := by
  have hp := Near.refl w.bounded
  have ht := Near.refl w.boundedT
  have hn := h.base r.hm
  have hb := r.rb.fixed.near h
  have hi := r.ri.fixed.near h
  have hk := h.base (self_mem k)
  have hy := h.base (inv_mem (self_mem k))
  have hg := h.base r.hG
  have hd := r.rd.fixed.near h
  have hl : Near V.valuation (slope k n p T i b H) (slope k n p T i b H) :=
    ((((Near.num 4 _).mul ((hi.pow 2).sub (r.rH.fixed.near h))).mul hp).add
      (((Near.num 12 _).mul hb).mul ht)).add ((((Near.num 6 _).mul hn).mul (hk.pow 2)).mul hb)
  have h₀ : Near V.valuation (offset k n p T i b pp d f) (offset k n p T i b pp d f) :=
    ((((((Near.num 12 _).neg.mul hn).mul hb).mul hp).mul (hy.pow 2)).add
      ((((Near.num 4 _).mul hn).mul ((((hi.pow 2).sub ((Near.num 3 _).mul hg)).mul
        (hy.pow 2)).sub hd)).mul ht)).add (h.base r.part)
  have h₁ := w.rotation.sub (h₀.mul h.inverse)
  rw [r.rot, mul_zero, sub_zero, add_mul, add_sub_cancel_right, add_mul, mul_inv_cancel_right₀ h.x_ne,
    show (d-3)*k^2*x^2*x⁻¹ = (d-3)*k^2*x by field_simp [h.x_ne]] at h₁
  have h₂ := (h₁.sub hl).mul h.inverse
  rw [add_sub_cancel_right, mul_inv_cancel_right₀ h.x_ne, mul_zero] at h₂
  have h₃ := h.eq (mul_mem (sub_mem (r.rd.fixed.mem k) (ofNat_mem _ 3)) (pow_mem (self_mem k) 2))
    (zero_mem _) h₂
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_right (pow_ne_zero 2 r.hk.ne_zero))
  rw [h₃, zero_mul, zero_add] at h₁
  exact ⟨he, h₁⟩

end Forced

end

end QS.ParticularAlg.Speed
