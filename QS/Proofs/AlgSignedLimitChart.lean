module

public import QS.Proofs.AlgSignedLimitSpeed
public import QS.Lib.ParticularAlgCollapse
public import QS.Lib.ParticularAlgVertical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! One bounded affine ring covers all choices of scale in a given
direction. Its generators are c = 1/p, t = T/p, the smaller ratio z,
and two inverses. All nonzero algebraic functions of k are units. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed

def localA (k n p T U z : Germ) : Subalgebra ℂ Germ :=
  Algebra.adjoin ℂ {a | a ∈ alg k ∨ a = p⁻¹ ∨ a = T*p⁻¹ ∨ a = z ∨ a = (T*p⁻¹)⁻¹ ∨
    a = (denom k n (norm p T) U p⁻¹ (T*p⁻¹))⁻¹}

structure Place (V : ValuationSubring Germ) (k p T z : Germ) : Prop extends Pole k p V where
  polar : V.valuation (T*p⁻¹) = 1
  ratio : V.valuation z ≤ 1

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}

theorem make_place (v : Pole k p V) (hg : norm p T ∈ alg k) (hz : V.valuation z ≤ 1) :
    Place V k p T z := by
  have hp := v.x_ne
  have he : (T*p⁻¹)^2 = norm p T*p⁻¹^2 - 1 := by
    unfold Tilt.norm
    field_simp
    ring
  have hs := ((v.base hg).mul (v.inverse.pow 2)).diff
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hs
  have h : V.valuation ((T*p⁻¹)^2) = 1 := by
    rw [he,sub_eq_add_neg,V.valuation.map_add_eq_of_lt_right (by
      rw [V.valuation.map_neg,map_one];exact hs),V.valuation.map_neg,map_one]
  rw [map_pow] at h
  exact ⟨v,(pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ) ≠ 0)).mp
    (h.trans (one_pow _).symm),hz⟩

namespace Local

theorem baseIn {a : Germ} (ha : a ∈ alg k) : a ∈ localA k n p T U z :=
  Algebra.subset_adjoin (.inl ha)
theorem cIn : p⁻¹ ∈ localA k n p T U z := Algebra.subset_adjoin (.inr (.inl rfl))
theorem tIn : T*p⁻¹ ∈ localA k n p T U z := Algebra.subset_adjoin (.inr (.inr (.inl rfl)))
theorem zIn : z ∈ localA k n p T U z := Algebra.subset_adjoin (.inr (.inr (.inr (.inl rfl))))
theorem itIn : (T*p⁻¹)⁻¹ ∈ localA k n p T U z :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr (.inl rfl)))))
theorem idIn : (denom k n (norm p T) U p⁻¹ (T*p⁻¹))⁻¹ ∈ localA k n p T U z :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr (.inr rfl)))))

variable (h : Data k n x p T i j pp d f U H) (v : Place V k p T z)

include h

theorem gamma_mem : gamma k d U H ∈ alg k :=
  add_mem (sub_mem (mul_mem (ofNat_mem _ 4) h.hh) (mul_mem (ofNat_mem _ 2) h.hu))
    (mul_mem (h.hd.mem _) (pow_mem (self_mem k) 2))

theorem den_val (v : Place V k p T z) :
    V.valuation (denom k n (norm p T) U p⁻¹ (T*p⁻¹)) = 1 := by
  have hd := v.base_unit _ (add_mem (mul_mem (ofNat_mem (alg k) 4) h.hu)
    (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))) h.hA
  have hh := ((v.toPole.base (mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) h.hm)
    h.hG) (pow_mem (inv_mem (self_mem k)) 2))).mul v.toPole.inverse).diff
  rw [mul_zero,sub_zero] at hh
  rw [denom,V.valuation.map_add_eq_of_lt_left (by rw [map_mul V.valuation (4*U+2*k^2),hd,v.polar,one_mul];exact hh),
    map_mul,hd,v.polar,one_mul]

include v in
theorem bounded : ∀ a ∈ localA k n p T U z, V.valuation a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | rfl | rfl | rfl | rfl | rfl
    · exact (v.toPole.base ha).le
    · exact v.toPole.inverse.le
    · exact v.polar.le
    · exact v.ratio
    · rw [map_inv₀,v.polar,inv_one]
    · rw [map_inv₀,den_val h v,inv_one]
  | algebraMap a => exact (v.toPole.const a).le
  | add _ _ _ _ h₁ h₂ => exact V.valuation.map_add_le h₁ h₂
  | mul _ _ _ _ h₁ h₂ =>
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h₂).trans h₁

theorem errT_mem : errT k n (norm p T) U i d ∈ alg k := by
  unfold errT
  have hi := h.hi.mem k
  have hd := h.hd.mem k
  have hn := h.hm
  have hu := h.hu
  have hg := h.hG
  have hk := pow_mem (inv_mem (self_mem k)) 2
  exact sub_mem (add_mem (sub_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 8))
    hn) hk) hu) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 12) hn) hk) hg))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) hn) hk) (pow_mem hi 2)))
    (mul_mem (mul_mem (ofNat_mem _ 4) hn) (add_mem (one_mem _) hd))

theorem err0_mem : err0 k n (norm p T) U i pp d f ∈ alg k := by
  unfold err0
  have hi := h.hi.mem k
  have hd := h.hd.mem k
  have hf := h.hf.mem k
  have hpp := h.hpp.mem k
  have hn := h.hm
  have hu := h.hu
  have hg := h.hG
  have hk := inv_mem (self_mem k)
  have hn₂ := pow_mem hn 2
  exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (mul_mem (mul_mem (neg_mem (ofNat_mem _ 4)) hu)
      (add_mem (mul_mem (neg_mem (pow_mem hk 4)) hn₂) hn₂))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 8) hn₂) (pow_mem hk 4)) hg))
    (mul_mem (pow_mem hk 2) (sub_mem (mul_mem hn₂ hd)
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 8) hn) hi) hg))))
    (mul_mem (mul_mem (pow_mem (self_mem k) 2) hn₂) hf))
    (mul_mem (mul_mem (ofNat_mem _ 2) hn₂) (sub_mem hg (pow_mem hi 2))))
    (mul_mem (mul_mem (ofNat_mem _ 4) hn) hi))
    (mul_mem (ofNat_mem _ 2) hpp)

variable {A : Subalgebra ℂ Germ} (ha : ∀ a ∈ alg k, a ∈ A)
  (ma : p*r⁻¹ ∈ A) (mb : x*r⁻¹ ∈ A)
  (mc : p⁻¹ ∈ A) (mt : T*p⁻¹ ∈ A)
  (mq : gamma k d U H*x^2*p⁻¹*r⁻¹ ∈ A)

include ha ma mb mc mt in
theorem corr_mem :
    corr k n (norm p T) U i j pp d f p⁻¹ (T*p⁻¹) (p*r⁻¹) (x*r⁻¹) ∈ A := by
  unfold corr
  have hj := ha _ (h.hj.mem k)
  have hn := ha _ h.hm
  have hu := ha _ h.hu
  have hk := ha _ (self_mem k)
  have hki := ha _ (inv_mem (self_mem k))
  have h₁ := ha _ (errT_mem h)
  have h₂ := ha _ (err0_mem h)
  exact add_mem (mul_mem (neg_mem (add_mem (add_mem (sub_mem
    (mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 6) hn) (pow_mem hk 2)) hj) mb)
    (mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 12) hn) hj) (pow_mem hki 2)) ma))
    (mul_mem (mul_mem h₁ mt) ma)) (mul_mem (mul_mem h₂ mc) ma))) mt)
    (mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) hn) (pow_mem hki 2)) hu)
      (sub_mem ma mb))

include ha ma mb mc mt mq in
theorem speed_mem (mid : (denom k n (norm p T) U p⁻¹ (T*p⁻¹))⁻¹ ∈ A) : speed p r ∈ A := by
  rw [← inv_mul_cancel_left₀ h.den_ne (speed p r), h.scaled]
  apply mul_mem mid
  apply add_mem _ (mul_mem mc (corr_mem h ha ma mb mc mt))
  apply mul_mem mt
  unfold lead
  have hg := ha _ h.hG
  have hi := ha _ (h.hi.mem k)
  have hj := ha _ (h.hj.mem k)
  have hu := ha _ h.hu
  have hv := ha _ h.hh
  have hk := ha _ (self_mem k)
  exact sub_mem (add_mem (mul_mem (sub_mem (mul_mem (ofNat_mem _ 8) hu)
    (mul_mem (ofNat_mem _ 4) hv)) ma) (mul_mem (add_mem (sub_mem (sub_mem (add_mem
      (sub_mem (mul_mem (ofNat_mem _ 8) hv) (mul_mem (ofNat_mem _ 6) hu))
      (mul_mem (ofNat_mem _ 4) hg)) (mul_mem (ofNat_mem _ 4) (pow_mem hi 2)))
      (mul_mem (mul_mem (ofNat_mem _ 12) mt) hj))
      (mul_mem (ofNat_mem _ 6) (pow_mem hk 2))) mb)) mq

end Local


end

end QS.ParticularAlg.ConicEnd
