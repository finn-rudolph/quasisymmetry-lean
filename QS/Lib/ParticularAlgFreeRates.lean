module

public import QS.Lib.ParticularAlgFree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  (r : Forced k n x p T i b pp d f H)


namespace Free

def coeff (i H b t : Germ) := 4*(i^2-H)+12*b*t
def shift (k n i g d b t : Germ) := -12*n*b*k⁻¹^2+4*n*((i^2-3*g)*k⁻¹^2-d)*t

include r

theorem scaled (hp : p ≠ 0) :
    4*n*k⁻¹^2*(spin p T*p⁻¹) =
      (d-3)*k^2*x^2*p⁻¹ + (coeff i H b (T*p⁻¹) + 6*n*k^2*b*p⁻¹)*x +
      (shift k n i (norm p T) d b (T*p⁻¹) + constantPart k n i pp d f (norm p T)*p⁻¹) := by
  have hh := r.rot
  have he : torque k n p T = 4*n*k⁻¹^2 * spin p T := by
    have h₀ := r.hg
    rw [torque,beta,spin]
    unfold D
    field_simp
  rw [he,slope,Speed.offset] at hh
  rw [← mul_assoc,hh]
  unfold coeff shift
  field_simp

theorem bmem (hp : p ≠ 0) : beta p T*p⁻¹ ∈ sectionRing k x p T j := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hm := r.rH.fixed.mem k
  have hk := self_mem k
  have hi := r.ri.fixed.mem k
  have hb := r.rb.fixed.mem k
  have hd := r.rd.fixed.mem k
  have hg := r.hG
  have hn := r.hm
  have hx : x ∈ sectionRing k x p T j := xIn
  have ht : T*p⁻¹ ∈ sectionRing k x p T j := tIn
  have hc : p⁻¹ ∈ sectionRing k x p T j := cIn
  have hr := mul_mem (mul_mem (baseIn (mul_mem (sub_mem hd (ofNat_mem _ 3))
    (pow_mem hk 2))) (pow_mem hx 2)) hc
  have ha := add_mem (baseIn (mul_mem (ofNat_mem _ 4) (sub_mem (pow_mem hi 2) hm)))
    (mul_mem (baseIn (mul_mem (ofNat_mem _ 12) hb)) ht)
  have hw := mul_mem (baseIn (mul_mem (mul_mem (mul_mem (ofNat_mem _ 6) hn)
    (pow_mem hk 2)) hb)) hc
  have hs := add_mem (baseIn (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) hn)
    hb) (pow_mem (inv_mem hk) 2))) (mul_mem (baseIn (mul_mem (mul_mem (ofNat_mem _ 4) hn)
    (sub_mem (mul_mem (sub_mem (pow_mem hi 2) (mul_mem (ofNat_mem _ 3) hg))
      (pow_mem (inv_mem hk) 2)) hd))) ht)
  have h := add_mem (add_mem hr (mul_mem (add_mem ha hw) hx))
    (add_mem hs (mul_mem (baseIn r.part) hc))
  have hq : 4*n*k⁻¹^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) r.hn)
    (pow_ne_zero 2 (inv_ne_zero r.hk.ne_zero))
  rw [show beta p T*p⁻¹ = (4*n*k⁻¹^2)⁻¹*(4*n*k⁻¹^2*(spin p T*p⁻¹))*(norm p T)⁻¹ by
    rw [inv_mul_cancel_left₀ hq]
    unfold beta spin D
    ring, scaled r hp]
  exact mul_mem (mul_mem (baseIn (inv_mem (mul_mem (mul_mem (ofNat_mem _ 4) hn)
    (pow_mem (inv_mem hk) 2)))) h) (baseIn (inv_mem hg))

variable (hp : p ≠ 0)

include hp

theorem alphaMem : alpha x p (norm p T) (-(k^2)/2)*p⁻¹ ∈ sectionRing k x p T j := by
  rw [alpha, show ((p-x)*(-(k^2)/2)/(2*norm p T))*p⁻¹ =
    (1-x*p⁻¹)*((-(k^2)/2)/(2*norm p T)) by
    field_simp]
  exact mul_mem (sub_mem (one_mem _) (mul_mem xIn cIn)) (baseIn (div_mem
    (div_mem (neg_mem (pow_mem (self_mem k) 2)) (ofNat_mem _ 2))
    (mul_mem (ofNat_mem _ 2) r.hG)))

theorem wMem : D p*p⁻¹^2 ∈ sectionRing k x p T j := by
  have he := (r.forced_rates r.rH.fixed.D r.G).components.1
  rw [show D p = _ from he, show (alpha x p (norm p T) (-(k^2)/2)*p-beta p T*T)*p⁻¹^2 =
    alpha x p (norm p T) (-(k^2)/2)*p⁻¹ - beta p T*p⁻¹*(T*p⁻¹) by field_simp]
  exact sub_mem (alphaMem r hp) (mul_mem (bmem r hp) tIn)

theorem Dt : relative p (T*p⁻¹) ∈ sectionRing k x p T j := by
  have he := (r.forced_rates r.rH.fixed.D r.G).components.2
  have hh := sub_mem (add_mem (mul_mem (alphaMem r hp) tIn) (bmem r hp))
    (mul_mem (show T*p⁻¹ ∈ sectionRing k x p T j from tIn) (wMem r hp))
  convert hh using 1
  rw [Derivation.leibniz,Dc (p := p),smul_eq_mul,smul_eq_mul,relative_apply,he]
  field_simp
  ring


theorem stable (hj : Sign j) : Stable (sectionRing k x p T j) (relative p) := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | ha | ha | ha | ha
    · obtain ⟨u,hu,he⟩ := base_rate r ha
      rw [relative_apply,he,show (p-x)*u/p=(1-x*p⁻¹)*u by field_simp]
      exact mul_mem (sub_mem (one_mem _) (mul_mem xIn cIn)) (baseIn hu)
    · subst a
      have hk := inv_mem (self_mem k)
      have hn := r.hm
      have hf := mul_mem (neg_mem (pow_mem hk 4)) (pow_mem hn 2)
      have ht := mul_mem (mul_mem (ofNat_mem (alg k) 2) (pow_mem hk 2)) hn
      rw [relative_apply,r.DX,div_eq_mul_inv,W]
      rw [add_mul,add_mul,add_mul,mul_assoc (2*k⁻¹^2*n)]
      exact add_mem (mul_mem (pow_mem xIn 2) cIn) (add_mem
        (add_mem (mul_mem (baseIn hf) cIn) (mul_mem (baseIn ht) tIn))
        (mul_mem (baseIn (pow_mem hn 2)) cIn))
    · subst a; rw [Dc (p := p)];exact mul_mem (neg_mem cIn) (wMem r hp)
    · subst a; exact Dt r hp
    · subst a
      have hu : relative p j = 0 := by rw [relative_apply,hj.fixed.D,zero_div]
      rw [Derivation.leibniz_inv,smul_eq_mul,map_sub,hu,sub_zero]
      exact mul_mem (neg_mem (pow_mem iIn 2)) (Dt r hp)
  | algebraMap a =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact add_mem h₁ h₂
  | mul _ _ ha hb h₁ h₂ =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem ha h₂) (mul_mem hb h₁)

end Free

end

end QS.ParticularAlg.Signed
