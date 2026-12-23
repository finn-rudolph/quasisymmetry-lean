module

public import QS.Proofs.AlgSignedLimitChart
public import QS.Proofs.AlgSignedLimitField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The scaled derivation on the pole chart. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local

def tiltTail (k n c t : Germ) := (-k⁻¹^4*n^2+n^2)*c + 2*k⁻¹^2*n*t

variable {V : ValuationSubring Germ} {k n x p T i j pp d f U H r z : Germ}
  (h : Data k n x p T i j pp d f U H)
  (v : Place V k p T z)

theorem dc (p r : Germ) : relative r p⁻¹ = p⁻¹ * -speed p r := by
  rw [Derivation.leibniz_inv,smul_eq_mul,relative_apply,speed,div_eq_mul_inv]
  ring

include h

theorem dbase (r : Germ) (a : Germ) :
    relative r a = (p*r⁻¹-x*r⁻¹)*relative (p-x) a := by
  rw [relative_apply,relative_apply,← sub_mul, mul_comm (p-x),mul_assoc,mul_div_cancel₀ _ h.hs,
    div_eq_mul_inv,mul_comm]

theorem base_stable {a : Germ} (ha : a ∈ alg k) : relative (p-x) a ∈ alg k :=
  derivation_mem (by rw [h.euler]; exact self_mem _) ha

theorem tail_mem : tiltTail k n p⁻¹ (T*p⁻¹) ∈ localA k n p T U z := by
  have hn : n ∈ localA k n p T U z := Local.baseIn h.hm
  have hk : k⁻¹ ∈ localA k n p T U z := Local.baseIn (inv_mem (self_mem k))
  exact add_mem (mul_mem (add_mem (mul_mem (neg_mem (pow_mem hk 4)) (pow_mem hn 2))
    (pow_mem hn 2)) Local.cIn) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem hk 2)) hn) Local.tIn)

theorem dnormal :
    relative p (x*p⁻¹) = x*p⁻¹*(x*p⁻¹-speed p p) + p⁻¹*tiltTail k n p⁻¹ (T*p⁻¹) := by
  rw [Derivation.leibniz,dc,smul_eq_mul,smul_eq_mul,relative_apply,h.DX,W,tiltTail,div_eq_mul_inv]
  ring

def logX (k n x p T r : Germ) := x*r⁻¹ + tiltTail k n p⁻¹ (T*p⁻¹)*(p*x⁻¹)*r⁻¹

theorem dx (r : Germ) : relative r x = logX k n x p T r*x := by
  have hx := h.xn
  have hp := h.pn
  have hk := h.hk.ne_zero
  rw [relative_apply,h.DX,logX,tiltTail,W]
  field_simp
  ring

theorem dlarge (r : Germ) :
    relative r (p*x⁻¹) = p*x⁻¹*(speed p r - logX k n x p T r) := by
  have hx := h.xn
  have hp := h.pn
  have he : relative r p = p*speed p r := by rw [relative_apply,speed];field_simp
  rw [Derivation.leibniz,Derivation.leibniz_inv,he,dx h]
  simp only [smul_eq_mul]
  field_simp
  ring

include v in
theorem dt (r : Germ) :
    relative r (T*p⁻¹) =
      p⁻¹^2*((p*r⁻¹-x*r⁻¹)*U - 2*norm p T*speed p r)*(T*p⁻¹)⁻¹*2⁻¹ := by
  have hp := h.pn
  have ht : T*p⁻¹ ≠ 0 := fun e => by simpa [e] using v.polar
  have he : (T*p⁻¹)^2 = norm p T*p⁻¹^2 - 1 := by unfold Tilt.norm; field_simp; ring
  have hr := congrArg (relative r) he
  rw [Origin.d_sq,map_sub,Derivation.map_one_eq_zero,Derivation.leibniz _ (norm p T),
    dbase h r (norm p T), h.eu,Origin.d_sq,dc,smul_eq_mul,smul_eq_mul] at hr
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ht)
  rw [hr]
  generalize T*p⁻¹ = a at ht ⊢
  rw [show 2*a*(p⁻¹^2*((p*r⁻¹-x*r⁻¹)*U - 2*norm p T*speed p r)*a⁻¹*2⁻¹) =
        p⁻¹^2*((p*r⁻¹-x*r⁻¹)*U - 2*norm p T*speed p r) by field_simp]
  ring

variable (ma : p*r⁻¹ ∈ localA k n p T U z) (mb : x*r⁻¹ ∈ localA k n p T U z)
  (mw : speed p r ∈ localA k n p T U z)

include v ma mb mw in
theorem stable (mz : relative r z ∈ localA k n p T U z) :
    Stable (localA k n p T U z) (relative r) := by
  let A := localA k n p T U z
  have hd (a : Germ) (ha : a ∈ alg k) : relative r a ∈ A := by
    rw [dbase h]
    exact mul_mem (sub_mem ma mb) (Local.baseIn (base_stable h ha))
  have hc : relative r p⁻¹ ∈ A := by rw [dc]; exact mul_mem Local.cIn (neg_mem mw)
  have ht : relative r (T*p⁻¹) ∈ A := by
    rw [dt h v]
    exact mul_mem (mul_mem (mul_mem (pow_mem Local.cIn 2)
      (sub_mem (mul_mem (sub_mem ma mb) (Local.baseIn h.hu))
      (mul_mem (mul_mem (ofNat_mem _ 2) (Local.baseIn h.hG)) mw))) itIn)
      (Local.baseIn (inv_mem (ofNat_mem _ 2)))
  have he : relative r (denom k n (norm p T) U p⁻¹ (T*p⁻¹)) ∈ A := by
    have m₁ := add_mem (mul_mem (ofNat_mem _ 4) h.hu)
      (mul_mem (ofNat_mem _ 2) (pow_mem (self_mem k) 2))
    have m₂ := mul_mem (mul_mem (mul_mem (ofNat_mem _ 4) h.hm) h.hG)
      (pow_mem (inv_mem (self_mem k)) 2)
    rw [denom,map_add,Derivation.leibniz,Derivation.leibniz _ (4*n*norm p T*k⁻¹^2) p⁻¹]
    simp only [smul_eq_mul]
    exact add_mem (add_mem (mul_mem (Local.baseIn m₁) ht) (mul_mem Local.tIn (hd _ m₁)))
      (add_mem (mul_mem (Local.baseIn m₂) hc) (mul_mem Local.cIn (hd _ m₂)))
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | rfl | rfl | rfl | rfl | rfl
    · exact hd _ ha
    · exact hc
    · exact ht
    · exact mz
    · rw [Derivation.leibniz_inv,smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem itIn _)) ht
    · rw [Derivation.leibniz_inv,smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem idIn _)) he
  | algebraMap a => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul _ _ ha hb h₁ h₂ =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem ha h₂) (mul_mem hb h₁)


end

end QS.ParticularAlg.ConicEnd
