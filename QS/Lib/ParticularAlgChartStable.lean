module

public import QS.Lib.ParticularAlgChartRing
public import QS.Lib.ParticularAlgLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  (w : Branch V k x p T j) (r : Forced k n x p T i b pp d f H)


def xrate (k n x p T : Germ) := x*p⁻¹ + W k n T*p⁻¹*x⁻¹

include w r

theorem alphaMem : alpha x p (norm p T) (-(k^2)/2)*p⁻¹ ∈ chartRing k p x T n d j := by
  rw [alpha, show ((p-x)*(-(k^2)/2)/(2*norm p T))*p⁻¹ =
    (1-x*p⁻¹)*((-(k^2)/2)/(2*norm p T)) by
    have hp := w.pn
    field_simp]
  exact mul_mem (sub_mem (one_mem _) uMem) (baseMem (div_mem
    (div_mem (neg_mem (pow_mem (self_mem k) 2)) (ofNat_mem _ 2))
    (mul_mem (ofNat_mem _ 2) r.hG)))

theorem wMem : D p*p⁻¹^2 ∈ chartRing k p x T n d j := by
  have he := (r.forced_rates r.rH.fixed.D r.G).components.1
  rw [show D p = _ from he, show (alpha x p (norm p T) (-(k^2)/2)*p-beta p T*T)*p⁻¹^2 =
    alpha x p (norm p T) (-(k^2)/2)*p⁻¹ - beta p T*p⁻¹*(T*p⁻¹) by have hp := w.pn; field_simp]
  exact sub_mem (alphaMem w r) (mul_mem (rotMem w r) tMem)

omit w in
theorem xMem : xrate k n x p T ∈ chartRing k p x T n d j := by
  have hk := inv_mem (self_mem k)
  have hn := r.hm
  have hf : -k⁻¹^4*n^2 + n^2 ∈ alg k :=
    add_mem (mul_mem (neg_mem (pow_mem hk 4)) (pow_mem hn 2)) (pow_mem hn 2)
  have ht := mul_mem (mul_mem (ofNat_mem (alg k) 2) (pow_mem hk 2)) hn
  rw [xrate,W,show (-k⁻¹^4*n^2+2*k⁻¹^2*n*T+n^2)*p⁻¹ =
    (-k⁻¹^4*n^2+n^2)*p⁻¹ + 2*k⁻¹^2*n*(T*p⁻¹) by ring]
  exact add_mem uMem (mul_mem (add_mem (mul_mem (baseMem hf) cMem)
    (mul_mem (baseMem ht) tMem)) lMem)

theorem Dx : relative p x = x*xrate k n x p T := by
  rw [relative_apply,r.DX,xrate]
  have hx := w.pole.x_ne
  field_simp

omit w r in
theorem Dc : relative p p⁻¹ = -p⁻¹*(D p*p⁻¹^2) := by
  rw [Derivation.leibniz_inv,smul_eq_mul,relative_apply,div_eq_mul_inv]
  unfold D
  ring

theorem Du : ∃ a ∈ chartRing k p x T n d j, relative p (x*p⁻¹) = x*p⁻¹*a := by
  refine ⟨_,sub_mem (xMem r) (wMem w r),?_⟩
  rw [Derivation.leibniz,Dx w r,Dc (p := p),smul_eq_mul,smul_eq_mul]
  ring

theorem Dt : relative p (T*p⁻¹) ∈ chartRing k p x T n d j := by
  have he := (r.forced_rates r.rH.fixed.D r.G).components.2
  have hh := sub_mem (add_mem (mul_mem (alphaMem w r) tMem) (rotMem w r))
    (mul_mem (show T*p⁻¹ ∈ chartRing k p x T n d j from tMem) (wMem w r))
  convert hh using 1
  rw [Derivation.leibniz,Dc (p := p),smul_eq_mul,smul_eq_mul,relative_apply,he]
  have hp := w.pn
  field_simp
  ring

theorem Dz : relative p (Flow.z k n p x d) ∈ chartRing k p x T n d j := by
  have hf : Fixed ((d-3)/(4*n)) := fixed_div (r.rd.fixed.sub (fixed_num 3))
    ((fixed_num 4).mul r.rn.fixed)
  have hh : relative p ((d-3)/(4*n)) = 0 := by rw [relative_apply,hf.D,zero_div]
  have hk : relative p k = k*(1-x*p⁻¹) := by
    rw [relative_apply,r.Dk]
    have hp := w.pn
    field_simp
  have he : Flow.z k n p x d = ((d-3)/(4*n))*(k^2)^2*x^2*p⁻¹ := by
    unfold Flow.z A
    ring
  have hc := mul_mem (show Flow.z k n p x d ∈ chartRing k p x T n d j from zMem)
    (sub_mem (add_mem (mul_mem (ofNat_mem _ 4) (sub_mem (one_mem _) uMem))
      (mul_mem (ofNat_mem _ 2) (xMem r))) (wMem w r))
  convert hc using 1
  rw [he]
  simp only [Derivation.leibniz,smul_eq_mul,Dc (p := p),Dx w r, Origin.d_sq, hk, hh]
  ring

theorem stable : Stable (chartRing k p x T n d j) (relative p) := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | ha | ha | ha | ha | ha | ha
    · obtain ⟨u,hu,he⟩ := base_rate r ha
      rw [relative_apply,he,show (p-x)*u/p=(1-x*p⁻¹)*u by have hp := w.pn;field_simp]
      exact mul_mem (sub_mem (one_mem _) uMem) (baseMem hu)
    · subst a; rw [Dc (p := p)];exact mul_mem (neg_mem cMem) (wMem w r)
    · subst a
      rw [Derivation.leibniz_inv,smul_eq_mul,Dx w r,
        show -(x⁻¹^2)*(x*xrate k n x p T) = -x⁻¹*xrate k n x p T by
          have hx := w.pole.x_ne
          field_simp]
      exact mul_mem (neg_mem lMem) (xMem r)
    · subst a
      obtain ⟨u,hu,he⟩ := Du w r
      rw [he]
      exact mul_mem uMem hu
    · subst a; exact Dt w r
    · subst a
      have hj : relative p j = 0 := by rw [relative_apply,w.sign.fixed.D,zero_div]
      rw [Derivation.leibniz_inv,smul_eq_mul,map_sub,hj,sub_zero]
      exact mul_mem (neg_mem (pow_mem iMem 2)) (Dt w r)
    · subst a; exact Dz w r
  | algebraMap a =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact add_mem h₁ h₂
  | mul _ _ ha hb h₁ h₂ =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem ha h₂) (mul_mem hb h₁)

end

end QS.ParticularAlg.Signed
