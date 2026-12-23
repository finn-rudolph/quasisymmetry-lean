module

public import QS.Lib.ParticularAlgJoint
public import QS.Lib.ParticularAlgCollapse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  (w : Branch V k x p T j) (r : Forced k n x p T i b pp d f H)


def chartRing (k p x T n d j : Germ) :=
  Algebra.adjoin ℂ {a | a ∈ alg k ∨ a = p⁻¹ ∨ a = x⁻¹ ∨ a = x*p⁻¹ ∨ a = T*p⁻¹ ∨
    a = (T*p⁻¹-j)⁻¹ ∨ a = Flow.z k n p x d}

theorem baseMem {u : Germ} (h : u ∈ alg k) : u ∈ chartRing k p x T n d j :=
  Algebra.subset_adjoin (.inl h)

theorem cMem : p⁻¹ ∈ chartRing k p x T n d j := Algebra.subset_adjoin (.inr (.inl rfl))

theorem lMem : x⁻¹ ∈ chartRing k p x T n d j := Algebra.subset_adjoin (.inr (.inr (.inl rfl)))

theorem uMem : x*p⁻¹ ∈ chartRing k p x T n d j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inl rfl))))

theorem tMem : T*p⁻¹ ∈ chartRing k p x T n d j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr (.inl rfl)))))

theorem iMem : (T*p⁻¹-j)⁻¹ ∈ chartRing k p x T n d j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))

theorem zMem : Flow.z k n p x d ∈ chartRing k p x T n d j :=
  Algebra.subset_adjoin (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))

def bias (k n p T i pp d f : Germ) := constantPart k n i pp d f (norm p T)*k^2/(4*n)

include w

theorem denominator : 1 ≤ V.valuation (T*p⁻¹-j) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hj := w.sign.fixed.mem k
  have hz := w.polar.sub (w.pole.base hj)
  by_contra! hl
  have ht := w.pole.eq (sub_mem (neg_mem hj) hj) (zero_mem _) (hz.symm.trans (Near.zero hl))
  exact (mul_ne_zero two_ne_zero w.sign.ne) (by linear_combination -ht)

include r

omit w in
theorem constMem :
    C (k^2) (norm p T) d ∈ alg k ∧ bias k n p T i pp d f ∈ alg k := by
  have hy := pow_mem (self_mem k) 2
  exact ⟨add_mem (mul_mem (neg_mem (ofNat_mem _ 2)) r.hG)
    (mul_mem (sub_mem (div_mem (one_mem _) (ofNat_mem _ 4)) (r.rd.fixed.mem k)) hy),
    div_mem (mul_mem r.part hy) (mul_mem (ofNat_mem _ 4) r.hm)⟩

theorem scaledSpin :
    spin p T*p⁻¹ = Flow.z k n p x d + C (k^2) (norm p T) d*(T*p⁻¹) +
      bias k n p T i pp d f*p⁻¹ := by
  obtain ⟨hi,hb⟩ := w.radial r
  rw [forcedSpin r hi hb]
  unfold Flow.z bias
  ring

theorem chartBound : ∀ a ∈ chartRing k p x T n d j, V.valuation a ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := constMem r
  have hz := ((Near.refl w.bound).sub ((w.pole.base h₂).mul w.inverse)).sub
    ((w.pole.base h₁).mul w.polar)
  rw [scaledSpin w r,add_sub_cancel_right,add_sub_cancel_right] at hz
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with hu | hu | hu | hu | hu | hu | hu
    · exact (w.pole.base hu).le
    · subst u; exact w.inverse.le
    · subst u; exact w.pole.inverse.le
    · subst u; exact w.small.le
    · subst u; exact w.polar.le
    · subst u; rw [map_inv₀]; exact inv_le_one_of_one_le₀ (denominator w)
    · subst u; exact hz.le
  | algebraMap z => exact (w.pole.const z).le
  | add _ _ _ _ h₁ h₂ => exact V.valuation.map_add_le h₁ h₂
  | mul _ _ _ _ h₁ h₂ =>
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h₂).trans h₁

theorem rotMem : beta p T*p⁻¹ ∈ chartRing k p x T n d j := by
  rw [show beta p T*p⁻¹ = (spin p T*p⁻¹)*(norm p T)⁻¹ by
    unfold Speed.beta spin D
    ring, scaledSpin w r]
  obtain ⟨h₁,h₂⟩ := constMem r
  exact mul_mem (add_mem (add_mem zMem (mul_mem (baseMem h₁) tMem))
    (mul_mem (baseMem h₂) cMem)) (baseMem (inv_mem r.hG))

end

end QS.ParticularAlg.Signed
