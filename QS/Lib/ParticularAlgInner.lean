module

public import QS.Lib.ParticularAlgStretch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}

namespace Stretch


structure Deep (V : ValuationSubring Germ) (k x p T j : Germ) : Prop extends
  Cone V k x p T j (p*x⁻¹)

inductive Lift (k x p T j : Germ) : Germ → Germ → Prop where
  | base {a : Germ} : a ∈ alg k → Lift k x p T j a a
  | c : Lift k x p T j p⁻¹ 0
  | u : Lift k x p T j (p*x⁻¹) 0
  | t : Lift k x p T j (T*p⁻¹) (-j)
  | sub {a b a' b' : Germ} : Lift k x p T j a a' → Lift k x p T j b b' →
      Lift k x p T j (a-b) (a'-b')
  | mul {a b a' b' : Germ} : Lift k x p T j a a' → Lift k x p T j b b' →
      Lift k x p T j (a*b) (a'*b')

variable {a a' e e' : Germ}

theorem Lift.neg (h : Lift k x p T j a a') : Lift k x p T j (-a) (-a') := by
  simpa only [zero_sub] using (Lift.base (zero_mem (alg k))).sub h

theorem Lift.add (h : Lift k x p T j a a') (g : Lift k x p T j e e') :
    Lift k x p T j (a+e) (a'+e') := by simpa only [sub_neg_eq_add] using h.sub g.neg

theorem Lift.near (h : Lift k x p T j a a') (w : Deep V k x p T j) :
    Near V.valuation a a' := by
  induction h with
  | base ha => exact w.pole.base ha
  | c => exact w.toCone.c.near
  | u => exact w.small
  | t => exact w.polar
  | sub _ _ ha hg => exact ha.sub hg
  | mul _ _ ha hg => exact ha.mul hg

theorem Lift.one : Lift k x p T j 1 1 := .base (one_mem _)

theorem Lift.pow (h : Lift k x p T j a a') (m : ℕ) :
    Lift k x p T j (a^m) (a'^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ m ih => rw [pow_succ,pow_succ];exact ih.mul h

variable (w : Deep V k x p T j) (r : Forced k n x p T i b pp 3 f H)
  (hi : i^2=H) (hb : b=0)

include r

theorem ymem : Y k p T ∈ alg k := div_mem (pow_mem (self_mem k) 2)
  (mul_mem (ofNat_mem _ 4) r.hG)

include w

omit r in
theorem l : Lift k x p T j x⁻¹ 0 := by
  have h := (Lift.c (p := p) (k := k) (x := x) (T := T) (j := j)).mul Lift.u
  rwa [inv_mul_cancel_left₀ w.toCone.pn,zero_mul] at h

theorem Xrate : Lift k x p T j (relative x x*x⁻¹) 1 := by
  have hx := w.pole.x_ne
  have hp := w.toCone.pn
  have hn := r.hm
  have hk := inv_mem (self_mem k)
  have hf := add_mem (mul_mem (neg_mem (pow_mem hk 4)) (pow_mem hn 2)) (pow_mem hn 2)
  have ht := mul_mem (mul_mem (ofNat_mem (alg k) 2) (pow_mem hk 2)) hn
  have hz := ((Lift.base hf).mul (l w)).add ((Lift.base ht).mul (Lift.t.mul Lift.u))
  have hu := (Lift.one.add (hz.mul (l w)))
  rw [mul_zero,add_zero] at hu
  convert hu using 1
  rw [relative_apply,r.DX,W]
  field_simp [r.hk.ne_zero]
  ring

include hi hb

theorem spinL : Lift k x p T j (spin p T*x⁻¹) 0 := by
  obtain ⟨hc,hf⟩ := constMem r
  have h := ((Lift.base hc).mul (Lift.t.mul Lift.u)).add ((Lift.base hf).mul (l w))
  have hp := w.toCone.pn
  rw [forcedSpin r hi hb,A]
  simp only [sub_self,zero_mul,zero_div,zero_add,add_mul]
  unfold bias at h
  rw [show T*p⁻¹*(p*x⁻¹) = T*x⁻¹ by field_simp, mul_zero,mul_zero,mul_zero,zero_add,
    ← mul_assoc] at h
  exact h

theorem betaL : Lift k x p T j (beta p T*x⁻¹) 0 := by
  have h := (spinL w r hi hb).mul (.base (inv_mem r.hG))
  rw [zero_mul] at h
  convert h using 1
  unfold beta spin D
  ring

theorem Prate : Lift k x p T j (relative x p*p⁻¹) (Y k p T) := by
  have hd := (r.forced_rates r.rH.fixed.D r.G).components
  have h := ((Lift.one.sub Lift.u).mul (Lift.base (ymem r))).sub
    ((betaL w r hi hb).mul Lift.t)
  simp only [zero_mul,sub_zero,one_mul] at h
  convert h using 1
  rw [relative_apply,hd.1,alpha,Y]
  have hp := w.toCone.pn
  have hx := w.pole.x_ne
  have hg := r.hg
  field_simp
  ring

end Stretch

end

end QS.ParticularAlg.Signed
