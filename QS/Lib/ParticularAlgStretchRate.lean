module

public import QS.Lib.ParticularAlgInner
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}

namespace Stretch


variable (w : Deep V k x p T j) (r : Forced k n x p T i b pp 3 f H)
  (hi : i^2=H) (hb : b=0)


variable {a a' : Germ}

include w r hi hb

theorem diff (h : Lift k x p T j a a') :
    Lift k x p T j (relative x a) (relative (x-p) a') := by
  have hp := w.toCone.pn
  have hx := w.pole.x_ne
  have hl := Xrate w r
  have hu := Prate w r hi hb
  induction h with
  | @base a ha =>
    have hm := derivation_mem (show relative (x-p) k ∈ alg k by
      rw [rate r];exact neg_mem (self_mem _)) ha
    have h := ((Lift.one (k := k) (x := x) (p := p) (T := T) (j := j)).sub Lift.u).mul
      (Lift.base hm)
    rw [sub_zero,one_mul] at h
    convert h using 1
    rw [relative_apply,relative_apply]
    have hn := sub_ne_zero.mpr (sub_ne_zero.mp r.hs).symm
    field_simp
  | c =>
    have h := (Lift.c.mul hu).neg
    rw [zero_mul,neg_zero] at h
    rw [map_zero,Derivation.leibniz_inv,smul_eq_mul]
    convert h using 1
    ring
  | t =>
    have hh := (spinL w r hi hb).mul (Lift.c.pow 2)
    rw [zero_mul] at hh
    rw [map_neg,relative_apply _ j,w.sign.fixed.D,zero_div,neg_zero]
    convert hh using 1
    rw [Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      relative_apply,relative_apply]
    unfold spin D
    field_simp
    ring
  | u =>
    have h := Lift.u.mul (hu.sub hl)
    rw [zero_mul] at h
    rw [map_zero]
    convert h using 1
    rw [Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  | sub _ _ h₁ h₂ => rw [map_sub,map_sub];exact h₁.sub h₂
  | mul h₁ h₂ d₁ d₂ =>
    rw [Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    exact (h₁.mul d₂).add (h₂.mul d₁)

theorem step {m : ℕ} (h : Lift k x p T j (a*p⁻¹*x⁻¹^m) a') :
    Lift k x p T j (D a*p⁻¹*x⁻¹^(m+1))
      (relative (x-p) a'+a'*(Y k p T+m)) := by
  have h₁ := (Prate w r hi hb).add
    ((Lift.base (natCast_mem (alg k) m)).mul (Xrate w r))
  rw [mul_one] at h₁
  convert (diff w r hi hb h).add (h.mul h₁) using 1
  rw [Derivation.leibniz,Derivation.leibniz,Derivation.leibniz_inv,
    Derivation.leibniz_pow,Derivation.leibniz_inv]
  simp only [smul_eq_mul,nsmul_eq_mul,relative_apply]
  have hp := w.toCone.pn
  have hx := w.pole.x_ne
  unfold D
  cases m with
  | zero => simp;ring
  | succ m => simp only [Nat.add_sub_cancel,pow_succ];field_simp;ring

theorem spin₂ : Lift k x p T j (cross2 p T*x⁻¹^2) 0 := by
  have h := (diff w r hi hb (spinL w r hi hb)).add
    ((spinL w r hi hb).mul (Xrate w r))
  rw [map_zero,zero_mul,zero_add] at h
  convert h using 1
  have he : relative x (spin p T) = cross2 p T/x := by
    rw [relative_apply]
    have ht : ∀ z, D z = relative 1 z := fun z => (div_one _).symm
    unfold spin cross2
    rw [show derivative ℂ _ = relative 1 _ from ht _]
    simp only [ht,Derivation.leibniz,smul_eq_mul,map_sub]
    ring
  rw [Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul,he]
  ring

theorem spin₃ {a : Germ} (h₂ : Lift k x p T j (D (D p)*p⁻¹*x⁻¹^2) a) :
    Lift k x p T j (cross3 p T*x⁻¹^3) 0 := by
  have h := ((diff w r hi hb (spin₂ w r hi hb)).add
    ((spin₂ w r hi hb).mul (((Xrate w r).add (Xrate w r)).sub (Prate w r hi hb)))).add
    ((spinL w r hi hb).mul h₂)
  simp only [map_zero,zero_mul,zero_add] at h
  convert h using 1
  have he : relative x (cross2 p T) = (cross3 p T + D p*D (D T) - D T*D (D p))/x := by
    rw [relative_apply]
    have ht : ∀ z, D z = relative 1 z := fun z => (div_one _).symm
    unfold cross2 cross3
    rw [show derivative ℂ _ = relative 1 _ from ht _]
    simp only [ht,Derivation.leibniz,smul_eq_mul,map_sub]
    ring
  rw [Derivation.leibniz,Origin.d_sq,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,he,relative_apply x p]
  have hp := w.toCone.pn
  have hx := w.pole.x_ne
  unfold cross3 cross2 spin D
  field_simp
  ring

end Stretch

end

end QS.ParticularAlg.Signed
