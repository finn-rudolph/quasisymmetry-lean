module

public import QS.Lib.ClockCurveExclusionAngular
public import QS.Lib.ActiveClockFieldRewrite
import Mathlib.Tactic.Ring

/-! A finite window at the pole of z. Digit zero is y = 1/z.
After clearing denominators the discarded tail is a polynomial multiple
of y^k. Transcendence of y then suffices for coefficient extraction. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open Polynomial Cert ActiveClock Packed

open Cert (eval)

noncomputable section

def point (x : ℕ → ℂ) (y : Rat) (i : ℕ) := if i = 0 then y else C₀ (x i)
def base (x : ℕ → ℂ) (i : ℕ) := if i = 0 then 1 else x i
def sym (x : ℕ → ℂ) (i : ℕ) : ℂ[X] := if i = 0 then X else C (x i)

variable (x : ℕ → ℂ) (y : Rat)

theorem mono_sym (m : ℕ) :
    mono (sym x) m = C (mono (base x) m) * X ^ digit m 0 := by
  rw [mono_eq_prod _ (Nat.le_succ m),mono_eq_prod _ (Nat.le_succ m),
    Finset.prod_range_succ',Finset.prod_range_succ']
  simp [sym,base,map_prod]

theorem val_point (p : Packed) :
    aeval y (val (sym x) p) = val (point x y) p := by
  simp only [val,Cert.eval,mono,map_list_sum,List.map_map,Function.comp_def,map_mul,
    map_intCast,map_prod,map_pow]
  have he (i : ℕ) : aeval y (sym x i) = point x y i := by
    by_cases h : i = 0 <;> simp [sym,point,h,C₀]
  simp only [he]

def clip (k : ℕ) (p : Packed) : Packed :=
  ⟨p.terms.filter (fun t => Nat.blt (digit t.2 0) k), p.ok⟩

def takePower (i : ℕ) (p : Packed) : Packed :=
  raw ((p.terms.filter (fun t => Nat.beq (digit t.2 0) i)).map
    (fun t => (t.1, t.2 - i)))

private theorem strip_zero (m : ℕ) :
    mono (base x) (m - digit m 0) = mono (base x) m := by
  have hd : digit m 0 = m % 256 := digit_zero _
  rw [mono_eq_prod _ (Nat.sub_le m (digit m 0))]
  unfold mono
  apply Finset.prod_congr rfl
  intro i _
  cases i with
  | zero => simp [base]
  | succ i =>
    rw [digit_succ,digit_succ,hd,show (m-m%256)/256 = m/256 by omega]

theorem coeff_val (i : ℕ) (p : Packed) :
    (val (sym x) p).coeff i = val (base x) (takePower i p) := by
  simp only [val,takePower,raw]
  induction p.terms with
  | nil => simp
  | cons a t ih =>
    rw [eval_cons,coeff_add,ih,mono_sym,← mul_assoc,← map_intCast (C : ℂ →+* ℂ[X]),← map_mul,
      coeff_C_mul_X_pow]
    by_cases h : digit a.2 0 = i
    · subst i
      simp [strip_zero]
    · simp [Nat.beq_eq,h,Ne.symm h]

def Approx (k : ℕ) (p : Packed) (a : Rat) : Prop :=
  p.ok = true → ∃ q : ℂ[X], a = aeval y (val (sym x) p + X^k*q)

variable {x y} {k : ℕ} {p q : Packed} {a b : Rat}

theorem exact_window (h : Gives (point x y) p a) : Approx x y k p a := by
  intro ho
  exact ⟨0, by rw [mul_zero,add_zero,val_point,h ho]⟩

theorem Approx.add (h : Approx x y k p a) (g : Approx x y k q b) :
    Approx x y k (Packed.plus p q) (a+b) := by
  intro ho
  obtain ⟨u,hu⟩ := h (Bool.and_eq_true_iff.mp ho).1
  obtain ⟨v,hv⟩ := g (Bool.and_eq_true_iff.mp ho).2
  refine ⟨u+v,?_⟩
  rw [hu,hv,← map_add]
  simp only [val,Packed.plus,eval_addP]
  ring_nf

theorem Approx.mul (h : Approx x y k p a) (g : Approx x y k q b) :
    Approx x y k (times p q) (a*b) := by
  intro ho
  simp only [times,Bool.and_eq_true] at ho
  obtain ⟨u,hu⟩ := h ho.1.1
  obtain ⟨v,hv⟩ := g ho.1.2
  refine ⟨u*val (sym x) q+val (sym x) p*v+X^k*u*v,?_⟩
  rw [hu,hv,← map_mul]
  simp only [val,times,eval_mulP _ _ _ ho.2]
  ring_nf

theorem Approx.trim (h : Approx x y k p a) : Approx x y k (clip k p) a := by
  intro ho
  obtain ⟨u,hu⟩ := h ho
  have ht : X^k ∣ val (sym x) p - val (sym x) (clip k p) := by
    simp only [val,clip]
    induction p.terms with
    | nil => simp
    | cons t l ih =>
      rw [eval_cons,List.filter_cons]
      split
      · rw [eval_cons,add_sub_add_left_eq_sub]
        exact ih
      next he =>
        rw [add_sub_assoc,mono_sym,← mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_right
          (pow_dvd_pow _ (Nat.le_of_not_gt (fun h => he (Nat.blt_eq.mpr h)))) _) ih
  obtain ⟨v,hv⟩ := ht
  exact ⟨v+u,by rw [hu,mul_add,← hv]; congr 1; ring⟩

theorem Approx.coeff (h : Approx x y k p 0) (hy : Transcendental ℂ y)
    (ho : p.ok = true) {i : ℕ} (hi : i < k) : val (base x) (takePower i p) = 0 := by
  obtain ⟨u,hu⟩ := h ho
  have hz := congrArg (fun P : ℂ[X] => P.coeff i)
    ((transcendental_iff_injective.mp hy) (hu.symm.trans (map_zero _).symm))
  simpa only [coeff_add,coeff_val,coeff_X_pow_mul',ite_eq_right (Nat.not_le.mpr hi),add_zero,
    coeff_zero] using hz

end

end QS.ClockCurve.Rational.Projection
