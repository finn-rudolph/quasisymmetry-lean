module

public import QS.Lib.ClockEndBalancePlug
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Leading rows between two rational growth rates

A slot with weights i,j is multiplied by a^i b^j where a,b both
tend to zero. Only terms simultaneously attaining the two bounds
survive. We also allow one parameter to be a unit by taking all
weights of that parameter equal to zero.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Cone

open ActiveClock Cert Slice Slice.Lift Cap

noncomputable section

structure Weights where
  g : ℕ → ℤ
  h : ℕ → ℤ

variable {u : Curve} {w : EndPlace u}

structure Scales (w : EndPlace u) where
  a : Ser
  b : Ser
  na : a ≠ 0
  nb : b ≠ 0
  sa : w.small a
  sb : w.small b

def norm (l : Scales w) (d e : ℤ) (x : Ser) := x*l.a^d*l.b^e
def vars (l : Scales w) (r : Weights) (y : ℕ → Ser) (i : ℕ) := norm l (r.g i) (r.h i) (y i)

def guard (r : Weights) (d e : ℤ) (z : ℤ × ℕ) :=
  bound r.g d z && decide (total r.h z.2 39 ≤ e)

def top (p : ℕ → Form) (r : Weights) (d e : ℤ) : CPoly → Form
  | [] => .plus (.num 1) (.num (-1))
  | z :: q =>
    if total r.g z.2 39 = d ∧ total r.h z.2 39 = e then
      .plus (.times (.num z.1) (Cap.mon p z.2 39)) (top p r d e q)
    else top p r d e q

variable {l : Scales w} {r : Weights} {p : ℕ → Form} {X : ℕ → ℂ}
  {y : ℕ → Ser} {d e i j : ℤ} {q : CPoly} {x : Ser} {t : ℂ}

theorem norm_product (l : Scales w) (d e i j : ℤ) (x z : Ser) :
    norm l (d+i) (e+j) (x*z) = norm l d e x*norm l i j z := by
  rw [norm,norm,norm,zpow_add₀ l.na,zpow_add₀ l.nb]
  ring

theorem norm_pow (l : Scales w) (d e : ℤ) (x : Ser) (m : ℕ) :
    norm l (m*d) (m*e) (x^m) = norm l d e x ^ m := by
  induction m with
  | zero => simp [norm]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,pow_succ,norm_product,ih,pow_succ]

theorem norm_mono (l : Scales w) (r : Weights) (y : ℕ → Ser) {m : ℕ} (h : m < 256^39) :
    norm l (total r.g m 39) (total r.h m 39) (mono y m) = mono (vars l r y) m := by
  rw [mono_short y h,mono_short _ h]
  generalize (39:ℕ) = n
  induction n with
  | zero => simp [total,norm]
  | succ n ih =>
    rw [total,total,Finset.prod_range_succ,Finset.prod_range_succ,norm_product,norm_pow,ih]
    rfl

theorem drop (h : AtValue w (norm l i j x) t) (h₁ : i ≤ d) (h₂ : j ≤ e)
    (h₃ : ¬(i = d ∧ j = e)) : AtValue w (norm l d e x) 0 := by
  have he : norm l d e x =
      l.a^(d-i).toNat*l.b^(e-j).toNat*norm l i j x := by
    rw [← zpow_natCast,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h₁),
      Int.toNat_of_nonneg (sub_nonneg.mpr h₂),zpow_sub₀ l.na,zpow_sub₀ l.nb,norm,norm]
    have ha := l.na
    have hb := l.nb
    field_simp
  have hs : w.small (l.a^(d-i).toNat*l.b^(e-j).toNat) := by
    rcases h₁.eq_or_lt with rfl | hi
    · have hj : j < e := by omega
      simp only [sub_self,Int.toNat_zero,pow_zero,one_mul]
      simpa only [mul_zero] using! Higher.pow l.sb w.law (show 0 < (e-j).toNat by omega)
    have ht : w.small (l.a^(d-i).toNat) := by
      simpa only [mul_zero] using! Higher.pow l.sa w.law (show 0 < (d-i).toNat by omega)
    exact ht.mul (w.reg.pow_mem l.sb.regular _)
  rw [AtValue,map_zero,sub_zero,he]
  exact hs.mul h.regular

def Slots (l : Scales w) (r : Weights) (X : ℕ → ℂ) (p : ℕ → Form) (y : ℕ → Ser) :=
  ∀ i < 39, AtValue w (vars l r y i) ((p i).val X)

namespace Slots

variable (h : Slots l r X p y)
include h

theorem mono_at {m : ℕ} (hm : m < 256^39) :
    AtValue w (mono (vars l r y) m) ((Cap.mon p m 39).val X) := by
  have h' : Cap.Slots w (fun _ => 0) X p (vars l r y) := by
    intro i hi
    simp only [scaled,scale,neg_zero,zpow_zero,mul_one]
    exact h i hi
  have he : scaled u (fun _ => 0) (vars l r y) = vars l r y := by
    funext i
    simp only [scaled,scale,neg_zero,zpow_zero,mul_one]
  simpa only [he] using h'.mono_at hm

theorem row (hg : q.all (Cone.guard r d e) = true) :
    AtValue w (norm l d e (eval y q)) ((top p r d e q).val X) := by
  induction q with
  | nil =>
    rw [eval_nil,norm,zero_mul,zero_mul,top,Form.val,Form.val,Form.val,Int.cast_one,Int.cast_neg,Int.cast_one,add_neg_cancel]
    simpa only [map_zero] using AtValue.fixed w 0
  | cons a q ih =>
    obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp hb
    have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    have hh := (AtValue.fixed w (a.1:ℂ)).mul (h.mono_at hm')
    rw [map_intCast,← norm_mono l r y hm',norm,← mul_assoc,← mul_assoc,← norm] at hh
    rw [eval_cons,norm,add_mul,add_mul,← norm,← norm,top]
    split
    · rename_i ha'
      rw [ha'.1,ha'.2] at hh
      exact hh.add (ih hg)
    · rename_i ha'
      have hz := drop hh (of_decide_eq_true hd) (of_decide_eq_true he) ha'
      simpa only [zero_add] using hz.add (ih hg)

end Slots

def check (p : ℕ → Form) (r : Weights) (d e : ℤ) (q : CPoly) (factor : ℤ)
    (rules : List Packed.Rule) (goal : Form) :=
  q.all (Cone.guard r d e) &&
    Packed.check ((Packed.times (Packed.const factor) (asPacked (top p r d e q))).rewriteAll rules)
      (asPacked goal)

theorem Slots.checked (h : Slots l r X p y)
    {factor : ℤ} {rules : List Packed.Rule} {goal : Form}
    (hc : check p r d e q factor rules goal = true) (hr : ∀ r ∈ rules, r.Holds X)
    (he : eval y q = 0) : goal.val X = 0 := by
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp hc
  have hh := ((Packed.num X factor).mul (embed X (top p r d e q))).rewriteAll hr
  have heq := hh.checked (embed X goal) hc
  have hz := h.row hb
  rw [he,norm,zero_mul,zero_mul,AtValue,zero_sub,← map_neg] at hz
  rw [neg_eq_zero.mp (Place.small.const_zero hz),mul_zero] at heq
  exact heq.symm

end

end QS.ClockCurve.Curve.Cone
