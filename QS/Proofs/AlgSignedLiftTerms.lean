module

public import QS.Proofs.AlgSignedLiftScale
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Cancel the one norm factor, in the germ field only. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.NRow

open Cert

noncomputable section

structure ChartFactors (c k l y t : Germ) : Prop where
  ne : c ≠ 0
  inv : (k⁻¹)^2 = l
  norm : c^2 = l*y*(1-t^2)
  curvature : (c*k)^2 = y*(1-t^2)

def plus (pair : Bool) (t : Germ) := if pair then 1+t else 1
def minus (pair : Bool) (t : Germ) := if pair then 1-t else 1

variable {c k l y t : Germ} {pair : Bool} {z a : ℕ → Germ}

private theorem twoPow (x : Germ) {n : ℕ} (h : n % 2 = 0) : x^n = (x^2)^(n/2) := by
  rw [← pow_mul,show 2*(n/2) = n by omega]

private theorem takeOne (x : Germ) {n : ℕ} (h : 0 < n) :
    x^n = x*x^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel h]

private theorem scale_eq (h : ChartFactors c k l y t) (m : ℕ)
    (h₀ : digit m 0 % 2 = 0) (h₁ : digit m 1 % 2 = 0)
    (hb : if pair then (digit m 0 = 0 ∧ 0 < plusCount m) ∧ 0 < minusCount m
      else 0 < digit m 0 ∨ degree m ≤ 5) :
    c^2 * scale pair c l y t m = l*y*c^(7-degree m) *
      ((c*k)^digit m 0 * (k⁻¹)^digit m 1 * (plus pair t)^plusCount m *
        (minus pair t)^minusCount m) := by
  rw [twoPow _ h₁,h.inv]
  cases pair
  · simp only [Bool.false_eq_true,↓reduceIte,scale,plus,minus,one_pow,mul_one] at hb ⊢
    split
    · rename_i hp
      rw [twoPow _ h₀,h.curvature,
        takeOne (y*(1-t^2)) (show 0 < digit m 0/2 by omega),h.norm]
      ring
    · rw [show digit m 0 = 0 by omega,pow_zero,show 7-degree m = 2+(5-degree m) by omega,pow_add]
      ring
  · simp only [↓reduceIte,scale,plus,minus] at hb ⊢
    rw [hb.1.1,pow_zero,takeOne (1+t) hb.1.2,takeOne (1-t) hb.2,h.norm]
    ring

private theorem scale_mono (h : ChartFactors c k l y t)
    (ha : Scaled c k (plus pair t) (minus pair t) z a) (m : ℕ)
    (h₀ : digit m 0 % 2 = 0) (h₁ : digit m 1 % 2 = 0) (hd : degree m ≤ 7)
    (hb : if pair then (digit m 0 = 0 ∧ 0 < plusCount m) ∧ 0 < minusCount m
      else 0 < digit m 0 ∨ degree m ≤ 5) :
    scale pair c l y t m * mono a m = l*y*c^5 * mono z m := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.ne)
  rw [← mul_assoc,scale_eq h m h₀ h₁ hb,mul_assoc,← ha.monomial]
  rw [mul_assoc (l*y),← mul_assoc (c^(7-degree m)),← pow_add,Nat.sub_add_cancel hd]
  ring

theorem scaled_sum (h : ChartFactors c k l y t)
    (ha : Scaled c k (plus pair t) (minus pair t) z a)
    {p : CPoly} (hp : fits pair p = true) :
    sum pair c l y t a p = l*y*c^5 * eval z p := by
  induction p with
  | nil => simp [sum]
  | cons e p ih =>
    rw [fits,List.all_cons,Bool.and_eq_true] at hp
    have hh := hp.1
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hh
    have hb : if pair then (digit e.2 0 = 0 ∧ 0 < plusCount e.2) ∧ 0 < minusCount e.2
        else 0 < digit e.2 0 ∨ degree e.2 ≤ 5 := by
      cases pair <;> simpa only [Bool.cond_true,Bool.cond_false,Bool.and_eq_true,
        Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq,Bool.false_eq_true,↓reduceIte] using hh.2
    have he := scale_mono h ha _ hh.1.1.1 hh.1.1.2 hh.1.2 hb
    change (e.1 : Germ) * (scale pair c l y t e.2 * mono a e.2) + sum pair c l y t a p = _
    rw [he,ih hp.2,eval_cons,mul_add,mul_left_comm]

end

end QS.ParticularAlg.Fast.Branch.Signed.NRow
