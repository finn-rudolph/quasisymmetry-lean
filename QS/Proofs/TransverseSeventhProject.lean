module

public import QS.Proofs.TransverseSeventhJets
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Recover the value of the ordinary and paired sections at c = ℓ = 0.
The projected polynomial is in the original jets, with the exponent
of curvature halved. This avoids choosing a square root of K. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Seventh

open Cert PressurePlace PressurePlace.Face
open Signed hiding plus minus
open ParticularAlg.Fast.Branch.Signed.NRow

noncomputable section

def restrict (C : ℕ → LField) : ℕ → LField
  | 2 | 3 => 1
  | 25 => C 25
  | 28 => C 28
  | 29 => C 29
  | _ => 0

private theorem pilot_slots (pair : Bool) (k q X j : LField) (P T C : ℕ → LField)
    (hj : pair = false → j = 0) :
    (fun i => (pilot pair i).val (slots k q X j P T C)) = slots 1 1 X j P T (restrict C) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => simp [pilot,Formula.val,slots,restrict]
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
    25 | 28 | 29 => rfl
  | 19 =>
    cases pair
    · simp [pilot,Formula.val,slots,zeroF,hj rfl]
    rfl
  | 20 | 21 | 22 | 23 | 24 | 26 | 27 => simp [pilot,Formula.val,slots,restrict,zeroF]
  | n+30 => simp [pilot,Formula.val,slots,restrict,zeroF,show ¬n+30 < 19 by omega]

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def factor (z : Jet LField) := l z * y z * c z^5

private theorem project_val (pair : Bool) (C : ℕ → LField) {m : ℕ} (hm : m < 256^48) :
    (project pair m).val (rawSlots u pair z.K z.r C) = z.K^(digit m 0/2) *
      mono (rawSlots u pair 1 1 (restrict C)) m := by
  rw [project,Formula.val,val_power,Formula.val,val_substituteM]
  have h : (fun i => (pilot pair i).val (rawSlots u pair z.K z.r C)) =
      rawSlots u pair 1 1 (restrict C) := by
    cases pair <;> simp only [rawSlots,Bool.false_eq_true,↓reduceIte] <;> apply pilot_slots <;> simp
  rw [← h,RowLift.mono_eq_prod_lt _ hm]
  have he : rawSlots u pair z.K z.r C 0 = z.K := by cases pair <;> rfl
  rw [he]

theorem norm_eq (hk : z.K*z.r = 1) (hc : z.K*c z^2 = y z*(1-u.t^2)) :
    c z^2 = l z*y z*(1-u.t^2) := by
  rw [mul_assoc,← hc,l,inv_mul_cancel_left₀ (left_ne_zero_of_mul_eq_one hk)]

private def shape (pair : Bool) (m : ℕ) : Prop :=
  digit m 0 % 2 = 0 ∧ digit m 1 % 2 = 0 ∧ degree m ≤ 7 ∧
  if pair then (digit m 0 = 0 ∧ 0 < plusCount m) ∧ 0 < minusCount m
  else 0 < digit m 0 ∨ degree m ≤ 5

private theorem split_shape {pair : Bool} {e : ℤ × ℕ} {p : CPoly}
    (h : fits pair (e::p) = true) : shape pair e.2 ∧ fits pair p = true := by
  rw [fits,List.all_cons,Bool.and_eq_true] at h
  refine ⟨?_,h.2⟩
  cases pair <;> simpa only [shape,and_assoc,Bool.cond_true,Bool.cond_false,Bool.and_eq_true,
    Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq,Bool.false_eq_true,↓reduceIte] using h.1

private theorem off_top {pair : Bool} {m : ℕ} (h : shape pair m) (ht : top pair m ≠ true) :
    scale pair 0 0 (y z) u.t m = 0 := by
  obtain ⟨_,he,hd,hb⟩ := h
  by_cases hi : digit m 1 = 0
  · have hw : 7 - degree m ≠ 0 := by
      intro hw
      have h7 : degree m = 7 := by omega
      apply ht
      simp only [top,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq]
      refine ⟨⟨h7,hi⟩,?_⟩
      cases pair
      · right
        simp only [Bool.false_eq_true,↓reduceIte] at hb
        omega
      exact Or.inl rfl
    simp [scale,zero_pow hw]
  have h₁ : digit m 1 / 2 ≠ 0 := by omega
  rw [scale,zero_pow h₁,zero_mul]

private theorem takeOne (v : LField) {n : ℕ} (h : 0 < n) :
    v^n = v*v^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel h]

private theorem multiplier (hc : z.K*c z^2 = y z*(1-u.t^2))
    (hl : c z^2 = l z*y z*(1-u.t^2))
    {pair : Bool} {m : ℕ} (h : shape pair m) (ht : top pair m = true) :
    c z^2 * scale pair 0 0 (y z) u.t m =
      l z*y z*z.K^(digit m 0/2) *
        (c z^digit m 0 * (plus pair u.t)^plusCount m * (minus pair u.t)^minusCount m) := by
  obtain ⟨he,_,_,hb⟩ := h
  simp only [top,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq] at ht
  cases pair
  · have hp : 0 < digit m 0 := ht.2.resolve_left (by decide)
    have hpow : c z^digit m 0 = (c z^2)^(digit m 0/2) := by
      rw [← pow_mul,show 2*(digit m 0/2) = digit m 0 by omega]
    simp only [scale,ht.1.1,ht.1.2,Nat.sub_self,Nat.zero_div,pow_zero,one_mul,
      Bool.false_eq_true,↓reduceIte,hp,plus,minus,one_pow,mul_one]
    rw [hpow,mul_assoc (l z*y z),← mul_pow,hc,
      takeOne (y z*(1-u.t^2)) (show 0 < digit m 0/2 by omega),hl]
    ring
  simp only [↓reduceIte] at hb
  simp only [scale,ht.1.1,ht.1.2,Nat.sub_self,Nat.zero_div,pow_zero,one_mul,
    ↓reduceIte,hb.1.1,plus,minus,mul_one]
  rw [takeOne (1+u.t) hb.1.2,takeOne (1-u.t) hb.2,hl]
  ring

variable {u} {P T : ℕ → u.R}

private theorem Jets.top_term (h : Jets u P T) (hc : z.K*c z^2 = y z*(1-u.t^2))
    (hl : c z^2 = l z*y z*(1-u.t^2)) (C : ℕ → LField)
    {pair : Bool} {m : ℕ} (hf : shape pair m) (ht : top pair m = true) (hm : m < 256^48) :
    scale pair 0 0 (y z) u.t m * mono (normalized u pair (restrict C) P T) m =
      factor z * (project pair m).val (rawSlots u pair z.K z.r C) := by
  have hs := (h.scaled pair 1 (restrict C)).monomial m
  have hd : degree m = 7 := by
    simp only [top,Bool.and_eq_true,Nat.beq_eq] at ht
    exact ht.1.1
  simp only [inv_one,mul_one,one_pow,hd] at hs
  apply mul_left_cancel₀ (pow_ne_zero 2 (show c z ≠ 0 from inv_ne_zero u.pn))
  rw [← mul_assoc,multiplier u hc hl hf ht,mul_assoc,← hs,project_val u pair C hm,factor]
  ring

theorem Jets.project_sum (h : Jets u P T) (hc : z.K*c z^2 = y z*(1-u.t^2))
    (hl : c z^2 = l z*y z*(1-u.t^2)) (C : ℕ → LField) {pair : Bool} {p : CPoly}
    (hf : fits pair p = true) (hs : supported pair p = true) :
    sum pair 0 0 (y z) u.t (normalized u pair (restrict C) P T) p =
      factor z * eval (rawSlots u pair z.K z.r C) (image pair p) := by
  rw [image,eval_sumAll]
  induction p with
  | nil => simp [sum]
  | cons e p ih =>
    obtain ⟨he,hf⟩ := split_shape hf
    rw [supported,List.all_cons,Bool.and_eq_true] at hs
    specialize ih hf hs.2
    change (e.1:LField) * (scale pair 0 0 (y z) u.t e.2 *
      mono (normalized u pair (restrict C) P T) e.2) + sum pair _ _ _ _ _ p = _
    rw [List.filter_cons,ih]
    by_cases ht : top pair e.2 = true
    · have ha := hs.1
      simp only [ht,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.blt_eq] at ha
      rw [ite_eq_left ht,List.map_cons,sumEval_cons,eval_shiftP _ _ _ _ (by
        intro t _ i
        rw [digit_zero_left,zero_add]
        exact digit_lt _ _),mono_zero,mul_one,Formula.eval_poly _ ha.2,
        h.top_term hc hl C he ht ha.1,mul_add,mul_left_comm]
    rw [ite_eq_right ht,off_top u he ht,zero_mul,mul_zero,zero_add]

end
end QS.RankTransverse.V.Fast.Angle.Seventh
