module

public import QS.Proofs.TransverseSeventhCheck
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two sets of inputs use the same normalized jets. Limit the
scaling hypothesis to the fourteen actual slots. Neither 1+t nor
1-t will be cancelled. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Seventh

open Cert PressurePlace PressurePlace.Face
open Signed hiding plus minus
open ParticularAlg.Fast.Branch.Signed.NRow

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def rawSlots (pair : Bool) (k r : LField) (C : ℕ → LField) :=
  let p := fun i => z.D^[i] z.p
  let t := fun i => z.D^[i] z.T
  if pair then slots k r z.X u.i (fun i => (p i + u.i*t i)*halfUnit)
      (fun i => (p i - u.i*t i)*halfUnit) C
  else slots k r z.X 0 p t C

def normalized (pair : Bool) (C : ℕ → LField) (P T : ℕ → u.R) :=
  let p := fun i => (P i).val
  let q := fun i => (T i).val
  if pair then isotropic (x z) u.i halfUnit C p q
  else cartesian (x z) u.t u.i halfUnit C p q

private theorem recover (a b : LField) :
    (a+u.i*b)*halfUnit+(a-u.i*b)*halfUnit = a ∧
    u.i*((a-u.i*b)*halfUnit-(a+u.i*b)*halfUnit) = b := by
  constructor
  · linear_combination a*two_half
  linear_combination -2*b*halfUnit*u.square + b*two_half

private def cut (p : ℕ → LField) (i : ℕ) := if i ≤ 6 then p i else 0

private theorem cut_eq (k l x j : LField) (p t C : ℕ → LField) :
    slots k l x j (cut p) (cut t) C = slots k l x j p t C := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
    16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | _ + 25 => rfl

private theorem scaled_six {a k X j U V : LField} {p t A B : ℕ → LField} (C : ℕ → LField)
    (hp : ∀ i ≤ 6, a^(i+1) * p i = U * A i) (ht : ∀ i ≤ 6, a^(i+1) * t i = V * B i) :
    Scaled a k U V (slots k k⁻¹ X j p t C) (slots 1 1 (X*a) j A B C) := by
  rw [← cut_eq k,← cut_eq 1]
  apply scaled_slots
  · intro i
    by_cases h : i ≤ 6 <;> simp [cut,h,hp]
  intro i
  by_cases h : i ≤ 6 <;> simp [cut,h,ht]

structure Jets (P T : ℕ → u.R) : Prop where
  pos : ∀ i ≤ 6, c z^(i+1)*(z.D^[i] z.p + u.i*z.D^[i] z.T) = (1+u.t)*(P i).val
  neg : ∀ i ≤ 6, c z^(i+1)*(z.D^[i] z.p - u.i*z.D^[i] z.T) = (1-u.t)*(T i).val

variable {u} {P T : ℕ → u.R}

theorem Jets.scaled (h : Jets u P T) (pair : Bool) (k : LField) (C : ℕ → LField) :
    Scaled (c z) k (plus pair u.t) (minus pair u.t)
      (rawSlots u pair k k⁻¹ C) (normalized u pair C P T) := by
  have hx : x z = z.X * c z := div_eq_mul_inv _ _
  cases pair
  · simp only [rawSlots,normalized,cartesian,Bool.false_eq_true,↓reduceIte,hx,plus,minus]
    refine scaled_six C (fun n hn => ?_) (fun n hn => ?_)
    · have he := congrArg (c z^(n+1) * ·) (recover u (z.D^[n] z.p) (z.D^[n] z.T)).1
      rw [mul_add,← mul_assoc,← mul_assoc (c z^(n+1)) (_-_),h.pos n hn,h.neg n hn,
        mul_assoc,mul_assoc (1-u.t)] at he
      rw [one_mul]
      exact he.symm
    have he := congrArg (c z^(n+1) * ·) (recover u (z.D^[n] z.p) (z.D^[n] z.T)).2
    rw [mul_left_comm,mul_sub,← mul_assoc (c z^(n+1)),← mul_assoc (c z^(n+1)) (_+_),
      h.pos n hn,h.neg n hn,mul_assoc (1+u.t),mul_assoc (1-u.t)] at he
    rw [one_mul]
    exact he.symm
  simp only [rawSlots,normalized,isotropic,↓reduceIte,hx,plus,minus]
  refine scaled_six C (fun n hn => ?_) (fun n hn => ?_)
  · rw [← mul_assoc,h.pos n hn,mul_assoc]
  rw [← mul_assoc,h.neg n hn,mul_assoc]

/-- The integral change of jets applies to the exceptional V difference as well, even with
arbitrary values in the profile slots. -/
theorem signed_eval (u : Signed z) (k r : LField) (C : ℕ → LField)
    {p : CPoly} (hs : checkSign p = true) (hc : bothCheck p = true) :
    eval (rawSlots u true k r C) (both p) = eval (rawSlots u false k r C) p := by
  let v := rawSlots u true k r C
  have hb (i : ℕ) :
      u.i*(v (12+i)+v (12+i)+ ((-1:ℤ):LField)*
        (v (5+i)+v (12+i))) = u.i*(v (12+i)-v (5+i)) := by
    rw [Int.cast_neg,Int.cast_one]
    ring
  rw [bothCheck,Bool.and_eq_true] at hc
  rw [both,Formula.eval_poly _ hc.2,val_substitute _ _ hc.1,
    signPoly_eval hs (fun i => (bothVar i).val v) (show ((bothVar 19).val v)^2 = -1 from u.square)]
  refine congrArg (fun w => eval w p) ?_
  funext i
  have e (n : ℕ) := recover u (z.D^[n] z.p) (z.D^[n] z.T)
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | 5 => exact (e 0).1
  | 6 => exact (e 1).1
  | 7 => exact (e 2).1
  | 8 => exact (e 3).1
  | 9 => exact (e 4).1
  | 10 => exact (e 5).1
  | 11 => exact (e 6).1
  | 12 => exact (hb 0).trans (e 0).2
  | 13 => exact (hb 1).trans (e 1).2
  | 14 => exact (hb 2).trans (e 2).2
  | 15 => exact (hb 3).trans (e 3).2
  | 16 => exact (hb 4).trans (e 4).2
  | 17 => exact (hb 5).trans (e 5).2
  | 18 => exact (hb 6).trans (e 6).2
  | 19 | 20 | 21 | 22 | 23 | 24 => norm_num [signedVar,zeroF,Formula.val,rawSlots,slots]
  | i+25 =>
    simp only [signedVar,bothVar,Formula.val,show ¬i+25 < 5 by omega,show ¬i+25 < 12 by omega,
      show ¬i+25 < 19 by omega,show ¬i+25 < 25 by omega,↓reduceIte]
    rfl

end
end QS.RankTransverse.V.Fast.Angle.Seventh
