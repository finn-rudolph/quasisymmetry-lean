module

public import QS.Proofs.AlgSignedLiftTerms
public import QS.Proofs.AlgFastBranchSigned
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Identify the input slots of the two evaluations on the actual
germs, retaining the profile changes and oscillator restrictions. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.NRow

open LaurentSeries Cert PressurePlace PressurePlace.Face

noncomputable section

/-- Slot 19 holds zero for the original particular row. The half-jet
coordinates use it for the sign. -/
def slots {A : Type} [CommRing A] (k l x j : A) (P T C : ℕ → A) : ℕ → A
  | 0 => k
  | 1 => l
  | 4 => x
  | 5 => P 0
  | 6 => P 1
  | 7 => P 2
  | 8 => P 3
  | 9 => P 4
  | 10 => P 5
  | 11 => P 6
  | 12 => T 0
  | 13 => T 1
  | 14 => T 2
  | 15 => T 3
  | 16 => T 4
  | 17 => T 5
  | 18 => T 6
  | 19 => j
  | 20 | 21 | 22 | 23 | 24 => 0
  | i => C i

theorem map_slots {A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (k l x j : A) (P T C : ℕ → A) :
    (fun i => f (slots k l x j P T C i)) =
      slots (f k) (f l) (f x) (f j) (fun i => f (P i)) (fun i => f (T i)) (fun i => f (C i)) := by
  funext i
  match i with
  | 20 | 21 | 22 | 23 | 24 => exact map_zero f
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
    18 | 19 | _+25 => rfl

theorem scaled_slots {c k x j U V : Germ} {P T A B : ℕ → Germ} (C : ℕ → Germ)
    (hp : ∀ i, c^(i+1) * P i = U * A i) (ht : ∀ i, c^(i+1) * T i = V * B i) :
    Scaled c k U V (slots k k⁻¹ x j P T C) (slots 1 1 (x*c) j A B C) := by
  intro i
  have hp' (n : ℕ) : c^(n+1)*P n = 1*1*U^1*V^0*A n := by simp [hp]
  have ht' (n : ℕ) : c^(n+1)*T n = 1*1*U^0*V^1*B n := by simp [ht]
  have hc (i : ℕ) (h : 25 ≤ i) : leftSlot i = 0 ∧ rightSlot i = 0 := by
    simp [leftSlot,rightSlot,show ¬i < 12 by omega,show ¬i < 19 by omega]
  match i with
  | i+25 =>
    rw [(hc _ (by omega)).1,(hc _ (by omega)).2]
    simp [slots,cost]
  | 5 => exact hp' 0
  | 6 => exact hp' 1
  | 7 => exact hp' 2
  | 8 => exact hp' 3
  | 9 => exact hp' 4
  | 10 => exact hp' 5
  | 11 => exact hp' 6
  | 12 => exact ht' 0
  | 13 => exact ht' 1
  | 14 => exact ht' 2
  | 15 => exact ht' 3
  | 16 => exact ht' 4
  | 17 => exact ht' 5
  | 18 => exact ht' 6
  | 0 | 1 | 2 | 3 | 4 | 19 | 20 | 21 | 22 | 23 | 24 =>
    simp [cost,slots,leftSlot,rightSlot,mul_comm]

variable {w : Polar}

def pJet (w : Polar) (i : ℕ) := (derivative ℂ)^[i] w.p
def tJet (w : Polar) (i : ℕ) := (derivative ℂ)^[i] w.T

def raw (w : Polar) (C : ℕ → Germ) :=
  slots w.k w.k⁻¹ w.X 0 (pJet w) (tJet w) C

def halfUnit := algebraMap ℂ Germ (2:ℂ)⁻¹

theorem two_half : 2*halfUnit = 1 := by
  rw [halfUnit,← map_ofNat (algebraMap ℂ Germ) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]

def half (u : Signed w) (C : ℕ → Germ) :=
  slots w.k w.k⁻¹ w.X u.J (fun i => (pJet w i + u.J*tJet w i)*halfUnit)
    (fun i => (pJet w i - u.J*tJet w i)*halfUnit) C

theorem recover (u : Signed w) (p t : Germ) :
    (p+u.J*t)*halfUnit+(p-u.J*t)*halfUnit = p ∧
    u.J*((p-u.J*t)*halfUnit-(p+u.J*t)*halfUnit) = t := by
  constructor
  · linear_combination p*two_half
  linear_combination -2*t*halfUnit*u.sign + t*two_half

theorem half_eval (u : Signed w) (C : ℕ → Germ) :
    eval (half u C) paired = eval (raw w C) exceptional := by
  have hb (i : ℕ) :
      u.J*(half u C (12+i)+half u C (12+i)+ ((-1:ℤ):Germ)*
        (half u C (5+i)+half u C (12+i))) =
        u.J*(half u C (12+i)-half u C (5+i)) := by rw [Int.cast_neg,Int.cast_one]; ring
  rw [change_jet _ (show (half u C 19)^2 = -1 from u.sign)]
  refine congrArg (fun z => eval z exceptional) ?_
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | 5 => exact (recover u (pJet w 0) (tJet w 0)).1
  | 6 => exact (recover u (pJet w 1) (tJet w 1)).1
  | 7 => exact (recover u (pJet w 2) (tJet w 2)).1
  | 8 => exact (recover u (pJet w 3) (tJet w 3)).1
  | 9 => exact (recover u (pJet w 4) (tJet w 4)).1
  | 10 => exact (recover u (pJet w 5) (tJet w 5)).1
  | 11 => exact (recover u (pJet w 6) (tJet w 6)).1
  | 12 => exact (hb 0).trans (recover u (pJet w 0) (tJet w 0)).2
  | 13 => exact (hb 1).trans (recover u (pJet w 1) (tJet w 1)).2
  | 14 => exact (hb 2).trans (recover u (pJet w 2) (tJet w 2)).2
  | 15 => exact (hb 3).trans (recover u (pJet w 3) (tJet w 3)).2
  | 16 => exact (hb 4).trans (recover u (pJet w 4) (tJet w 4)).2
  | 17 => exact (hb 5).trans (recover u (pJet w 5) (tJet w 5)).2
  | 18 => exact (hb 6).trans (recover u (pJet w 6) (tJet w 6)).2
  | 19 | 20 | 21 | 22 | 23 | 24 => norm_num [signedVar,zeroF,Formula.val,raw,slots]
  | i+25 =>
    simp only [signedVar,bothVar,Formula.val,show ¬i+25 < 5 by omega,show ¬i+25 < 12 by omega,
      show ¬i+25 < 19 by omega,show ¬i+25 < 25 by omega,↓reduceIte]
    rfl

end

end QS.ParticularAlg.Fast.Branch.Signed.NRow
