module

public import QS.Proofs.TransverseSeventhCheck
import Mathlib.Tactic.Ring

/-! Read the *actual* corrected V row without generating a second table of
coefficients. The simp rules move the multiplier 360 through sums and to
the leading coefficient of each monomial. The resulting integer formula
is checked by the same carry guards as the signed jet substitution. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Seventh

open Cert PressurePlace PressurePlace.Face PressurePlace.Formula
open ParticularAlg.Fast.Branch.Signed.NRow

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F]

/-- Slots 25, 28 and 29 have the scale of the projected pressure row. The full comparison also
includes the V parameters removed by projection. -/
def params (z : Jet F) : ℕ → F
  | 2 | 3 => 1
  | 25 => algebraMap ℝ F z.c.e / 4
  | 26 => algebraMap ℝ F z.c.j
  | 27 => algebraMap ℝ F z.c.I
  | 28 => algebraMap ℝ F (z.c.higher 2 2) / 3
  | 29 => algebraMap ℝ F (z.c.higher 1 3) - algebraMap ℝ F z.c.e * algebraMap ℝ F z.c.j / 4
  | 30 => algebraMap ℝ F z.c.P
  | 31 => algebraMap ℝ F z.c.P₁
  | 32 => algebraMap ℝ F z.c.A₁
  | 33 => algebraMap ℝ F (z.c.higher 0 4)
  | 34 => algebraMap ℝ F (z.c.higher 0 5)
  | 35 => algebraMap ℝ F (z.c.higher 1 4)
  | 36 => algebraMap ℝ F (z.c.higher 2 3)
  | 37 => algebraMap ℝ F (z.c.higher 4 0)
  | 38 => algebraMap ℝ F (z.c.higher 1 3)
  | _ => 0

def input (z : Jet F) :=
  slots z.K z.r z.X 0 (fun i => z.D^[i] z.p) (fun i => z.D^[i] z.T) (params z)

def Checked (z : Jet F) (v : F) :=
  ∃ p : CPoly, lowerWeights p = true ∧ eval (input z) p = v

namespace Read

variable (z : Jet F)

def scaled (_ : Jet F) (a : F) := 360 * a
def atom (_ : Jet F) (a : F) := a
def value (q : Formula) := q.val (input z)

omit [Algebra ℝ F] in
theorem plus (a b : F) : scaled z (a+b) = scaled z a + scaled z b := mul_add _ _ _
omit [Algebra ℝ F] in
theorem times (a b : F) : scaled z (a*b) = scaled z a * atom z b := (mul_assoc _ _ _).symm
theorem rest (a : F) : scaled z a = value z (c 360) * atom z a := by
  simp [scaled,value,Formula.val,atom]

theorem number (n : ℕ) [n.AtLeastTwo] :
    atom z ofNat(n) = value z (c n) := by
  simp only [atom,value,Formula.val,Int.cast_natCast]
  rfl

theorem one : atom z 1 = value z (c 1) := by simp [atom,value,Formula.val]
theorem negative (a : F) : atom z (-a) = value z (c (-1)) * atom z a := by
  simp [atom,value,Formula.val]

omit [Algebra ℝ F] in
theorem exponent (a : F) (n : ℕ) : atom z (a^n) = (atom z a)^n := rfl
theorem join (a b : Formula) : value z a + value z b = value z (.add a b) := rfl
theorem prod (a b : Formula) : value z a * value z b = value z (.mul a b) := rfl
theorem exp (a : Formula) (n : ℕ) : value z a ^ n = value z (power a n) :=
  (val_power _ _ _).symm

theorem fields :
    atom z z.K = value z (x 0) ∧ atom z z.r = value z (x 1) ∧
    atom z z.X = value z (x 4) ∧ atom z z.p = value z (x 5) ∧
    atom z (z.D z.p) = value z (x 6) ∧
    atom z (z.D (z.D z.p)) = value z (x 7) ∧
    atom z (z.D (z.D (z.D z.p))) = value z (x 8) ∧
    atom z (z.D (z.D (z.D (z.D z.p)))) = value z (x 9) ∧
    atom z (z.D (z.D (z.D (z.D (z.D z.p))))) = value z (x 10) ∧
    atom z (z.D (z.D (z.D (z.D (z.D (z.D z.p)))))) = value z (x 11) ∧
    atom z z.T = value z (x 12) ∧
    atom z (z.D z.T) = value z (x 13) ∧
    atom z (z.D (z.D z.T)) = value z (x 14) ∧
    atom z (z.D (z.D (z.D z.T))) = value z (x 15) ∧
    atom z (z.D (z.D (z.D (z.D z.T)))) = value z (x 16) ∧
    atom z (z.D (z.D (z.D (z.D (z.D z.T))))) = value z (x 17) ∧
    atom z (z.D (z.D (z.D (z.D (z.D (z.D z.T)))))) = value z (x 18) := by
  repeat' constructor

theorem profiles :
    atom z (algebraMap ℝ F z.c.j) = value z (x 26) ∧
    atom z (algebraMap ℝ F z.c.I) = value z (x 27) ∧
    atom z (algebraMap ℝ F z.c.P) = value z (x 30) ∧
    atom z (algebraMap ℝ F z.c.P₁) = value z (x 31) ∧
    atom z (algebraMap ℝ F z.c.A₁) = value z (x 32) ∧
    atom z (algebraMap ℝ F (z.c.higher 0 4)) = value z (x 33) ∧
    atom z (algebraMap ℝ F (z.c.higher 0 5)) = value z (x 34) ∧
    atom z (algebraMap ℝ F (z.c.higher 1 4)) = value z (x 35) ∧
    atom z (algebraMap ℝ F (z.c.higher 2 3)) = value z (x 36) ∧
    atom z (algebraMap ℝ F (z.c.higher 4 0)) = value z (x 37) ∧
    atom z (algebraMap ℝ F (z.c.higher 1 3)) = value z (x 38) := by
  repeat' constructor

theorem finish (q : Formula) (h : (q.safe && lowerWeights q.poly) = true) :
    Checked z (value z q) := by
  rw [Bool.and_eq_true] at h
  exact ⟨q.poly,h.2,Formula.eval_poly _ h.1⟩

variable [CharZero F]

theorem remaining :
    atom z (algebraMap ℝ F z.c.e) = value z (.mul (c 4) (x 25)) ∧
    atom z (algebraMap ℝ F (z.c.higher 2 2)) = value z (.mul (c 3) (x 28)) := by
  constructor <;> simp only [atom,value,Formula.val,input,slots,params] <;> push_cast <;> ring

theorem fraction (a : F) (n : ℕ) [n.AtLeastTwo] (h : 360 % n = 0) :
    scaled z (a / ofNat(n)) = value z (c (360/n : ℕ)) * atom z a := by
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by have : 2 ≤ n := Nat.AtLeastTwo.prop; omega)
  have he : (((360/n : ℕ) : F) * n) = 360 := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    norm_num
  simp only [scaled,atom,value,Formula.val,Int.cast_natCast]
  change 360*(a / (n:F)) = _
  rw [← mul_div_assoc,div_eq_iff hn]
  linear_combination -a * he

set_option maxRecDepth 8192 in
-- Read all four profile degrees, then check both signed bands on their sum.
set_option maxHeartbeats 12000000 in
theorem corrected : Checked z (360 * z.N) := by
  change Checked z (scaled z z.N)
  simp only [Jet.N]
  simp (disch := decide) only [↓plus,↓times,↓fraction,rest,one,number,negative,exponent,
    fields,profiles,remaining,join,prod,exp]
  apply finish
  decide +kernel

end Read

end
end QS.RankTransverse.V.Fast.Angle.Seventh
