module

public import QS.Lib.IndependentClockExclusionDescent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharP.IntermediateField

/-! The leading system at high spin. Subtract ell times the original comparison from its
derivative to eliminate xh. The new two columns have weights 1 and 5. Differentiating once
more gives the homogeneous version of the first minor, up to scale. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

def qK : ℕ → ℂ
  | 0 => 1688
  | 1 => -3529
  | 2 => 3548
  | 3 => -1680
  | _ => 480

def qB : ℕ → ℂ
  | 0 => -83472
  | 1 => 218488
  | 2 => -250640
  | 3 => 168880
  | 4 => -63360
  | _ => 13440

def qR : ℕ → ℂ
  | 0 => -1915474
  | 1 => 7472185
  | 2 => -13180159
  | 3 => 13647230
  | 4 => -9167250
  | 5 => 4019780
  | 6 => -1095600
  | _ => 151200

def qQuot : ℕ → ℂ
  | 0 => -514339
  | 1 => 1658330
  | 2 => -2337290
  | 3 => 1828580
  | 4 => -793200
  | _ => 151200

def A (p h : Ser) := 40*p - 56*h
def B (p h : Ser) := binary 5 qB p h
def DK (p h : Ser) := 4*ell p h*K p h + 2*F p h*binary 3 (down qK) p h
def DA (p h : Ser) := 40*P p h - 56*H p h
def DB (p h : Ser) := 5*ell p h*B p h + 2*F p h*binary 4 (down qB) p h
def C (p h : Ser) := DA p h + A p h*a p h
def D (p h : Ser) := DB p h + B p h*b h
def R (p h : Ser) := binary 7 qR p h
def L (p h : Ser) := -189813*p + 141882*h

theorem K_eq (p h : Ser) : binary 4 qK p h = K p h := by
  norm_num [binary,Finset.sum_range_succ,qK,K]
  simp only [← HahnSeries.C_mul_eq_smul,map_ofNat]
  ring

theorem A_eq (p h : Ser) : -10*a p h-13*(2*h)+10*ell p h = A p h := by
  unfold a A ell
  ring

theorem B_eq (p h : Ser) :
    2*(DK p h+K p h*b h)-2*ell p h*K p h = B p h := by
  norm_num [DK,B,binary,Finset.sum_range_succ,down,qK,qB,K,F,b,ell]
  simp only [← HahnSeries.C_mul_eq_smul,map_ofNat]
  ring

theorem minor (p h : Ser) :
    A p h*D p h-C p h*B p h = 64*R p h := by
  norm_num [A,B,C,D,R,DA,DB,binary,Finset.sum_range_succ,down,qR,qB,F,P,H,a,b,ell]
  simp only [← HahnSeries.C_mul_eq_smul,map_ofNat]
  ring

theorem remainder (p h : Ser) :
    R p h - F p h*binary 5 qQuot p h = L p h*h^6 := by
  norm_num [R,L,F,binary,Finset.sum_range_succ,qR,qQuot]
  simp only [← HahnSeries.C_mul_eq_smul,map_ofNat]
  ring

variable {w : Window}

theorem Good.Ks (h : w.Good) : w.Symbol 4 (K w.u.p w.u.h) (DK w.u.p w.u.h) := by
  have hh := h.binary 3 qK
  unfold Partial at hh
  rw [K_eq] at hh
  convert hh using 1
  unfold DK
  push_cast
  ring

theorem Good.As (h : w.Good) : w.Symbol 1 (A w.u.p w.u.h) (DA w.u.p w.u.h) :=
  (h.pSymbol.num 40).sub (h.hSymbol.num 56)

theorem Good.Bs (h : w.Good) : w.Symbol 5 (B w.u.p w.u.h) (DB w.u.p w.u.h) := by
  have hh := h.binary 4 qB
  unfold Partial at hh
  convert hh using 1
  · rfl
  unfold DB B
  push_cast
  ring

end
end QS.ClockExclusion.Window
