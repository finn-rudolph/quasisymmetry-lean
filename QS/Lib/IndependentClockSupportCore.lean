module

public import QS.Lib.IndependentClockExclusionLossEnd
import Mathlib.Tactic.Ring

/-! Free jets at H = 0 and X = 1. Read the actual rows with j² = −1
and n n⁻¹ = 1. The integer multipliers 3, 24 and 12 are retained.
The quadratic variables allow a single first variation calculation
also at a doubled spin degree. -/

@[expose] public section

namespace QS.ClockExclusion.Support.Core

open Cert RowLift PressurePlace PressurePlace.Face Formula Edge

noncomputable section

variable {K : Type*} [CommRing K]

/-- G, P, W, L are T², TV, TA, V² where V and A are the first two spin jets. -/
def q (E U D G P W L : K) :=
  2*D + 6*E + G*(-4*U-2) + 8*W - 16*U*P - 4*P - 6*U + 8*L + 3

def c (E U D T V A : K) :=
  -6*A + 108*E*T + T^3*(-48*U-72) + T^2*(96*A-192*U*V-204*V) +
    T*(48*D+48*U^2-132*U+96*V^2+54) + V*(12*U-6)

def m (E r F U D G P W L : K) :=
  r*(18*E-18*G-72*P-18*U+9) + 108*E^2 + 1260*E*G +
  G^2*(-96*D+384*U^2-984*U-600) + G*(1488*W-3552*U*P-1056*P) +
  G*(420*D+432*U^2-1236*U+2256*L+594) - 36*W + 216*U*P + 60*P +
  36*U^2 + 12*U - 144*F - 3

def B := mul (x 0) (x 26)
def E := sum [x 27,prod [.c (-1),x 25],prod [.c (-1),B]]
def r := sum [.c 2,prod [.c (-4),x 25],prod [.c 2,x 27],
  prod [.c (-1),x 37],prod [.c (-3),B]]
def F := sum [x 28,prod [.c (-1),x 30],prod [x 0,x 29]]

open Harmonic (T U D V W)

def qForm := sum [prod [.c 2,D],prod [.c 6,E],
  prod [power T 2,sum [prod [.c (-4),U],.c (-2)]],prod [.c 8,T,W],
  prod [.c (-16),U,T,V],prod [.c (-4),T,V],prod [.c (-6),U],prod [.c 8,power V 2],.c 3]

def cForm := sum [prod [.c (-6),W],prod [.c 108,E,T],
  prod [power T 3,sum [prod [.c (-48),U],.c (-72)]],
  prod [power T 2,sum [prod [.c 96,W],prod [.c (-192),U,V],prod [.c (-204),V]]],
  prod [T,sum [prod [.c 48,D],prod [.c 48,power U 2],prod [.c (-132),U],
    prod [.c 96,power V 2],.c 54]],
  prod [V,sum [prod [.c 12,U],.c (-6)]]]

def mForm := sum [
  prod [r,sum [prod [.c 18,E],prod [.c (-18),power T 2],prod [.c (-72),T,V],
    prod [.c (-18),U],.c 9]],prod [.c 108,power E 2],prod [.c 1260,E,power T 2],
  prod [power T 4,sum [prod [.c (-96),D],prod [.c 384,power U 2],prod [.c (-984),U],.c (-600)]],
  prod [power T 3,sum [prod [.c 1488,W],prod [.c (-3552),U,V],prod [.c (-1056),V]]],
  prod [power T 2,sum [prod [.c 420,D],prod [.c 432,power U 2],prod [.c (-1236),U],
    prod [.c 2256,power V 2],.c 594]],
  prod [.c (-36),T,W],prod [.c 216,U,T,V],prod [.c 60,T,V],prod [.c 36,power U 2],
  prod [.c 12,U],prod [.c (-144),F],.c (-3)]

def fixed (i : ℕ) := if i = 4 then Harmonic.rate else Harmonic.model i
def inputs (y : ℕ → K) (i : ℕ) := (fixed i).val y
def scaled (f : Formula) := prod [.c (-1),power Harmonic.n 2,f]

def matchesFace (p : CPoly) (f : Formula) :=
  let g := substitute fixed 39 p
  let h := scaled f
  p.all (fun e => decide (e.2 < 256^39)) && g.safe && h.safe &&
    decide (Harmonic.normal g.poly = Harmonic.normal h.poly)

theorem check_q : matchesFace (Site.Fibre.face 2 jet_Q2_0) qForm = true := by decide +kernel
theorem check_c : matchesFace (Site.Fibre.face 3 jet_C_0) cForm = true := by decide +kernel
theorem check_m : matchesFace (Site.Fibre.face 2 jet_M_0) mForm = true := by decide +kernel

theorem read (y : ℕ → K) (hj : y 0^2 = -1) (hn : y 2*y 3 = 1)
    {p : CPoly} {f : Formula} (h : matchesFace p f = true) :
    eval (inputs y) p = -(y 2)^2 * f.val y := by
  simp only [matchesFace,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold inputs
  rw [← val_substitute y fixed h.1.1.1,← Formula.eval_poly _ h.1.1.2,
    ← Harmonic.normal_val y hj hn,h.2,Harmonic.normal_val y hj hn,Formula.eval_poly _ h.1.2]
  simp [scaled,prod,Formula.val,val_power,Harmonic.n]

theorem val_q (y : ℕ → K) :
    qForm.val y = q (E.val y) (y 5) (y 6) (y 12^2) (y 12*y 13) (y 12*y 14) (y 13^2) := by
  simp only [qForm,q,prod,sum,T,U,Harmonic.D,V,W,Formula.val,val_power]
  push_cast
  ring

theorem val_c (y : ℕ → K) :
    cForm.val y = c (E.val y) (y 5) (y 6) (y 12) (y 13) (y 14) := by
  simp only [cForm,c,prod,sum,T,U,Harmonic.D,V,W,Formula.val,val_power]
  push_cast
  ring

theorem val_m (y : ℕ → K) :
    mForm.val y = m (E.val y) (r.val y) (F.val y) (y 5) (y 6)
      (y 12^2) (y 12*y 13) (y 12*y 14) (y 13^2) := by
  simp only [mForm,m,prod,sum,T,U,Harmonic.D,V,W,Formula.val,val_power]
  push_cast
  ring

end
end QS.ClockExclusion.Support.Core
