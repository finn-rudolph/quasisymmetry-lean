module

public import QS.Lib.IndependentClockSupportApplication

/-! Direct terms after paying each oscillator pole. Checks use the
original rows and both signs of j. Slots 23 and 24 stay arbitrary. -/

@[expose] public section

namespace QS.ClockExclusion.Column.Direct

open Cert RowLift PressurePlace PressurePlace.Face Formula Edge
open Harmonic (n j rate first second third part)
noncomputable section

def R := x 4
def T := x 12
def g := power T 2
def A := x 19
def P := x 21
def b := x 25
def B := x 26
def E := x 27
def F := x 28
def W := x 35
def r := x 37

/-- At the origin only the growing polarization survives. The last
three profiles are expressed through E, r and F, keeping j b₁₁ and n I₂. -/
def model (ρ : Formula) : ℕ → Formula
  | 0 | 1 => .c 1
  | 4 => rate
  | 5 => prod [rate,sum [.c 1,prod [.c (-1),ρ]]]
  | 6 | 7 => zeroF
  | 13 => prod [.c (-1),rate,ρ,T]
  | 14 => prod [power rate 2,power ρ 2,T]
  | 15 => prod [.c (-1),power rate 3,power ρ 3,T]
  | 19 => prod [rate,A]
  | 20 => prod [.c (-1),n,A]
  | 21 => prod [rate,n,P]
  | 22 => prod [.c (-1),power n 2,P]
  | 26 => prod [.c (-1),j,B]
  | 27 => sum [b,B,E]
  | 28 => sum [x 30,F,prod [.c (-1),x 29]]
  | 29 => prod [.c (-1),j,x 29]
  | 35 => prod [x 3,W]
  | 37 => sum [.c 2,prod [.c (-2),b],prod [.c 2,E],prod [.c (-1),B],prod [.c (-1),r]]
  | i => x i

def agrees (ρ : Formula) (q : CPoly) (f : Formula) :=
  let v := substitute (model ρ) 39 q
  q.all (fun e => decide (e.2 < 256^39)) && v.safe && f.safe &&
    decide (Harmonic.normal v.poly = Harmonic.normal f.poly)

theorem read {K : Type*} [CommRing K] {y : ℕ → K} {ρ : Formula} {q : CPoly} {f : Formula}
    (hj : y 0^2 = -1) (hn : y 2*y 3 = 1) (h : agrees ρ q f = true) :
    eval (fun j => (model ρ j).val y) q = f.val y := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← val_substitute _ _ h.1.1.1,← Formula.eval_poly _ h.1.1.2,
    ← Harmonic.normal_val y hj hn,h.2,Harmonic.normal_val y hj hn,Formula.eval_poly _ h.1.2]

def free (d : ℤ) (q : CPoly) := q.filter (fun v =>
  decide (first v.2 = 0 ∧ second v.2 = 0 ∧ third v.2 = 0 ∧ Harmonic.loss d v.2 = 1))

def q₁ := prod [.c (-2),A,sum [R,.c (-2)]]
def c₁ := prod [.c (-6),A,T,sum [R,.c (-9)]]
def m₁ := prod [.c 3,A,sum [
  prod [.c 4,E,R],prod [.c (-12),E],prod [.c (-16),R,g],prod [.c 16,R],
  prod [.c 190,g],prod [.c 3,r],.c (-28)]]
def n₁ := prod [.c (-4),A,sum [
  prod [.c 18,B],prod [.c 6,E],prod [.c 404,g],prod [.c 18,r],prod [.c (-8),W],.c (-35)]]

theorem q_first : agrees R (part first 2 2 jet_Q2_0) (mul (power rate 2) q₁) = true := by
  decide +kernel
theorem c_first : agrees R (part first 3 2 jet_C_0) (mul (power rate 2) c₁) = true := by
  decide +kernel
theorem m_first : agrees R (part first 2 2 jet_M_0) (mul (power rate 2) m₁) = true := by
  decide +kernel
theorem n_first : agrees (.c 1) (part first 4 2 jet_N_0) (mul (power rate 3) n₁) = true := by
  decide +kernel

theorem q_second : part second 2 3 jet_Q2_0 = [] := by decide +kernel
theorem c_second : agrees R (part second 3 3 jet_C_0)
    (prod [power rate 2,.c (-12),P]) = true := by decide +kernel
theorem m_second : agrees R (part second 2 3 jet_M_0)
    (prod [power rate 2,.c (-96),T,P]) = true := by decide +kernel
theorem n_second : agrees (.c 1) (part second 4 3 jet_N_0)
    (prod [power rate 3,.c 672,T,P]) = true := by decide +kernel

def q₀ := prod [.c 4,T,sum [prod [.c 3,g],r,.c 1]]
def c₀ := prod [.c (-12),sum [
  prod [.c (-12),power E 2],prod [.c (-18),E,g],prod [.c 3,E,r],
  prod [.c (-6),E,W],prod [.c (-9),E],prod [.c 3,F],prod [.c (-22),power g 2],
  prod [.c (-18),g,W],prod [.c (-15),g],r,prod [.c (-3),W],.c (-2)]]
def m₀ := prod [.c (-12),T,sum [
  prod [.c 6,B,E],prod [.c 18,B,g],prod [.c (-6),B],prod [.c (-120),power E 2],
  prod [.c (-144),E,g],prod [.c 30,E,r],prod [.c (-90),E,W],prod [.c (-66),E],
  prod [.c 36,F],prod [.c (-186),power g 2],prod [.c (-13),g,r],prod [.c (-288),g,W],
  prod [.c (-122),g],prod [.c (-18),b],prod [.c 4,r],prod [.c (-63),W]]]
def n₀ := prod [.c (-8),T,sum [
  prod [.c 216,B,E],prod [.c 546,B,g],prod [.c (-60),B,r],prod [.c 234,B],
  prod [.c 1440,power E 2],prod [.c 1500,E,g],prod [.c (-456),E,r],prod [.c (-36),E,W],
  prod [.c 756,E],prod [.c (-432),F],prod [.c 380,power g 2],prod [.c (-42),g,r],
  prod [.c 68,g,W],prod [.c 554,g],prod [.c 216,b],prod [.c 12,power r 2],
  prod [.c (-16),r,W],prod [.c (-131),r],prod [.c 190,W],.c (-8)]]

theorem q_free : agrees (.c 1) (free 2 jet_Q2_0) (prod [power rate 2,x 3,q₀]) = true := by
  decide +kernel
theorem c_free : agrees (.c 1) (free 3 jet_C_0) (prod [power rate 2,x 3,c₀]) = true := by
  decide +kernel
theorem m_free : agrees (.c 1) (free 2 jet_M_0) (prod [power rate 2,x 3,m₀]) = true := by
  decide +kernel
theorem n_free : agrees (.c 1) (free 4 jet_N_0) (prod [power rate 3,x 3,n₀]) = true := by
  decide +kernel

end
end QS.ClockExclusion.Column.Direct
