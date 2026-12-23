module

public import QS.Lib.IndependentClockExclusionResonanceRead

/-! First variations of the normalized rows. Use free jet increments, so
the calculation also works at resonant log degrees. The last row is
only needed at full speed. -/

@[expose] public section

namespace QS.ClockExclusion.Column.Taylor

open PressurePlace PressurePlace.Face Formula Edge Cert
open Station (T g e B W q₀)

noncomputable section

def X := x 10
def U := x 11
def D := x 12
def D₂ := x 13
def t := x 14
def V := x 15
def A := x 17
def L := x 18
def z := x 16
def r := sum [x 4,prod [.c (-3),B]]

def model (R : Formula) : ℕ → Formula
  | 4 => add (.c 1) (mul z X)
  | 5 => sum [.c 1,prod [.c (-1),R],mul z U]
  | 6 => mul z D
  | 7 => mul z D₂
  | 12 => add T (mul z t)
  | 13 => add (prod [.c (-1),R,T]) (mul z V)
  | 14 => add (prod [power R 2,T]) (mul z A)
  | 15 => add (prod [.c (-1),power R 3,T]) (mul z L)
  | j => Station.model j

def agrees (R : Formula) (q : CPoly) (f : Formula) :=
  let v := substitute (model R) 39 q
  let h := Formula.mul z f
  q.all (fun e => decide (e.2 < 256^39)) && v.safe && h.safe &&
    decide (Square.slice 1 v = h.poly)

variable {K : Type*} [Field K]

theorem read {R : Formula} {q : CPoly} {f : Formula} {y : ℕ → K}
    (h : agrees R q f = true) (hy : y 16 = 1) :
    PowerSeries.coeff 1 (eval (fun i => (model R i).val (Square.insert y)) q) = f.val y := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← val_substitute _ _ h.1.1.1,← Formula.eval_poly _ h.1.1.2,
    Square.selected,← Square.slice,h.2,Formula.eval_poly _ h.1.2,
    Formula.val,z,Formula.val,hy,one_mul]

def R := Station.R


def q := sum [
  prod [.c 2,X,sum [prod [.c 4,R,g],prod [.c 3,R],prod [.c (-2),g],r,.c (-3)]],
  prod [.c 2,U,sum [prod [.c 8,R,g],prod [.c (-2),g],.c (-3)]],
  prod [.c 2,D],prod [.c (-4),T,t,add R (.c (-3)),sum [prod [.c 2,R],.c (-1)]],
  prod [.c (-20),T,V],prod [.c 8,T,A]]

def curl := sum [
  prod [.c 6,T,X,sum [prod [.c 42,R,g],prod [.c 23,R],prod [.c (-28),g],
    prod [.c 6,r],.c (-22)]],
  prod [.c 12,T,U,sum [prod [.c 16,R,g],prod [.c (-9),R],prod [.c (-4),g],.c (-3)]],
  prod [.c 48,T,D],
  prod [.c 6,t,sum [prod [.c 18,e],prod [.c (-16),power R 2,g],prod [.c 8,power R 2],
    prod [.c 156,R,g],prod [.c 6,R],prod [.c (-60),g],.c (-5)]],
  prod [.c (-6),V,sum [prod [.c 2,R],prod [.c 66,g],.c (-1)]],
  prod [.c 6,A,sum [prod [.c 16,g],.c (-1)]]]

def m := sum [
  prod [.c 3,X,sum [prod [.c 9,B,Station.chi],prod [.c 144,power e 2],
    prod [.c (-36),e,r],prod [.c 72,e],prod [.c (-72),q₀],prod [.c 680,R,power g 2],
    prod [.c 24,R,g,r],prod [.c 392,R,g],prod [.c 6,R,r],prod [.c (-4),R],
    prod [.c (-496),power g 2],prod [.c 128,g,r],prod [.c (-420),g],prod [.c 6,power r 2],
    prod [.c (-20),r],.c 16]],
  prod [.c (-6),U,sum [prod [.c (-464),R,power g 2],prod [.c 180,R,g],prod [.c 12,R],
    prod [.c 36,power g 2],prod [.c 62,g],prod [.c 3,r],.c (-14)]],
  prod [.c (-12),g,D,sum [prod [.c 8,g],.c (-35)]],
  prod [.c 12,T,t,sum [prod [.c 210,e],prod [.c (-12),power R 2,g],prod [.c 87,power R 2],
    prod [.c 1224,R,g],prod [.c 6,R,r],prod [.c 39,R],prod [.c (-400),g],
    prod [.c (-3),r],.c (-35)]],
  prod [.c (-12),T,V,sum [prod [.c 80,R,g],prod [.c 18,R],prod [.c 384,g],
    prod [.c 6,r],.c (-23)]],
  prod [.c 12,T,A,sum [prod [.c 124,g],.c (-3)]]]

theorem check_q : agrees R Square.qRow q = true := by decide +kernel
theorem check_c : agrees R Square.cRow curl = true := by decide +kernel
theorem check_m : agrees R Square.mRow m = true := by decide +kernel


/-- Only the fourth row needs the second speed and third spin jets. -/
def n := sum [
  prod [.c (-4),X,sum [
    prod [.c (-288),B,e],prod [.c 732,B,g],prod [.c 96,B,r],prod [.c (-144),B],
    prod [.c 468,power e 2],prod [.c (-1452),e,g],prod [.c (-48),e,r],
    prod [.c (-48),e,W],prod [.c (-132),e],prod [.c (-648),q₀],
    prod [.c (-15184),power g 2],prod [.c (-272),g,r],prod [.c (-610),g],
    prod [.c 24,power r 2],prod [.c 28,r],prod [.c (-24),W],.c (-75)]],
  prod [.c (-24),U,sum [
    prod [.c 72,B,e],prod [.c (-78),B,g],prod [.c 66,B],prod [.c 36,power e 2],
    prod [.c 572,e,g],prod [.c 12,e,r],prod [.c (-52),e,W],prod [.c 68,e],
    prod [.c 4480,power g 2],prod [.c 30,g,r],prod [.c (-196),g,W],
    prod [.c (-216),g],prod [.c (-18),W],.c 41]],
  prod [.c (-8),D,sum [
    prod [.c 234,B,g],prod [.c (-147),B],prod [.c 180,e,g],prod [.c (-138),e],
    prod [.c (-1404),power g 2],prod [.c 18,g,r],prod [.c 24,g,W],
    prod [.c 1212,g],prod [.c (-3),r],prod [.c (-20),W],.c (-133)]],
  prod [.c (-8),D₂,sum [
    prod [.c 39,B],prod [.c 30,e],prod [.c 48,power g 2],prod [.c (-230),g],
    prod [.c 3,r],prod [.c 4,W],.c 33]],
  prod [.c (-32),T,t,sum [prod [.c 9,B],prod [.c (-48),e],prod [.c 34,g],
    prod [.c 9,r],prod [.c (-4),W],.c (-61)]],
  prod [.c 16,T,V,sum [prod [.c (-33),B],prod [.c 648,e],prod [.c 3666,g],
    prod [.c 39,r],prod [.c (-28),W],.c 235]],
  prod [.c (-16),T,A,sum [prod [.c (-177),B],prod [.c (-186),e],prod [.c 1590,g],
    prod [.c 3,r],prod [.c (-28),W],.c (-170)]],
  prod [.c (-32),T,L,sum [prod [.c 39,B],prod [.c 30,e],prod [.c (-182),g],
    prod [.c 3,r],prod [.c 4,W],.c 39]]]

theorem check_n : agrees (.c 1) Resonance.nRow n = true := by decide +kernel

end
end QS.ClockExclusion.Column.Taylor
