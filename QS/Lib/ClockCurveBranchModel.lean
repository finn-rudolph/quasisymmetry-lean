module

public import QS.Lib.ClockCurveBranchRow

/-! For the normalized lift take h = -1/(rz), U = nkh/t, V = nYh/g, X = x/(-in). Symbols X,U,V
below stand for just the last coefficient of each normalized unknown. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Branch

open ActiveClock Form Slice.Lift

noncomputable section

def X := v 42
def U := v 43
def V := v 44
def s := v 45
def δ := v 46
def χ := v 47
def ti := v 48
def G := v 49
def gi := v 50
def half := v 51
def W := v 52
def d₀ := v 53
def lam := neg speed
def pLast := sum [X,times s U,neg (times δ (sq L)),prod [num 5,half,χ,L]]
def Y0 := times G (v 3)
def k0 := times t (v 3)
def ki0 := times ti Slice.Lift.n
def YOne := Form.plus (num 2) (times (num (-2)) L)

structure Forms where
  a : Form
  b : Form
  d : Form
  f : Form

def forms (i : ℕ) : Forms :=
  if i = 0 then ⟨k0,times (neg L) k0,k0,times k0 U⟩ else
  if i = 1 then ⟨ki0,times L ki0,neg ki0,times ki0
    (sum [neg U,times δ (sq L),prod [num (-2),χ,L]])⟩ else
  if i ≤ 3 then ⟨v i,num 0,num 0,num 0⟩ else
  if i = 4 then ⟨lam,times (num 2) lam,num 0,times lam X⟩ else
  if i < 12 then ⟨num 0,times (raised lam (i-5+1)) (Form.plus (num 2) (neg L)),
    raised (prod [lam,num 3,half]) (i-5+1),
    prod [raised lam (i-5+1),raised s (i-5),pLast]⟩ else
  if i < 19 then ⟨times (raised speed (i-12)) Y0,
    if i = 12 then times YOne Y0 else num 0,
    prod [raised (times lam half) (i-12),num 4,Y0],
    prod [raised (times lam (Form.plus s (num (-1)))) (i-12),Y0,V]⟩ else
  if i = 19 then ⟨v 19,num 0,num 0,times δ (v 20)⟩ else
  if i = 20 then ⟨times (neg Slice.Lift.J) (v 19),num 0,num 0,prod [Slice.Lift.J,δ,v 20]⟩ else
  if i = 22 then ⟨times (neg Slice.Lift.J) (v 21),num 0,num 0,num 0⟩ else
  if i = 23 then ⟨v 23,num 0,num 0,times δ (v 54)⟩ else
  ⟨v i,num 0,num 0,num 0⟩

def data (i : ℕ) : Block :=
  ⟨packed (forms i).a,packed (forms i).b,packed (forms i).d,packed (forms i).f⟩

structure Point where
  u : Curve
  t : ℂ
  r : ℂ
  L : ℂ
  x : ℂ
  k : ℂ
  y : ℂ
  s : ℂ
  δ : ℂ
  χ : ℂ

namespace Point

open PressureRowModel
open scoped ComplexConjugate

variable (z : Point)

def lead (j m : ℕ) := z.u.amp j m * (-1/z.r)^m
def opp (j : ℕ) := conj (z.u.amp j 1) * (-z.r)

def env (i : ℕ) : ℂ :=
  if 25 ≤ i ∧ i < 39 then vars z.u.d i z.u.s
  else match i with
  | 2 => z.u.n
  | 3 => z.u.n⁻¹
  | 19 => z.lead 1 1
  | 20 => z.opp 1
  | 21 => z.lead 2 2
  | 23 => z.lead 3 1
  | 24 => z.lead 3 3
  | 39 => Complex.I
  | 40 => z.t
  | 41 => z.L
  | 42 => z.x
  | 43 => z.k
  | 44 => z.y
  | 45 => z.s
  | 46 => z.δ
  | 47 => z.χ
  | 48 => z.t⁻¹
  | 49 => z.u.g
  | 50 => z.u.g⁻¹
  | 51 => 1/2
  | 52 => z.u.W
  | 53 => z.u.d₀
  | 54 => z.opp 3
  | _ => 0

def Rows := ∀ d p, verified data d p = true →
    Cert.eval (jetVars z.u.d z.u.s) p = 0 → Packed.Gives z.env (row data d p).f 0

end Point
end
end QS.ClockCurve.Curve.Branch
