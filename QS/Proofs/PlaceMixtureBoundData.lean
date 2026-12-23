module

public import QS.Proofs.PlaceMixtureBoundTest
import Mathlib.Tactic.Ring

/-! Free Taylor coefficients at a half-speed pole.
The independent variables are the coefficients of x, p−x and T in z=1/k.
No recurrence is solved by division here. In particular both resonances
remain in the equations. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

abbrev Series := ℕ → Triple ℂ

def pack (e : ℕ → ℂ) (s : Series) (i : ℕ) :=
  if i%4 = 0 then e (i/4) else if i%4 = 1 then (s (i/4)).X else
    if i%4 = 2 then (s (i/4)).V else (s (i/4)).U

def formal : Plan :=
  ⟨fun i => x (4*i+1),fun i => x (4*i+2),fun i => x (4*i+3),fun i => x (4*i)⟩

theorem packed (e : ℕ → ℂ) (s : Series) (i : ℕ) :
    atC (pack e s) formal.X i = (s i).X ∧
    atC (pack e s) formal.V i = (s i).V ∧
    atC (pack e s) formal.U i = (s i).U ∧
    (formal.param i).val (pack e s) = e i := by
  simp only [atC,formal,val,pack,Nat.mul_add_mod,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  simp [Nat.mul_add_mod,Nat.mul_add_div (by decide : 0 < 4)]

def point (e : ℕ → ℂ) (j t : ℂ) (r : ℚ) (w : Triple ℂ) : ℕ → ℂ
  | 4 => -1/2
  | 5 => t
  | 8 => r
  | 10 => w.X
  | 11 => w.V
  | 13 => w.U
  | 19 => j
  | i => e i

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y z f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t d : ℂ} {s : Series} {m : ℕ} {r : ℚ} {w : Triple ℂ}

structure Source (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F)
    (e : ℕ → ℂ) (j t : ℂ) : Prop where
  place : IsPlace v
  pole : 1 < v k
  motion : Motion h (e 2) x p Y
  inv : e 2*e 3 = 1
  slot : e 34 = e 32*(e 3)^2
  hj : j^2 = -1
  hb : e 26 = 0
  gap : e 27 = e 25
  tilt : HasLimit v x (j*e 2)
  speed : HasLimit v (p-x) (-j*e 2/2)
  spin : HasLimit v Y t
  q : eval (jet h x p Y e) rowQ = 0
  c : eval (jet h x p Y e) rowC = 0
  m : eval (jet h x p Y e) cleanM = 0

def init (e : ℕ → ℂ) (j t : ℂ) : Triple ℂ := ⟨j*e 2,-j*e 2/2,t⟩

structure Close (v : Valuation F ℤᵐ⁰) (k x p Y : F)
    (e : ℕ → ℂ) (j t : ℂ) (s : Series) (m : ℕ) : Prop where
  head : s 0 = init e j t
  X : v (x-cut k⁻¹ (pack e s) formal.X m) < v (k⁻¹^m)
  V : v ((p-x)-cut k⁻¹ (pack e s) formal.V m) < v (k⁻¹^m)
  U : v (Y-cut k⁻¹ (pack e s) formal.U m) < v (k⁻¹^m)

structure Change (v : Valuation F ℤᵐ⁰) (k x p Y : F) (e : ℕ → ℂ)
    (s : Series) (m : ℕ) (f : F) (w : Triple ℂ) : Prop where
  X : HasLimit v ((x-cut k⁻¹ (pack e s) formal.X m)/f) w.X
  V : HasLimit v (((p-x)-cut k⁻¹ (pack e s) formal.V m)/f) w.V
  U : HasLimit v ((Y-cut k⁻¹ (pack e s) formal.U m)/f) w.U

theorem Source.params (l : Source h v x p Y e j t) :
    Parameters e (point e j t r w) param := by
  intro i hi
  unfold param I.param
  split_ifs
  · subst i; simp [val,l.hb]
  · subst i; exact l.gap.symm
  · subst i; simp [val,point,l.slot,sqF,sq]
  change point e j t r w i = e i
  unfold point
  split <;> first | omega | rfl

theorem fit (l : Source h v x p Y e j t)
    (hs : s 0 = init e j t) (st : Step v k⁻¹ f m r d) {L : Triple J}
    (hx : v (x-(cut k⁻¹ (pack e s) formal.X (m+1)+algebraMap ℂ F w.X*f)) < v f)
    (hv : v ((p-x)-(cut k⁻¹ (pack e s) formal.V (m+1)+algebraMap ℂ F w.V*f)) < v f)
    (hu : v (Y-(cut k⁻¹ (pack e s) formal.U (m+1)+algebraMap ℂ F w.U*f)) < v f)
    (hl : L = sym L.X.d L.V.d L.U.d)
    (hX : L.X.d.val (point e j t r w) = w.X)
    (hV : L.V.d.val (point e j t r w) = w.V)
    (hU : L.U.d.val (point e j t r w) = w.U) :
    Fit h v x p Y e f m r d (pack e s) (point e j t r w) formal L param := by
  refine ⟨st,l.motion,rfl,fun i _ => (packed e s i).2.2.2,l.params,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [(packed e s 0).1,hs,hl]; rfl
  · rwa [hX]
  · rw [(packed e s 0).2.1,hs,hl]
    norm_num [sym,point,val,init]; ring
  · rwa [hV]
  · rw [(packed e s 0).2.2.1,hs,hl]; rfl
  · rwa [hU]

end
end QS.PressurePlace.LiftJet.Line.Taylor.Bounded
