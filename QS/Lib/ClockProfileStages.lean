module

public import QS.Lib.ClockProfileReuse

/-!
The solve is triangular. At each order only the new coefficients of z
and y have to be supplied. The change to P and all the tilt and phase
terms are computed from the preceding state. Equality of the two new
coefficients yields equality of the whole next state by congruence.
-/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed RowLift

namespace J

variable {s : Kind}

/-- In a product of series, a zero left coefficient means the
corresponding coefficient of the entire remaining product is unused.
In particular p and h both start in positive degree. -/
def summand (p : P s) (g : J s) (k : ℕ) : P s :=
  match p with
  | [] => []
  | _ :: _ => match k with
    | 0 => P.mul p (g 0)
    | n+1 => P.mul p (g (n+1))

theorem summand_eq (p : P s) (g : J s) (k : ℕ) :
    summand p g k = P.mul p (g k) := by
  cases p with
  | nil => simp [summand,P.mul,P.mulAux]
  | cons => cases k <;> rfl

def conv (f g : J s) : J s := fun i =>
  P.sum ((List.range (i+1)).map fun j => summand (f j) g (i-j))

theorem conv_eq (f g : J s) : conv f g = mul f g := by
  funext i
  simp only [conv,summand_eq,mul]

def product (v : ℕ → J s) : List ℕ → J s
  | [] => scalar (P.con 1)
  | i :: l => conv (v i) (product v l)

theorem product_eq (v : ℕ → J s) (l : List ℕ) : product v l = prod v l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [product,conv_eq,ih,prod]

def packed (v : ℕ → J s) : List Jet.Term → J s
  | [] => scalar []
  | (a,l)::r => add (conv (scalar (P.num a)) (product v l)) (packed v r)

theorem packed_eq (v : ℕ → J s) (l : List Jet.Term) : packed v l = read v l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rcases t with ⟨a,t⟩
    rw [packed,conv_eq,product_eq,ih,read]

end J

structure Steps (s : Kind) where
  current : P s
  pair : ℕ → P s × P s

namespace Steps
variable {s : Kind} (w : Steps s)

/-- All steps use the solved current except the initial order two. -/
def input (m : ℕ) : P s := if m = 2 then [] else w.current

def state : ℕ → State s
  | 0 => s.initial
  | n+1 =>
    if n = 0 then s.initial else
      let t := ((state n).tilt (n+1)).phase (n+1)
      t.complete (n+1) (w.pair (n+1)).1 (w.pair (n+1)).2

/-- Check the two formulas for the increments, using exactly the
same pivots and right hand sides as State.finish. -/
def solve (m : ℕ) : P s × P s :=
  let t := ((w.state (m-1)).tilt m).phase m
  let v := J.packed (t.slot (w.input m)) (Jet.codes 3 jet_C_0) m
  let u := if m = 3 then P.sub (t.H 3) (P.mul s.next s.E)
    else J.mul (J.pow t.U 2) (J.packed (t.slot (w.input m)) (Jet.codes 2 jet_Q2_0)) m
  ((s.pivot m).dz u v, (s.pivot m).dy u v)

def fromMix : P s :=
  P.mul (J.packed ((w.state 2).slot []) (Jet.codes 2 jet_M_0) 2)
    (P.con (⟨1/48,0⟩ : s.K))

def quad : P s :=
  P.mul (J.mul (J.pow (w.state 6).U 2)
    (J.packed ((w.state 6).slot w.current) (Jet.codes 2 jet_Q2_0)) 3)
    (P.con (⟨1/3,0⟩ : s.K))

def mixed (i : ℕ) : P s :=
  P.mul (J.mul (J.pow (w.state 6).U 2)
    (J.packed ((w.state 6).slot w.current) (Jet.codes 2 jet_M_0)) i)
    (P.con (⟨1/12,0⟩ : s.K))

/-- Substitute the pair before expanding either solve. The two states
then have the same arguments to complete, with both rows left symbolic. -/
theorem advance (n : ℕ) (h : w.solve (n+2) = w.pair (n+2)) :
    (w.state (n+1)).step (n+2) (w.input (n+2)) = w.state (n+2) := by
  conv_rhs => rw [state,ite_eq_right (Nat.succ_ne_zero n),← h]
  simp only [State.step,State.finish,State.first,State.quad,State.cub,
    solve,show n+2-1 = n+1 from rfl,J.packed_eq]

structure Valid (w : Steps s) : Prop where
  two : w.solve 2 = w.pair 2
  mix : w.fromMix = w.current
  three : w.solve 3 = w.pair 3
  four : w.solve 4 = w.pair 4
  five : w.solve 5 = w.pair 5
  six : w.solve 6 = w.pair 6

variable {w} (h : w.Valid)
include h

theorem Valid.second : s.second = w.state 2 := w.advance 0 h.two

theorem Valid.current : s.current = w.current := by
  rw [Kind.current,h.second,← h.mix,fromMix,J.packed_eq,State.mix]

theorem Valid.full : s.full = w.state 6 := by
  have e₃ : (w.state 2).step 3 w.current = w.state 3 := w.advance 1 h.three
  have e₄ : (w.state 3).step 4 w.current = w.state 4 := w.advance 2 h.four
  have e₅ : (w.state 4).step 5 w.current = w.state 5 := w.advance 3 h.five
  have e₆ : (w.state 5).step 6 w.current = w.state 6 := w.advance 4 h.six
  simp only [Kind.full,h.current,h.second,e₃,e₄,e₅,e₆]

theorem Valid.quad : s.Q3 = w.quad := by
  rw [Kind.Q3,h.full,h.current,Steps.quad,J.packed_eq,State.quad]

theorem Valid.mixed : s.M = w.mixed := by
  funext i
  rw [Kind.M,h.full,h.current,Steps.mixed,J.packed_eq,State.mix]

end Steps
end QS.ClockProfile
