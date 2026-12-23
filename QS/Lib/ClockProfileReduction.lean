module

public import QS.Lib.ClockProfileEight
import Mathlib.Tactic.Ring

/-! Shift E = τ + R/2 before solving Q₃. Reduce by M₃ in the original
coordinates before substituting the solution. None of these operations
tests a value of D, of F, or of the first amplitude. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed

namespace P
variable {s : Kind} {z : ℂ}

def coeff (m : Mon) : P s → s.K
  | [] => 0
  | (n,a)::l => if m = n then a + coeff m l else coeff m l

/-- Replace E and R simultaneously. E in the replacement will stand for τ. -/
def plug (e r : P s) : P s → P s
  | [] => []
  | (m,a) :: l => add
    (shift {m with E := 0, R := 0} a (mul (pow e m.E) (pow r m.R)))
    (plug e r l)

theorem val_plug (hz : s.Root z) (x : Point) (e r p : P s) :
    val hz x (plug e r p) = val hz {x with E := val hz x e, R := val hz x r} p := by
  induction p with
  | nil => rfl
  | cons t l ih =>
    rcases t with ⟨m,a⟩
    rw [plug,val_add,val_shift,val_mul,val_pow,val_pow,ih,val_cons]
    simp only [Mon.val,pow_zero]
    ring

/-- Quotient of individual monomials by Rc, dropping nonmultiples. -/
def quot : P s → P s
  | [] => []
  | (m,a)::l =>
    if 0 < m.R ∧ 0 < m.c then ({m with R := m.R-1, c := m.c-1},a)::quot l else quot l

def reduce (m : P s) (d : s.K) (p : P s) :=
  sub (mul (con d) p) (mul m (quot p))

theorem reduce_zero {hz : s.Root z} {x : Point} {m p : P s} (d : s.K)
    (hm : val hz x m = 0) (hp : val hz x p = 0) : val hz x (reduce m d p) = 0 := by
  simp [reduce,hm,hp]

theorem eq_of_sub {hz : s.Root z} {x : Point} {p q : P s}
    (h : sub p q = []) : val hz x p = val hz x q :=
  sub_eq_zero.mp ((val_sub hz x p q).symm.trans (congrArg (val hz x) h))

end P

namespace Point

noncomputable def shift (x : Point) : Point := {x with E := x.E-x.R/2}

end Point

namespace Kind

open P
variable (s : Kind)

/-- Constant coefficient of R after the shear. -/
def pivotR := coeff { R := 1 } s.Q3 + coeff { E := 1 } s.Q3 * (⟨1/2,0⟩ : s.K)

def pivotRc := coeff { R := 1, c := 1 } (s.M 3)
def shear := add s.E (mul s.R (con (⟨1/2,0⟩ : s.K)))
def rest := plug s.E [] s.Q3
def solution := mul (neg s.rest) (con (s.recip s.pivotR))
def energy := add s.E (mul s.solution (con (⟨1/2,0⟩ : s.K)))

def pivotTest : Prop :=
  sub (plug s.shear s.R s.Q3) (add s.rest (mul (con s.pivotR) s.R)) = [] ∧
  s.pivotR * s.recip s.pivotR = 1 ∧ s.pivotRc * s.recip s.pivotRc = 1

/-- This extra check identifies the constant multiplier used to lower
degrees. Its nonvanishing is not needed to propagate zeros. -/
def rcTest : Prop := quot (s.M 3) = con s.pivotRc

def lower (p : P s) := P.reduce (s.M 3) s.pivotRc p
def project (p : P s) := plug s.energy s.solution p

def rows := [s.project (s.M 3), s.project (s.lower (s.M 4)),
  s.project (s.lower s.H4), s.project (s.lower (s.M 5)),
  s.project (s.lower (s.full.H 5)), s.project (s.lower (s.lower (s.M 6))),
  s.project (s.lower (s.lower (s.full.H 6)))]

variable {s} {z : ℂ} {hz : s.Root z} {x : Point}

theorem shift_eval (hz : s.Root z) (x : Point) :
    val hz x.shift (plug s.shear s.R s.Q3) = val hz x s.Q3 := by
  rw [val_plug]
  have h : val hz x.shift s.shear = x.E := by
    rw [shear,val_add,val_mul,val_con,hz.E,hz.R,hz.scalar,Point.shift]
    push_cast
    ring
  rw [h,hz.R]
  rfl

theorem solve_R (ht : s.pivotTest) (hq : val hz x s.Q3 = 0) :
    val hz x.shift s.solution = x.R := by
  have he := eq_of_sub (hz := hz) (x := x.shift) ht.1
  rw [shift_eval,hq,val_add,val_mul,val_con,hz.R] at he
  have hp := congrArg hz.rat ht.2.1
  rw [map_mul,map_one] at hp
  rw [solution,val_mul,val_neg,val_con]
  change 0 = val hz x.shift s.rest + hz.rat s.pivotR * x.R at he
  linear_combination hz.rat (s.recip s.pivotR)*he + x.R*hp

theorem project_eval (ht : s.pivotTest) (hq : val hz x s.Q3 = 0) (p : P s) :
    val hz x.shift (s.project p) = val hz x p := by
  have hr := solve_R ht hq
  have he : val hz x.shift s.energy = x.E := by
    rw [energy,val_add,hz.E,val_mul,hr,val_con,hz.scalar,Point.shift]
    push_cast
    ring
  rw [project,val_plug,hr,he]
  rfl

theorem rows_zero (ht : s.pivotTest) (h : Jet.Eight (hz.input x) x.R) :
    ∀ p ∈ s.rows, val hz x.shift p = 0 := by
  obtain ⟨hq,hm,hm₄,hh₄,hm₅,hh₅,hm₆,hh₆⟩ := hz.residuals x h
  have low {p : P s} (e : val hz x p = 0) : val hz x (s.lower p) = 0 :=
    reduce_zero _ hm e
  intro p hp
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  have done {q : P s} (e : val hz x q = 0) (he : p = s.project q) :
      val hz x.shift p = 0 :=
    (congrArg (val hz x.shift) he).trans ((project_eval ht hq q).trans e)
  exact hp.elim (done hm) fun h₁ => h₁.elim (done (low hm₄)) fun h₂ =>
    h₂.elim (done (low hh₄)) fun h₃ => h₃.elim (done (low hm₅)) fun h₄ =>
    h₄.elim (done (low hh₅)) fun h₅ => h₅.elim (done (low (low hm₆))) (done (low (low hh₆)))

end Kind
end QS.ClockProfile
