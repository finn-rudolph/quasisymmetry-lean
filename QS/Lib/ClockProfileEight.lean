module

public import QS.Lib.ClockProfileSolve
import Mathlib.Tactic.Ring

/-! All eight residuals as explicit sparse polynomials. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed

namespace Kind

variable (s : Kind)

def second := s.initial.step 2 []
def current := P.mul (s.second.mix [] 2) (P.con (⟨1/48,0⟩ : s.K))

def full :=
  let I := s.current
  let r₃ := s.second.step 3 I
  let r₄ := r₃.step 4 I
  let r₅ := r₄.step 5 I
  r₅.step 6 I

def Q3 := P.mul (J.mul (J.pow s.full.U 2) (s.full.quad s.current) 3)
  (P.con (⟨1/3,0⟩ : s.K))
def M (i : ℕ) := P.mul (J.mul (J.pow s.full.U 2) (s.full.mix s.current) i)
  (P.con (⟨1/12,0⟩ : s.K))
def H4 := P.sub (s.full.H 4) (P.mul (P.con s.top) (P.pow s.E 2))

variable {s : Kind} {z : ℂ}

namespace Root

variable (hz : s.Root z) (x : Point)

theorem second : Tracks hz x s.second (Jet.second (hz.input x) x.R) :=
  (Tracks.initial hz x).step (I := []) (a := 0) rfl (by decide) (by decide)

theorem current : P.val hz x s.current = Jet.current (hz.input x) x.R := by
  rw [Kind.current,P.val_mul,(hz.second x).mix (I := []) (a := 0) rfl 2,P.val_con,
    hz.scalar,Jet.current]
  push_cast
  ring

theorem full : Tracks hz x s.full (Jet.full (hz.input x) x.R) := by
  have h₃ := (hz.second x).step (hz.current x) (m := 3) (by decide) (by decide)
  have h₄ := h₃.step (hz.current x) (m := 4) (by decide) (by decide)
  have h₅ := h₄.step (hz.current x) (m := 5) (by decide) (by decide)
  exact h₅.step (hz.current x) (m := 6) (by decide) (by decide)

theorem Q3 :
    P.val hz x s.Q3 = (Jet.Q (hz.input x) x.R).coeff 3 / 3 := by
  have h := hz.full x
  rw [Kind.Q3,P.val_mul,((h.U.pow 2).mul (h.quad (hz.current x))) 3,P.val_con,hz.scalar,Jet.Q]
  push_cast
  ring

theorem M (i : ℕ) :
    P.val hz x (s.M i) = (Jet.M (hz.input x) x.R).coeff i / 12 := by
  have h := hz.full x
  rw [Kind.M,P.val_mul,((h.U.pow 2).mul (h.mix (hz.current x))) i,P.val_con,hz.scalar,Jet.M]
  push_cast
  ring

theorem H4 : P.val hz x s.H4 =
    ((Jet.full (hz.input x) x.R).H (hz.input x)).coeff 4 -
      (hz.input x).params.top (hz.input x).a * (hz.input x).E^2 := by
  rw [Kind.H4,P.val_sub,(hz.full x).H 4,P.val_mul,P.val_con,hz.top x,P.val_pow,hz.E]
  rfl

theorem residuals (h : Jet.Eight (hz.input x) x.R) :
    P.val hz x s.Q3 = 0 ∧ P.val hz x (s.M 3) = 0 ∧
    P.val hz x (s.M 4) = 0 ∧ P.val hz x s.H4 = 0 ∧
    P.val hz x (s.M 5) = 0 ∧ P.val hz x (s.full.H 5) = 0 ∧
    P.val hz x (s.M 6) = 0 ∧ P.val hz x (s.full.H 6) = 0 :=
  ⟨(hz.Q3 x).trans h.Q3,(hz.M x 3).trans h.M3,(hz.M x 4).trans h.M4,
    (hz.H4 x).trans h.H4,(hz.M x 5).trans h.M5,((hz.full x).H 5).trans h.H5,
    (hz.M x 6).trans h.M6,((hz.full x).H 6).trans h.H6⟩

end Root
end Kind
end QS.ClockProfile
