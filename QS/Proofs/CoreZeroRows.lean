module

public import QS.Proofs.CoreZeroShadow
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Commuting radial, vertical and angular slots at the level of normalized signals. The signs use
[X,Y] = Y. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


namespace Table

variable (p : Table)

def a (i j k : ℕ) := p.u (i+1) j k + (1-(j:Q))*p.u i j k
def b (i j k : ℕ) := p.u i (j+1) k + p.w (i+1) j k + (1-(j:Q))*p.w i j k
def c (i j k : ℕ) := p.w i (j+1) k

/-- The trace law and three angular components, with both mixed components doubled. -/
structure Rows where
  ang : Grid
  E : Grid
  F : Grid
  G : Grid
  ang0 : ang 0 0 0 = p.h
  trace : ∀ i j k, p.a i j k + p.c i j k + E i j k = 0
  ee : ∀ i j k, E i j k = p.u i j k + ang i j (k+1)
  ff : ∀ i j k, F i j k = ang (i+1) j k - j * ang i j k + p.u i j (k+1)
  gg : ∀ i j k, G i j k = ang i (j+1) k + p.w i j (k+1)

namespace Rows

variable {p} (r : p.Rows)

def q (i j k : ℕ) := r.E (i+1) j k - j*r.E i j k - r.F i j (k+1)
def v (i j k : ℕ) := r.E i (j+1) k - r.G i j (k+1)
def l (i j k : ℕ) := -r.q i j k - r.E i j k
def rem (i j k : ℕ) := r.v i j (k+1) + r.G (i+1) j k -
  (j+1 : Q)*r.G i j k - r.F i (j+1) k

theorem xu (i j k : ℕ) :
    p.u (i+1) j k = p.u i j (k+2) + (j:Q)*p.u i j k + r.q i j k := by
  simp only [q,r.ee,r.ff]
  ring

theorem yu (i j k : ℕ) :
    p.u i (j+1) k = p.w i j (k+2) + r.v i j k := by
  simp only [v,r.ee,r.gg]
  ring

theorem yw (i j k : ℕ) :
    p.w i (j+1) k = -(p.u i j k + p.u i j (k+2)) + r.l i j k := by
  have tr := r.trace i j k
  rw [a,c,r.xu] at tr
  unfold l
  linear_combination tr

theorem dxw (i j k : ℕ) :
    p.w (i+1) j (k+1) = (j+1:Q)*p.w i j (k+1) + p.w i j (k+3) + r.rem i j k := by
  simp only [rem,v,r.gg,r.ff,r.ee,Nat.cast_add,Nat.cast_one]
  ring

theorem cross (j k : ℕ) (hq : r.q 0 j (k+1) = 0) (hh : r.q 0 j (k+3) = 0)
    (hl : r.l 0 j (k+1) = 0) (hm : r.l 0 j (k+3) = 0) (hn : r.l 1 j (k+1) = 0) :
    2*(p.u 0 j (k+1) + p.u 0 j (k+3)) = r.rem 0 (j+1) k := by
  have h := r.dxw 0 (j+1) k
  rw [r.yw 0 j (k+1),r.yw 0 j (k+3),r.yw 1 j (k+1),r.xu 0 j (k+1),r.xu 0 j (k+3),
    hq,hh,hl,hm,hn,Nat.cast_add,Nat.cast_one] at h
  linear_combination h

end Rows
end Table

end

end QS.CoreZero.Cylinder
