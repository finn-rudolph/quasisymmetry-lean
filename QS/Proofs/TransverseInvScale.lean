module

public import QS.Proofs.TransverseInvConditions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At constant curvature the logarithmic derivative is zero and p = X. To examine a pole of T use
E = 1/T, A = E X, B = E² DT and the rescaled derivative E D. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F} {E A B : F}

structure AtPole (z : Jet F) (E A B : F) : Prop extends Correct z where
  fixedK : z.D z.K = 0
  e : E * z.T = 1
  a : E * z.X = A
  b : E ^ 2 * z.D z.T = B

def Jet.del (z : Jet F) (E x : F) : F := E * z.D x

theorem AtPole.rule (h : AtPole z E A B) : IsRealDeriv (z.del E) where
  add x y := by simp only [Jet.del, h.der.add, mul_add]
  mul x y := by simp only [Jet.del, h.der.mul]; ring
  const c := by rw [Jet.del, h.der.const, mul_zero]

theorem AtPole.dK' (h : AtPole z E A B) : z.del E z.K = 0 := by rw [Jet.del, h.fixedK, mul_zero]

theorem AtPole.dr' (h : AtPole z E A B) : z.del E z.r = 0 := by
  rw [Jet.del, h.fixed_r h.fixedK, mul_zero]

theorem AtPole.dE (h : AtPole z E A B) : z.del E E = -B * E := by
  have h0 := congrArg z.D h.e
  rw [h.der.mul, h.der.one] at h0
  rw [Jet.del, ← h.b]
  linear_combination E ^ 2 * h0 - (E * z.D E) * h.e

theorem AtPole.next (h : AtPole z E A B) (i : ℕ) {u v : F}
    (he : E ^ (i+1) * u = v) :
    E ^ (i+2) * z.D u = z.del E v + (i+1) * B * v := by
  rw [← he, h.rule.mul, h.rule.pow, h.dE]
  change E ^ (i+2) * z.D u = _ + E ^ (i+1) * (E * z.D u) + _
  ring

theorem AtPole.X1 (h : AtPole z E A B) :
    E ^ 2 * z.D z.X = A ^ 2 + 2 * z.r * E - z.r ^ 2 * E ^ 2 := by
  rw [h.dX, ← h.a]
  linear_combination 2 * z.r * E * h.e

theorem AtPole.dA (h : AtPole z E A B) :
    z.del E A = A ^ 2 - A * B + 2 * z.r * E - z.r ^ 2 * E ^ 2 := by
  have hx := h.next 0 (u := z.X) (v := A) (by simpa using h.a)
  rw [Nat.cast_zero] at hx
  linear_combination h.X1 - hx

theorem AtPole.p0 (h : AtPole z E A B) : E * z.p = A := by rw [h.fixed h.fixedK, h.a]

theorem AtPole.p1 (h : AtPole z E A B) :
    E ^ 2 * z.D z.p = A ^ 2 + 2 * z.r * E - z.r ^ 2 * E ^ 2 := by
  rw [h.fixed h.fixedK, h.X1]

end

end QS.RankTransverse.V
