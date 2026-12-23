module

public import QS.Lib.ClockSpinRecover
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At slow speed the first lift fixes both first coefficients and
gives the extra constraint on the profile b₂₀. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w : EndPlace u} {t a b x y z : ℂ}

def slowV (u : Curve) := (28*u.W-91*u.d₀+620)/252 + 1/2
def slowU (u : Curve) := (28*u.W+35*u.d₀-172)/56
def slowX (u : Curve) := 9/4*slowV u - 3*slowU u

theorem realW (u : Curve) : conj u.W = u.W := by
  rw [Curve.W,map_mul,u.n_conj,Complex.conj_ofReal]

theorem realD (u : Curve) : conj u.d₀ = u.d₀ := by
  simp only [Curve.d₀,map_mul,map_add,map_sub,map_ofNat,Complex.conj_ofReal]

theorem realV (u : Curve) : conj (slowV u) = slowV u := by
  simp only [slowV,map_mul,map_add,map_sub,map_ofNat,map_div₀,map_one,realD,realW]

theorem realU (u : Curve) : conj (slowU u) = slowU u := by
  simp only [slowU,map_mul,map_add,map_sub,map_ofNat,map_div₀,realD,realW]

theorem realX (u : Curve) : conj (slowX u) = slowX u := by
  simp only [slowX,map_mul,map_sub,map_ofNat,map_div₀,realV,realU]

structure SlowJet (w : EndPlace u) (t a b x y z : ℂ) : Prop extends Base w t where
  jet : Second w (slow u t a b x y z)

namespace SlowJet

variable (h : SlowJet w t a b x y z)
include h

theorem first : a = slowV u ∧ b = slowU u ∧
    196*(u.d.profiles.b 2 0 : ℂ) = -(70*u.W+160*u.d₀-932) := by
  let Z := (slow u t a b x y z).env
  have hq := h.jet.lift h.hs h.spin liftQ (eqQ _)
  have hc := h.jet.lift h.hs h.spin liftC (eqC _)
  have hm := h.jet.lift h.hs h.spin liftM (eqM _)
  change Form.val Z _ = 0 at hq hc hm
  simp only [oneQ,oneC,oneM,Form.sum,Form.prod,Form.sq,Form.val,
    show SpinJet.t.val Z = t from rfl,show n.val Z = u.n from rfl,
    show U.val Z = b from rfl,show V.val Z = a from rfl,show W.val Z = u.W from rfl,
    show d.val Z = u.d₀ from rfl,show A.val Z = (u.d.profiles.b 2 0:ℂ) from rfl] at hq hc hm
  push_cast at hq hc hm
  have h₁ : a = slowV u := by
    apply mul_left_cancel₀ (mul_ne_zero h.nt u.nn)
    unfold slowV
    linear_combination (44*hq+28*t*hc)/3024
  have h₂ : b = slowU u := by
    apply mul_left_cancel₀ (mul_ne_zero h.nt u.nn)
    unfold slowU
    linear_combination (306*hq+126*t*hc)/3024
  refine ⟨h₁,h₂,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero h.nt u.nn)
  rw [h₁,h₂,slowV,slowU] at hm
  linear_combination -7*hm/20

end SlowJet

end

end QS.ClockCurve.Curve.SpinJet
