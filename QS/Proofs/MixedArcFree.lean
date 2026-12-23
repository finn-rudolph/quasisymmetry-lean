module

public import QS.Lib.MixedArcGerm
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exactness for a free coefficient and polynomial identities at the leading order. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]


variable {p : Germ K} {L a b : K}

structure Free (p : Germ K) (L : K) : Prop where
  reg : p.Reg L
  exact : ∀ f : Polynomial ℝ, f ≠ 0 → p.v.Exact (aeval L f) 0

theorem Free.test (h : Free p L) (f : Polynomial ℝ) (r : ℝ) (hr : f.eval r ≠ 0)
    (he : aeval L f = a) : p.v.Exact a 0 := by
  rw [← he]
  apply h.exact
  intro hf
  exact hr (by rw [hf,eval_zero])

theorem vanish_or (ha : p.Reg a) (hb : p.Reg b) (h : p.Van (a*b)) : p.Van a ∨ p.Van b := by
  rcases ha.cases with h₁|h₁
  · exact .inl h₁
  · exact .inr (Germ.prod_eq h h₁ hb.mem)

theorem regular_ratio (p : Germ K) (j k : ℕ) [j.AtLeastTwo] [k.AtLeastTwo] :
    p.Reg ((OfNat.ofNat j:K)/OfNat.ofNat k) := by
  simpa only [map_div₀,map_ofNat] using p.real ((OfNat.ofNat j:ℝ)/OfNat.ofNat k)

theorem regular_frac (p : Germ K) (k : ℕ) [k.AtLeastTwo] : p.Reg ((1:K)/OfNat.ofNat k) := by
  simpa only [map_div₀,map_ofNat,map_one] using p.real ((1:ℝ)/OfNat.ofNat k)

def face (L u b : K) : K :=
  -L^2*b-2*L*b*u+12*L*b+4*L*u^2-24*L*u-8*b^2+40*b*u+48*b+8*u^3-48*u^2

namespace Face

structure Equations (p : Germ K) (L u b : K) : Prop where
  free : Free p L
  U : p.Reg u
  B : p.Reg b
  dl : p.Van (p.D L-L*(2+L/2))
  du : p.Van (p.D u-(b+(2-u)*u))
  db : p.Van (p.D b-b*(4-2*u+L/2))
  row : p.Van (face L u b)

end Face

end
end QS.RankMixed.MixedArc
