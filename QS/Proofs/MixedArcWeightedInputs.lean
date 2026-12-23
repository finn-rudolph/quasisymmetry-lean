module

public import QS.Lib.MixedArcLead
public import QS.Proofs.RankMixedFormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Interfaces for the comparisons of the unreduced rows. When tagged,
the remainder loses a weight strictly if the angular excess is positive. -/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

namespace Scale

variable {s : Scale K} {a b c d : K} {n m i j : ℤ} {k : ℕ}

structure Part (s : Scale K) (strict : Bool) (n i : ℤ) (a b : K) : Prop where
  growth : s.Growth n i (a-b)
  thin : strict = true → 0 < s.δ → s.Thin n i (a-b)

variable {t : Bool}

theorem Part.add (h : s.Part t n i a b) (g : s.Part t n i c d) : s.Part t n i (a+c) (b+d) := by
  constructor <;> rw [show a+c-(b+d) = (a-b)+(c-d) by ring]
  · exact h.growth.add g.growth
  · exact fun ht hp => (h.thin ht hp).add (g.thin ht hp)

theorem Part.congr (h : s.Part t n i a b) (he : b = c) : s.Part t n i a c := he ▸ h

theorem keep (s : Scale K) (t : Bool) (n i : ℤ) (a : K) : s.Part t n i a a := by
  constructor <;> rw [sub_self]
  · exact s.zero _ _
  · exact fun _ _ => s.thin_zero _ _

theorem Growth.lower (h : s.Growth n i a) (t : Bool) (m j : ℤ)
    (hn : n ≤ m) (hi : i ≤ j) (hlt : t = true → n < m ∨ i < j) :
    s.Part t m j a 0 := by
  constructor <;> rw [sub_zero]
  · exact h.mono m j hn hi
  · exact fun ht hp => h.drop hp m j hn hi (hlt ht)

end Scale
end QS.MixedArc

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]

structure WeightedInputs (s : Scale K) (w iw m : K) (x y : ℕ → K) : Prop where
  hw : s.Growth 2 0 w
  hiw : s.Growth (-2) 0 iw
  hm : s.Growth 1 0 m
  hx0 : s.Growth 1 0 (x 0)
  hx1 : s.Growth 2 1 (x 1)
  hx2 : s.Growth 3 2 (x 2)
  hx3 : s.Growth 4 3 (x 3)
  hx4 : s.Growth 5 4 (x 4)
  hx5 : s.Growth 6 5 (x 5)
  hy0 : s.Growth 1 0 (y 0)
  hy1 : s.Growth 2 1 (y 1)
  hy2 : s.Growth 3 2 (y 2)
  hy3 : s.Growth 4 3 (y 3)
  hy4 : s.Growth 5 4 (y 4)
  hy5 : s.Growth 6 5 (y 5)

def drift (c : Profile) (m f : K) : K :=
  algebraMap ℝ K c.e * f - 4 * algebraMap ℝ K (c.higher 0 4) * m^3 -
    3 * algebraMap ℝ K (c.higher 1 3) * m^2

def h31 (iw : K) (x y : ℕ → K) : K :=
  -(8/3)*x 2 - 48*iw*x 2*y 0^2 + 64*iw*x 0*y 1^2 + 96*iw*x 0*y 0*y 2 +
    64*iw*x 0*x 1^2 + 48*iw*x 0^2*x 2

def p31 (x y : ℕ → K) : K :=
  -16 * (x 1*x 2+y 1*y 2) - (32/3)*(x 0*x 3+y 0*y 3)

def h43 (x y : ℕ → K) : K :=
  -(52/3)*x 4*y 0^2 - 76*x 3*y 0*y 1 - 36*x 2*y 1^2 - 32*x 2*y 0*y 2 +
    84*x 1*y 1*y 2 + (112/3)*x 1*y 0*y 3 + 48*x 1^2*x 2 +
    (184/3)*x 0*y 2^2 + (260/3)*x 0*y 1*y 3 + (80/3)*x 0*y 0*y 4 +
    (88/3)*x 0*x 2^2 + 48*x 0*x 1*x 3 + (28/3)*x 0^2*x 4

def p43 (x y : ℕ → K) : K :=
  -(20/9)*(x 2*x 3 + y 2*y 3 + 2*(x 1*x 4+y 1*y 4) + x 0*x 5 + y 0*y 5)

end
end QS.RankMixed.MixedArc
