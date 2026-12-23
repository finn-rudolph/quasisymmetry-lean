module

public import QS.Proofs.CoreZeroHeights
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An entire normalized orbit must converge to zero, including the angular component and all of its
weighted derivatives. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} {m : Motion q} {t : Track q} {M : ℕ}

theorem begin_zero {f : Field} {i j k : ℕ} (b : Bound (t.out f i j k))
    (e : ∀ᶠ n in atTop, q.jet f i j k (t.point (n,0)) = 0) : Start (t.J f i j k) := by
  refine ⟨⟨_,b⟩,b.shadow_eq.symm,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [e] with n hn
  change (0:ℝ) = t.scale n * q.jet f i j k (t.point (n,0))
  rw [hn,mul_zero]

theorem Circuit.limits (c : m.Circuit t M) (tr : m.Free)
    (z : m.Height t) (h : MeanFree (t.J m.h 0 0 0)) : (m.rows t tr).Limits M := by
  have a := c.enough
  have l : wt 0 0 0 ≤ M := by unfold wt; omega
  refine ⟨a,c.odd,c.derive m.su c.flU c.szU,c.derive m.sw c.flW c.szW,
    c.derive m.sh c.flH c.szH 0 0 0 (by unfold wt; omega),?_,?_,?_,?_,h,c.vertical z⟩
  · exact begin_zero (t := t) (c.szU 0 0 0 l) (c.start.mono fun _ hn => hn.1)
  · exact begin_zero (t := t) (c.szH 0 0 0 l) (c.start.mono fun _ hn => hn.2.2.1)
  · exact begin_zero (t := t) (c.szW 0 0 0 l) (c.start.mono fun _ hn => hn.2.1)
  · exact begin_zero (t := t) (c.szW 0 0 1 (by unfold wt; omega))
      (c.start.mono fun _ hn => hn.2.2.2)

/-- Every derivative monitored in the normalization tends to zero. -/
theorem shrink {T : Signal} {g k : Field} (s : m.Scaled t M T g k)
    (c : m.Circuit t M) (z : m.Height t) (h : MeanFree (t.J m.h 0 0 0))
    (i j p : ℕ) (e : wt i j p ≤ M) :
    Small (t.out m.u i j p) ∧ Small (t.out m.w i j p) ∧ Small (t.out m.h i j p) := by
  rw [← (c.szU _ _ _ e).zero_iff,← (c.szW _ _ _ e).zero_iff,← (c.szH _ _ _ e).zero_iff]
  exact s.all (c.limits _ z h) _ _ _ e

end Motion

end

end QS.CoreZero.Cylinder
