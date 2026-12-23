module

public import QS.Proofs.CoreZeroCircuit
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

/-! All unnormalized derivatives of the fitted error vanish on approach to the core. This controls
the error in angular differentiation regardless of the weighted cutoff. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


theorem Small.nsmul {f : Signal} (h : Small f) (n : ℕ) : Small (n • f) := by
  induction n with
  | zero => rw [zero_smul]; exact test_small.zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

namespace Motion

variable {q : Basis} {t : Track q} {f : Field} {m : Motion q} {M : ℕ}

namespace Flat

theorem x (h : Flat t f) (hf : q.Smooth f) : Flat t (dir q.X f) := by
  intro i j k
  apply ((h (i+1) j k).sub ((h i j k).nsmul j)).congr
  filter_upwards [t.mem] with v hv
  simp only [Track.raw,Pi.sub_apply,Pi.smul_apply,q.jetX hf i j k hv]
  rw [nsmul_eq_mul]

theorem y (h : Flat t f) (hf : q.Smooth f) : Flat t (dir q.Y f) := by
  intro i j k
  apply (h i (j+1) k).congr
  filter_upwards [t.mem] with v hv
  simp only [Track.raw,q.jetY hf i j k hv]

theorem d (h : Flat t f) : Flat t (dir q.D f) := by
  intro i j k
  unfold Track.raw
  rw [q.innerD]
  exact h _ _ _

theorem jet (h : Flat t f) (hf : q.Smooth f) (i j k : ℕ) :
    Flat t (q.jet f i j k) := by
  generalize e : i+j+k = n
  induction n generalizing i j k f with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 0 := by omega
    exact h
  | succ n ih =>
    cases k with
    | succ k' =>
      rw [← q.innerD]
      exact ih h.d (q.dir_smooth hf q.sd) _ _ _ (by omega)
    | zero =>
      cases j with
      | succ j' =>
        rw [← q.innerY]
        exact ih (h.y hf) (q.dir_smooth hf q.sy) _ _ _ (by omega)
      | zero =>
        cases i with
        | succ i' =>
          rw [← q.innerX]
          exact ih (h.x hf) (q.dir_smooth hf q.sx) _ _ _ (by omega)
        | zero => omega

end Flat

namespace Circuit

variable (c : m.Circuit t M)
include c

theorem derive (hf : q.Smooth f) (h : Flat t f) (s : t.Sized f M) (i j k : ℕ)
    (e : wt i j k < M) : Diff (t.J f i j k) (t.J f i j (k+1)) := by
  have z := h.jet hf i j k
  have a := q.smooth hf i j k
  have u : Small (t.out (dir q.D (q.jet f i j k)) 0 0 0 - t.out f i j (k+1)) := by
    apply test_small.zero.congr
    filter_upwards [t.mem] with v hv
    change (0:ℝ) = t.scale v.1 * dir q.D (q.jet f i j k) (t.point v) -
      t.scale v.1 * q.jet f i j (k+1) (t.point v)
    rw [q.djet hf i j k hv,sub_self]
  exact (c.adjusted a _ u (s i j (k+1) (by unfold wt at *; omega))
    (z.x a 0 0 0) (z.y a 0 0 0) (z.d 0 0 0)).1 (s _ _ _ e.le)

end Circuit
end Motion

end

end QS.CoreZero.Cylinder
