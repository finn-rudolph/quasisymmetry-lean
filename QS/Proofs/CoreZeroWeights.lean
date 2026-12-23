module

public import QS.Proofs.CoreZeroKinematics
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

/-! Taking a single strain loses at most two units of weight. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


theorem Bound.nsmul {f : Signal} (h : Bound f) (n : ℕ) : Bound (n • f) :=
  signals.nsmul_mem h n

namespace Track

variable {q : Basis} (t : Track q)

def Sized (f : Field) (M : ℕ) (s : ℕ := 0) := ∀ i j k, wt i j k + s ≤ M → Bound (t.out f i j k)

def Far (f : Field) (T : Signal) (M : ℕ) :=
  ∀ i j k, wt i j k ≤ M+3 → Small (T * t.out f i j k)

namespace Sized

variable {t} {f g : Field} {M s : ℕ}

theorem sum (h : t.Sized f M s) (k : t.Sized g M s) (hf : q.Smooth f) (hg : q.Smooth g) :
    t.Sized (f+g) M s :=
  fun i j l e => ((h _ _ _ e).add (k _ _ _ e)).congr (t.add hf hg i j l).symm

theorem trim (h : t.Sized f M) : t.Sized f M 2 := fun _ _ _ l => h _ _ _ (by omega)

theorem x (h : t.Sized f M) (hf : q.Smooth f) : t.Sized (dir q.X f) M 2 := by
  intro i j k l
  refine Bound.congr ?_ (t.out_X hf i j k).symm
  exact (h _ _ _ (by unfold wt at *; omega)).sub ((h.trim i j k l).nsmul j)

theorem y (h : t.Sized f M) (hf : q.Smooth f) : t.Sized (dir q.Y f) M 2 := by
  intro i j k l
  apply (h i (j+1) k (by unfold wt at *; omega)).congr
  filter_upwards [t.mem] with v hv
  simp only [out,raw,q.jetY hf i j k hv]

end Sized

theorem balance {g x k y z : Field} (hg : q.Smooth g) (hx : q.Smooth x)
    (hk : q.Smooth k) (hy : q.Smooth y) (hz : q.Smooth z)
    (M : ℕ) (e : ∀ i j p, wt i j p ≤ M+1 → Small (t.out (z + g*x + k*y) i j p)) :
    Balance (t.out z) (t.raw g) (t.out x) (t.raw k) (t.out y) M := by
  have a : q.Smooth (g*x) := hg.mul hx
  have b : q.Smooth (k*y) := hk.mul hy
  have c : q.Smooth (z + g*x) := hz.add a
  refine ⟨_,_,t.split hg hx,t.split hk hy,fun i j p l => (e i j p l).congr ?_⟩
  exact (t.add c b i j p).trans ((t.add hz a i j p).add (EventuallyEq.refl _ _))

end Track

namespace Motion

variable {q : Basis} {m : Motion q} {t : Track q} {M : ℕ}

theorem budgetA (u : t.Sized m.u M) : t.Sized (m.A + m.A) M 2 := by
  have e : t.Sized m.A M 2 := (u.x m.su).sum u.trim (q.dir_smooth m.su q.sx) m.su
  exact e.sum e m.sA m.sA

theorem budgetB (u : t.Sized m.u M) (w : t.Sized m.w M) : t.Sized m.B M 2 :=
  (u.y m.su).sum ((w.x m.sw).sum w.trim (q.dir_smooth m.sw q.sx) m.sw)
    (q.dir_smooth m.su q.sy) ((q.dir_smooth m.sw q.sx).add m.sw)

theorem budgetC (w : t.Sized m.w M) : t.Sized (m.C + m.C) M 2 :=
  (w.y m.sw).sum (w.y m.sw) m.sC m.sC

end Motion

end

end QS.CoreZero.Cylinder
