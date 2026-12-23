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

/-! A common size bound through sufficiently high weight gives the same bound on each strain two
weights lower. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Track

variable {q : Basis} (t : Track q)

def Order (f : Field) (L : ℕ) (r : Signal) :=
  ∀ i j k, wt i j k ≤ L → t.raw f i j k =O[sweep] r

namespace Order

variable {t} {f g : Field} {L : ℕ} {r : Signal}

theorem sum (u : t.Order f L r) (v : t.Order g L r) (hf : q.Smooth f) (hg : q.Smooth g) :
    t.Order (f+g) L r := by
  intro i j k e
  refine ((u _ _ _ e).add (v _ _ _ e)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [t.mem] with z hz
  simp only [Track.raw,q.jet_add hf hg i j k hz]

theorem x (u : t.Order f (L+2) r) (hf : q.Smooth f) :
    t.Order (dir q.X f) L r := by
  intro i j k e
  refine ((u (i+1) j k (by unfold wt at *; omega)).sub
    ((u i j k (by omega)).const_mul_left (j : ℝ))).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [t.mem] with z hz
  simp only [Track.raw,q.jetX hf i j k hz]

theorem y (u : t.Order f (L+2) r) (hf : q.Smooth f) :
    t.Order (dir q.Y f) L r := by
  intro i j k e
  refine (u i (j+1) k (by unfold wt at *; omega)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [t.mem] with z hz
  simp only [Track.raw,q.jetY hf i j k hz]

theorem d (u : t.Order f (L+2) r) : t.Order (dir q.D f) L r := by
  intro i j k e
  unfold Track.raw
  rw [q.innerD]
  exact u i j _ (by unfold wt at *; omega)

theorem trim (u : t.Order f (L+2) r) : t.Order f L r := fun _ _ _ e => u _ _ _ (by omega)

end Order
end Track

namespace Motion

variable {q : Basis} (m : Motion q) (t : Track q) (L : ℕ) (r : Signal)

structure SpeedOrder : Prop where
  u : t.Order m.u L r
  w : t.Order m.w L r
  h : t.Order m.h L r

structure Fades : Prop where
  u : Flat t m.u
  w : Flat t m.w
  h : Flat t m.h

variable {m t L r}

theorem SpeedOrder.strains (v : m.SpeedOrder t (L+2) r) :
    t.Order (m.A+m.A) L r ∧ t.Order m.B L r ∧ t.Order (m.C+m.C) L r ∧
      t.Order m.F L r ∧ t.Order m.G L r := by
  have a : t.Order m.A L r := (v.u.x m.su).sum v.u.trim (q.dir_smooth m.su q.sx) m.su
  have c : t.Order m.C L r := v.w.y m.sw
  exact ⟨a.sum a m.sA m.sA, (v.u.y m.su).sum
      ((v.w.x m.sw).sum v.w.trim (q.dir_smooth m.sw q.sx) m.sw)
      (q.dir_smooth m.su q.sy) ((q.dir_smooth m.sw q.sx).add m.sw),
    c.sum c m.sC m.sC,(v.h.x m.sh).sum v.u.d (q.dir_smooth m.sh q.sx) (q.dir_smooth m.su q.sd),
    (v.h.y m.sh).sum v.w.d (q.dir_smooth m.sh q.sy) (q.dir_smooth m.sw q.sd)⟩

theorem Fades.strains (v : m.Fades t) :
    Flat t (m.A+m.A) ∧ Flat t m.B ∧ Flat t (m.C+m.C) ∧ Flat t m.F ∧ Flat t m.G := by
  have a : Flat t m.A := (v.u.x m.su).sum v.u (q.dir_smooth m.su q.sx) m.su
  have c : Flat t m.C := v.w.y m.sw
  exact ⟨a.sum a m.sA m.sA, (v.u.y m.su).sum
      ((v.w.x m.sw).sum v.w (q.dir_smooth m.sw q.sx) m.sw)
      (q.dir_smooth m.su q.sy) ((q.dir_smooth m.sw q.sx).add m.sw),
    c.sum c m.sC m.sC,(v.h.x m.sh).sum v.u.d (q.dir_smooth m.sh q.sx) (q.dir_smooth m.su q.sd),
    (v.h.y m.sh).sum v.w.d (q.dir_smooth m.sh q.sy) (q.dir_smooth m.sw q.sd)⟩

end Motion

end

end QS.CoreZero.Cylinder
