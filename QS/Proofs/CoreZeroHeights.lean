module

public import QS.Proofs.CoreZeroFade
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

/-! Differentiate the vertical return. Subtracting an invariant height gives a flat primitive and
removes the need to compute the jets of the return map. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} (m : Motion q) (t : Track q)

/-- Z is height minus invariant height, divided by radius. -/
def Height : Prop :=
  ∃ Z : Field, q.Smooth Z ∧ Flat t Z ∧
    EqOn m.w (dir q.D Z + (dir q.X Z + Z)*m.u + dir q.Y Z*m.w + dir q.D Z*m.h) q.U

namespace Flat

variable {m t} {M : ℕ} {f g : Field}

theorem sum (u : Flat t f) (v : Flat t g) (a : q.Smooth f) (b : q.Smooth g) :
    Flat t (f+g) := by
  intro i j k
  refine ((u i j k).add (v i j k)).congr ?_
  filter_upwards [t.mem] with z hz
  simp only [Track.raw,q.jet_add a b i j k hz,Pi.add_apply]

theorem prod (u : Flat t f) (a : q.Smooth f) (b : q.Smooth g) (v : t.Sized g M)
    (i j k) (e : wt i j k ≤ M) : Small (t.out (f*g) i j k) := by
  apply (t.split a b).all i j k test_small
  intro a b c d r p h₁ h₂ h₃
  exact (u a b c).mul (v _ _ _ (by unfold wt at *; omega))

end Flat

namespace Circuit

variable {m t} {M : ℕ} (c : m.Circuit t M)
include c

theorem vertical (h : m.Height t) (i : ℕ) (l : wt i 0 0 ≤ M) :
    MeanFree (t.J m.w i 0 0) := by
  obtain ⟨Z,s,z,e⟩ := h
  have a : q.Smooth (dir q.X Z + Z) := (q.dir_smooth s q.sx).add s
  have b := q.dir_smooth s q.sy
  have d := q.dir_smooth s q.sd
  have r := ((z.x s).sum z (q.dir_smooth s q.sx) s).prod a m.su c.szU _ _ _ l
  have v := (z.y s).prod b m.sw c.szW _ _ _ l
  have w := z.d.prod d m.sh c.szH _ _ _ l
  have err : Small (t.out (dir q.D (q.jet Z i 0 0)) 0 0 0 - t.out m.w i 0 0) := by
    have sa : q.Smooth ((dir q.X Z + Z)*m.u) := a.mul m.su
    have sb : q.Smooth (dir q.Y Z*m.w) := b.mul m.sw
    have sd : q.Smooth (dir q.D Z*m.h) := d.mul m.sh
    have sa' : q.Smooth (dir q.D Z + (dir q.X Z + Z)*m.u) := d.add sa
    have sb' : q.Smooth (dir q.D Z + (dir q.X Z + Z)*m.u + dir q.Y Z*m.w) := sa'.add sb
    have eq : t.out (dir q.D (q.jet Z i 0 0)) 0 0 0 =ᶠ[sweep] t.out (dir q.D Z) i 0 0 := by
      filter_upwards [t.mem] with v hv
      change t.scale v.1 * dir q.D (q.jet Z i 0 0) (t.point v) =
        t.scale v.1 * q.jet (dir q.D Z) i 0 0 (t.point v)
      rw [q.djet s i 0 0 hv,q.innerD]
    apply ((r.add v).add w).neg.congr
    filter_upwards [eq,t.eq e i 0 0,t.add sb' sd i 0 0,t.add sa' sb i 0 0,t.add d sa i 0 0]
      with x hx he h₁ h₂ h₃
    simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply] at hx he h₁ h₂ h₃ ⊢
    rw [hx,he,h₁,h₂,h₃]
    ring
  have a' := q.smooth s i 0 0
  have z' := z.jet s i 0 0
  exact (c.adjusted a' _ err (c.szW _ _ _ l)
    (z'.x a' 0 0 0) (z'.y a' 0 0 0) (z'.d 0 0 0)).2

end Circuit
end Motion

end

end QS.CoreZero.Cylinder
