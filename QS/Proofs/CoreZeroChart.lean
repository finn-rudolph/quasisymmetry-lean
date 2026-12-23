module

public import QS.Proofs.CoreZeroReturnFit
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
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Interface between the fitted cylindrical frame and the weighted estimates. All spatial
derivatives keep the first argument fixed. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


def ZeroJets (q : Basis) (b : Background) (f : Field) : Prop :=
  ∀ i j k, ∀ p ∈ corePairs b, q.jet f i j k p = 0

structure Chart (b : Background) where
  q : Basis
  m : Motion q
  g : Field
  k : Field
  coords : m.Coordinates b
  free : m.Free
  sg : q.Smooth g
  sk : q.Smooth k
  generator : ∀ p ∈ q.U, m.speed p = (0,b.K p.2)
  fitted : ∀ z, (z,z) ∈ q.U →
    m.u (z,z) = 0 ∧ m.w (z,z) = 0 ∧ m.h (z,z) = 0 ∧ dir q.D m.w (z,z) = 0

namespace Chart

variable {b : Background} (c : Chart b)

structure Flat : Prop where
  u : ZeroJets c.q b c.m.u
  w : ZeroJets c.q b c.m.w
  h : ZeroJets c.q b c.m.h

def Vertical : Prop :=
  ∃ Z : Field, c.q.Smooth Z ∧ ZeroJets c.q b Z ∧
    EqOn c.m.w (dir c.q.D Z + (dir c.q.X Z + Z)*c.m.u + dir c.q.Y Z*c.m.w +
      dir c.q.D Z*c.m.h) c.q.U

def Clock : Prop :=
  ∀ M n, ∀ a : c.m.Challenge b M n, MeanFree (a.track.J c.m.h 0 0 0)

def Inclinations : Prop :=
  ∀ M n, 5 ≤ M → ∀ a : c.m.Challenge b M n,
    Tilt (a.track.raw c.g) a.T ∧ Tilt (a.track.raw c.k) a.T

def Errors : Prop :=
  ∀ M n, n ≤ 2 → ∀ a : c.m.Challenge b M n,
    a.track.Order (c.m.rowF c.g c.k) (M+2) (a.S^n) ∧
    a.track.Order (c.m.rowG c.g c.k) (M+2) (a.S^n) ∧
    a.track.Order (c.m.rowE c.g c.k) (M+2) (a.S^n)

variable {c} {M n : ℕ}

theorem fade (h : c.Flat) (a : c.m.Challenge b M n) : c.m.Fades a.track :=
  ⟨fun i j k => a.near.raw_small c.m.su _ _ _ (h.u i j k),
   fun i j k => a.near.raw_small c.m.sw _ _ _ (h.w i j k),
   fun i j k => a.near.raw_small c.m.sh _ _ _ (h.h i j k)⟩

theorem height (h : c.Vertical) (a : c.m.Challenge b M n) : c.m.Height a.track := by
  obtain ⟨Z,s,z,e⟩ := h
  exact ⟨Z,s,fun i j k => a.near.raw_small s _ _ _ (z i j k),e⟩

theorem circuit (h : c.Flat) (a : c.m.Challenge b M n) (l : 5 ≤ M)
    (odd : ∃ j, M = 2*j+1) : c.m.Circuit a.track M := by
  have z := fade h a
  have u := a.conv.eventually (b.fill.equilibrium.isOpen.mem_nhds (b.fill.axis.1 a.onCore))
  have A := b.core.extended.action
  refine ⟨l,odd,a.sized (.inl rfl),a.sized (.inr (.inl rfl)),a.sized (.inr (.inr rfl)),
    z.u,z.w,z.h,?_,?_⟩
  · filter_upwards [u,whole_period.mp a.track.mem] with i hi hq
    constructor
    · change (a.z i,b.Φ (2*Real.pi) (a.z i)) = (a.z i,b.Φ 0 (a.z i))
      rw [A.period hi,A.zero _ hi]
    · intro t ht
      rw [c.generator _ (hq t ht)]
      exact (hasDerivAt_const t (a.z i)).prodMk (A.velocity _ hi t)
  · filter_upwards [u,whole_period.mp a.track.mem] with i hi hq
    have e : a.track.point (i,0) = (a.z i,a.z i) :=
      Prod.ext rfl (A.zero _ hi)
    rw [e]
    exact c.fitted _ (e ▸ hq 0 times_left)

theorem square {W : Set E3} (hw : b.Ready W) (h : c.Flat) (z : c.Vertical)
    (ang : c.Clock) (rat : c.Inclinations) (err : c.Errors) : b.SmallFit W := by
  refine c.coords.smallFit (g := c.g) (k := c.k) ⟨c.coords.inc,c.free,c.sg,c.sk,?_⟩ hw
  intro M n l o _ up a
  exact ⟨circuit h a l o,height z a,ang _ _ a,(rat _ _ l a).1,(rat _ _ l a).2,err _ _ up a⟩

end Chart

end

end QS.CoreZero.Cylinder
