module

public import QS.Proofs.CoreZeroHighModes
public import QS.Proofs.CoreZeroGainLadder
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! Apply the periodic estimates to the point fit used in `ZeroHessianRotation`. The
quantities a and k are evaluated at the initial phase. Using just that
phase suffices for the bound at every maximum. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Asymptotics Topology CoreVariation Background
open scoped ContDiff

noncomputable section

structure Run where
  b : Background
  W : Set E3
  hw : b.Ready W
  hs : b.SmallFit W
  z : ℕ → E3
  hz : b.Departing W z

namespace Run

variable (r : Run)

def sample (i : ℕ) (t : ℝ) := r.b.Φ t (r.z i)
def mass (j : ℕ) : Seq := fun i => r.b.M j (r.z i)
def a : Seq := fun i => r.b.modulus (r.z i) 0
def frame : Frame := ⟨r.b,r.W,r.hw,r.hs,r.b.atPhase r.z (fun _ => 0),
  r.hz.crit _ (fun _ => ⟨le_rfl,period_pos.le⟩)⟩

def N := normal r.b.B
def L := binormal r.b.B
def q (x : E3) := angularPairing r.b.B r.b.K x / strengthSq r.b.B x
def twist := D r.L (D r.L r.b.Ψ)
def k : Seq := fun i => |r.twist (r.sample i 0)|

/-- Vary the spatial point, leaving both fit parameters fixed. -/
def U (i : ℕ) := r.b.departure (r.z i)
def V (i : ℕ) := varV r.b.B (fitOrigin r.b.K (r.z i)) (fitAxis r.b.K (r.z i))
def zed (i : ℕ) := dot (r.U i) r.L
def w (i : ℕ) := dot (r.V i) r.L
def v (i : ℕ) := dot (r.V i) r.N
def u (i : ℕ) := varu r.b.B r.b.K r.b.p (fitOrigin r.b.K (r.z i)) (fitAxis r.b.K (r.z i))

/-- Ordered transverse derivatives. At degree j use the Cartesian
normalization of the derivative, with no Taylor factorial. -/
def slot (f : RF) (j m : ℕ) : RF :=
  (D r.N)^[j-m] ((D r.L)^[m] f)

def tr (f : RF) (j : ℕ) : RF := r.slot f j 0 + r.slot f j 2

def E (j i : ℕ) : Wave := r.tr (r.zed i) j ∘ r.sample i
def F (j i : ℕ) : Wave := fun t => r.q (r.z i) * r.tr (r.w i) j (r.sample i t)

/-- Two adjacent slots with binormal multiplicity at least two
detect the harmonic pair. At 16 we take exactly the functional
required by the amplitude equation. -/
def measure (j i : ℕ) : Wave :=
  if j = 16 then fun t => ‖r.b.osc (r.z i) t‖
  else fun t => |r.slot (r.v i) j 2 (r.sample i t)| + |r.slot (r.v i) j 3 (r.sample i t)|

def level (j i : ℕ) : Level := ⟨r.E j i,r.F j i,length (r.measure j i)⟩

theorem at_zero (i : ℕ) : r.sample i 0 = r.z i :=
  r.b.core.extended.action.zero _ (r.hw.within (r.hz.base i)).1

theorem point (i : ℕ) {t : ℝ} (ht : t ∈ time) : r.sample i t ∈ r.frame.patch :=
  ⟨r.hz.point i ht,(r.hz.crit (fun _ => t) (fun _ => ht)).curved i⟩

theorem base (i : ℕ) : r.z i ∈ r.frame.patch :=
  r.at_zero i ▸ r.point i (t := 0) ⟨le_rfl,period_pos.le⟩

theorem positive (j i : ℕ) : 0 ≤ r.mass j i := Real.sqrt_nonneg _

theorem mode (i : ℕ) : (r.level 16 i).H = r.b.mode (r.z i) := by
  simp only [level,measure,ite_true]
  rfl

theorem mono (j n : ℕ) (h : j ≤ n) (i : ℕ) : r.mass j i ≤ r.mass n i := by
  have c (m) := (r.hw.continuous_jet (r.hz.base i) m).continuousOn (s := time)
  apply Orbit.mono (c j) (c n)
  intro t _
  rw [abs_of_nonneg (show 0 ≤ r.b.jetOrbit j (r.z i) t from jetNorm_nonneg _)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
  exact fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sU (i : ℕ) : r.frame.Smooth (r.U i) :=
  (r.hw.setting.varU_smooth _ _).mono fun _ hx => r.hw.within hx.1

theorem sV (i : ℕ) : r.frame.Smooth (r.V i) :=
  (r.hw.setting.varV_smooth _ _).mono fun _ hx => r.hw.within hx.1

theorem szed (i : ℕ) : r.frame.Smooth (r.zed i) := r.frame.prod (r.sU i) r.frame.sL

theorem sw (i : ℕ) : r.frame.Smooth (r.w i) := r.frame.prod (r.sV i) r.frame.sL

theorem sv (i : ℕ) : r.frame.Smooth (r.v i) := r.frame.prod (r.sV i) r.frame.sN

theorem iter {X : VF} (s : r.frame.Smooth X) {f : RF} (h : r.frame.Smooth f)
    (n : ℕ) : r.frame.Smooth ((D X)^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact r.frame.dir ih s

theorem slot_sm {f : RF} (h : r.frame.Smooth f) (j m : ℕ) :
    r.frame.Smooth (r.slot f j m) :=
  r.iter r.frame.sN (r.iter r.frame.sL h m) _

theorem tr_sm {f : RF} (h : r.frame.Smooth f) (j : ℕ) :
    r.frame.Smooth (r.tr f j) :=
  (r.slot_sm h j 0).add (r.slot_sm h j 2)

theorem cont {f : RF} (h : r.frame.Smooth f) (i : ℕ) : ContinuousOn (f ∘ r.sample i) time :=
  h.continuousOn.comp (r.b.core.extended.action.continuous_orbit
    (r.hw.within (r.hz.base i)).1).continuousOn (fun _ => r.point i)

theorem vel {f : RF} (h : r.frame.Smooth f) (i : ℕ) {t : ℝ} (ht : t ∈ time) :
    HasDerivAt (f ∘ r.sample i) (D r.b.K f (r.sample i t)) t :=
  (r.frame.df h (r.point i ht)).hasFDerivAt.comp_hasDerivAt _
    (r.b.core.extended.action.velocity _ (r.hw.within (r.hz.base i)).1 _)

theorem loop {f : RF} (h : r.frame.Smooth f) (i : ℕ) :
    Loop (f ∘ r.sample i) (deriv (f ∘ r.sample i)) := by
  have hp : r.sample i period = r.z i :=
    r.b.core.extended.action.period (r.hw.within (r.hz.base i)).1
  exact ⟨(r.cont (r.frame.dir h r.frame.sK) i).congr (fun _ ht => (r.vel h i ht).deriv),
    fun _ ht => (r.vel h i ht).differentiableAt.hasDerivAt,by simp only [Function.comp_apply,hp,r.at_zero]⟩

theorem loopE (j i : ℕ) : Loop (r.E j i) (deriv (r.E j i)) :=
  r.loop (r.tr_sm (r.szed i) _) i

theorem loopF (j i : ℕ) : Loop (r.F j i) (deriv (r.F j i)) :=
  r.loop (f := fun x => r.q (r.z i) * r.tr (r.w i) j x)
    (contDiffOn_const.mul (r.tr_sm (r.sw i) _)) i

/-- The only input about degrees 0 through 4 needed by this argument. -/
def Seed : Prop := r.mass 4 =o[atTop] r.mass 14

theorem high {C : ℝ} (seed : r.Seed) (p : Ladder r.mass r.level r.a r.k C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    r.b.mass (r.z i) ≤ C * r.b.mode (r.z i) ∧
    ∀ t ∈ time, IsMaxOn (r.b.modulus (r.z i)) time t →
      ∀ j : ℕ, 14 ≤ j → j ≤ 16 →
        r.mass j i ≤ C * r.mass (j+1) i * r.b.modulus (r.z i) t ^ 2 := by
  have d := Level.stepCost_pos p.pos
  refine ⟨4*Level.stepCost C,by positivity,?_⟩
  filter_upwards [p.drop seed 14 le_rfl (by decide),p.drop seed 15 (by decide) (by decide),
    p.drop seed 16 (by decide) le_rfl] with i l m h
  refine ⟨?_,?_⟩
  · rw [r.mode] at h
    exact h.1
  intro t _ top j lo hi
  have b : r.mass j i ≤ 4*Level.stepCost C * r.mass (j+1) i * r.a i^2 := by
    interval_cases j
    · exact l.2
    · exact m.2
    · exact h.2
  have e : r.a i ≤ r.b.modulus (r.z i) t := top (show (0 : ℝ) ∈ time from ⟨le_rfl,period_pos.le⟩)
  have a0 := p.shear i
  have m0 := r.positive (j+1) i
  exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 e 2) (by positivity))

end Run
end
end QS.CoreZero.Orbit
