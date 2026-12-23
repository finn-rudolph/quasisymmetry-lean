module

public import QS.Proofs.CoreZeroGainCommutation
public import QS.Proofs.CoreZeroGainSizes
import QS.Proofs.CoreVariationRows
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Joint smoothness and derivative costs of the scalar components of
the variations. All differential operators keep the fit fixed. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def vec (k : Fin 3 ⊕ Fin 3) : Field := fun z => pairComp (r.b.departure z) (r.b.second z) k
def phi : Field := fun z => varu r.b.B r.b.K r.b.p (fitOrigin r.b.K z) (fitAxis r.b.K z)
def psi : Field := fun z => dot (r.b.departure z) r.L
def chi : Field := fun z => dot (r.b.second z) r.N
def eta : Field := fun z => dot (r.b.second z) r.L

theorem smFit : r.Sm (fit r.b.K) :=
  (⟨r.b,r.W,r.hw⟩ : Cylinder.Patch).smoothBase.1.mono fun _ h => ⟨h.1.1,r.hw.within h.2.1⟩

theorem smDeparture : r.Sm r.b.departure := by
  have a := r.fixed_sm r.frame.sA
  have n : ∀ p ∈ r.area, Function.uncurry (fixed r.frame.A) p ≠ 0 := fun _ hp =>
    r.frame.A_ne hp.2
  exact (((((r.fixed_sm r.frame.sB).inner ℝ r.smFit).div a n).smul
    (r.fixed_sm r.frame.sK)).sub r.smFit)

theorem smSecond : r.Sm r.b.second := by
  have m : r.Sm (fun z _ => fitAxis r.b.K z) :=
    r.hw.axis.comp contDiffOn_fst (fun _ hp => hp.1.1)
  exact (((r.sm_d (r.fixed_sm r.frame.sB)).clm_apply r.smFit).sub
    (contDiffOn_cross m (r.fixed_sm r.frame.sB))).congr fun _ _ => varV_eq _ _ _ _

theorem smVec (k) : r.Sm (r.vec k) := by
  cases k with
  | inl i => exact r.sm_coord r.smDeparture i
  | inr i => exact r.sm_coord r.smSecond i

theorem monoJ {n m} (h : n ≤ m) : r.J n =O[sweep] r.J m := by
  apply under (r.pJ n)
  intro x
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
  exact fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The number of spatial derivatives charged above the testing order. -/
def Order (m : ℕ) (f : Field) : Prop := ∀ n, r.Jet (r.J (n+m)) n f

theorem ordVec (k) : r.Order 0 (r.vec k) := by
  intro n
  refine ⟨r.smVec k,?_⟩
  intro l hl
  exact smaller fun _ => abs_pds_le_jetNorm l hl k _

namespace Order

variable {r} {m n : ℕ} {f g : Field}

theorem sm (h : r.Order m f) : r.Sm f := (h 0).sm

theorem eq (h : r.Order m f) (s : r.Sm g) (e : r.same f g) : r.Order m g :=
  fun n => (h n).eq s e

theorem add (h : r.Order m f) (k : r.Order m g) : r.Order m (f+g) :=
  fun n => (h n).add (k n)

theorem sub (h : r.Order m f) (k : r.Order m g) : r.Order m (f-g) :=
  fun n => (h n).sub (k n)

theorem mul (h : r.Order m f) (s : r.Sm g) : r.Order m (g*f) :=
  fun n => (h n).mul s

theorem raise (h : r.Order m f) (l : m ≤ n) : r.Order n f :=
  fun j => (h j).scale (r.monoJ (Nat.add_le_add_left l j))

theorem move (h : r.Order m f) {X : Vector} (s : r.Sm X) :
    r.Order (m+1) (Orbit.move X f) :=
  fun n => ((h (n+1)).move s).scale (r.monoJ (by omega))

theorem step (h : r.Order m f) (i) : r.Order (m+1) (diff i f) :=
  fun n => ((h (n+1)).step i).scale (r.monoJ (by omega))

theorem base (h : r.Order m f) : r.Cost (r.J m) f :=
  (h 0).base.scale (r.monoJ (by omega))

theorem below (h : r.Order m f) (n : ℕ) :
    r.Below (r.I (n+m)) n f :=
  ⟨h.sm,fun l hl => (h l).scale ((r.monoJ (show l+m ≤ n+m-1 by omega)).trans
    (left (r.pJ _) r.pM))⟩

end Order

theorem ordDot {X Y : Vector} (s : r.Sm X) (d : r.Sm Y)
    (h : ∀ i : Fin 3, r.Order 0 (fun z x => X z x i)) :
    r.Order 0 (fun z => dot (X z) (Y z)) := by
  have a (i) := (h i).mul (r.sm_coord d i)
  refine (((a 0).add (a 1)).add (a 2)).eq (s.inner ℝ d) ?_
  intro z _ x _
  simp only [dot,inner_eq_sum3,Pi.add_apply,Pi.mul_apply]
  ring

theorem ordZ : r.Order 0 r.psi :=
  r.ordDot r.smDeparture (r.fixed_sm r.frame.sL) fun i => r.ordVec (.inl i)

theorem ordV : r.Order 0 r.chi :=
  r.ordDot r.smSecond (r.fixed_sm r.frame.sN) fun i => r.ordVec (.inr i)

theorem ordW : r.Order 0 r.eta :=
  r.ordDot r.smSecond (r.fixed_sm r.frame.sL) fun i => r.ordVec (.inr i)

theorem ordU : r.Order 0 r.phi := by
  have s := r.fixed_sm r.frame.sPressure
  have a (i) := (r.ordVec (.inl i)).mul (r.sm_diff s i)
  refine (((a 0).add (a 1)).add (a 2)).eq ((r.sm_d s).clm_apply r.smDeparture) ?_
  intro z _ x _
  change pd 0 r.frame.pressure x * r.b.departure z x 0 +
    pd 1 r.frame.pressure x * r.b.departure z x 1 +
    pd 2 r.frame.pressure x * r.b.departure z x 2 =
    fderiv ℝ r.frame.pressure x (r.b.departure z x)
  rw [fderiv_eq_sum_pd,Fin.sum_univ_three]
  ring

end Run

end
end QS.CoreZero.Orbit
