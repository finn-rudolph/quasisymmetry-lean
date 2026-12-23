module

public import QS.Proofs.CoreZeroGainExtract
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! First-order remainders are differentiated once more. They may
then contain two derivatives of u, which cost only the harmonic pair
and lower jets. Track this property before differentiating. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem I_row (j) : r.I j =O[sweep] r.rowCost j :=
  (left (r.pI _) (r.pR _)).trans (r.cost_le j)

theorem U_row (j) : r.pairU j =O[sweep] r.rowCost j :=
  right (add_nonneg (r.pI _) (r.pR _)) (r.pU _)

theorem pressure_cost {j} (l : 4 ≤ j) : r.Jet (r.rowCost j) j r.phi := by
  apply r.ordU.ambient (r.I_row j) _ r.ordDU
  intro m e
  have t (i) (k : i+2 ≤ j) := (r.harmonicU j i k).trans (r.I_row j)
  exact from_trace _ (t 0 (by omega)) (fun _ p q =>
    recover_pair _ (r.U_row j) (fun i _ => t i) (by omega) p q) (by omega) e

def Paid (n : ℕ) (f : Field) : Prop :=
  ∀ i, 4 ≤ i+n → r.Jet (r.rowCost (i+n)) i f

structure Mild (n : ℕ) (f : Field) : Prop where
  ord : r.Order n f
  rate : r.Paid (n+1) (r.d f)

variable {r} {f g : Field} {n m : ℕ} {X : VF}

theorem Order.paid (h : r.Order m f) (l : m < n) : r.Paid n f :=
  fun i _ => (h i).scale (((r.monoJ (by omega : i+m ≤ i+n-1)).trans
    (left (r.pJ _) r.pM)).trans (r.I_row _))

theorem Paid.dir (h : r.Paid n f) (s : r.frame.Smooth X) : r.Paid (n+1) (act X f) := by
  intro i l
  have a := (h (i+1) (by omega)).act s
  rwa [show i+1+n = i+(n+1) by omega] at a

theorem paidU (r : Run) : r.Paid 0 r.phi := fun _ l => r.pressure_cost l

namespace Mild

theorem sm (h : r.Mild n f) : r.Sm f := h.ord.sm

theorem eq (h : r.Mild n f) (s : r.Sm g) (e : r.same f g) : r.Mild n g :=
  ⟨h.ord.eq s e,fun _ l => (h.rate _ l).eq (smAct r.frame.sB s) (eq_act e _)⟩

theorem add (h : r.Mild n f) (k : r.Mild n g) : r.Mild n (f+g) :=
  ⟨h.ord.add k.ord,fun _ l => ((h.rate _ l).add (k.rate _ l)).eq
    (smAct r.frame.sB (f := f+g) (h.sm.add k.sm)) fun _ hz =>
      (r.act_add _ h.sm k.sm _ hz).symm⟩

theorem sub (h : r.Mild n f) (k : r.Mild n g) : r.Mild n (f-g) :=
  ⟨h.ord.sub k.ord,fun _ l => ((h.rate _ l).sub (k.rate _ l)).eq
    (smAct r.frame.sB (f := f-g) (h.sm.sub k.sm)) fun _ hz =>
      (r.act_sub _ h.sm k.sm _ hz).symm⟩

theorem mul (h : r.Mild n f) (p : r.Sm g) : r.Mild n (g*f) := by
  refine ⟨h.ord.mul p,fun i l => ?_⟩
  have k := (h.ord.paid (Nat.lt_succ_self n) i l).mul (smAct r.frame.sB p)
  exact (((h.rate i l).mul p).add k).eq (smAct r.frame.sB (f := g*f) (p.mul h.sm))
    fun _ hz => (r.act_mul _ p h.sm _ hz).symm

theorem raise (h : r.Mild m f) (l : m < n) : r.Mild n f :=
  ⟨h.ord.raise l.le,(h.ord.act r.frame.sB).paid (by omega)⟩

theorem step (h : r.Mild n f) (s : r.frame.Smooth X) : r.Mild (n+1) (act X f) := by
  refine ⟨h.ord.act s,fun i l => ?_⟩
  have a := h.rate.dir s i l
  have b := (h.ord.act (r.frame.sBracket r.frame.sB s)).paid (Nat.lt_succ_self _) i l
  refine (a.add b).eq (smAct r.frame.sB (smAct s h.sm)) ?_
  intro z hz x hx
  exact (sub_eq_iff_eq_add'.mp
    (r.frame.commute r.frame.sB s (r.section_sm h.sm hz) hx)).symm

end Mild

theorem Order.mild (h : r.Order m f) (l : m < n) : r.Mild n f :=
  ⟨h.raise l.le,(h.act r.frame.sB).paid (by omega)⟩

theorem Order.magnetic (h : r.Order 0 f) (e : r.Order 0 (r.d f+Orbit.act X r.phi))
    (s : r.frame.Smooth X) : r.Mild 0 f := by
  refine ⟨h,fun i l => ?_⟩
  have a := (e.paid (by decide : 0 < 1) i l).sub ((r.paidU.dir s) i l)
  rwa [add_sub_cancel_right] at a

theorem mildU (r : Run) : r.Mild 0 r.phi := ⟨r.ordU,r.ordDU.paid (by decide)⟩
theorem mildZ (r : Run) : r.Mild 0 r.psi := ⟨r.ordZ,r.ordDZ.paid (by decide)⟩
theorem mildV (r : Run) : r.Mild 0 r.chi := r.ordV.magnetic r.ordDV r.frame.sN
theorem mildW (r : Run) : r.Mild 0 r.eta := r.ordW.magnetic r.ordDW r.frame.sL

end Run


end
end QS.CoreZero.Orbit
