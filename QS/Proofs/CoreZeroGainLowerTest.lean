module

public import QS.Proofs.CoreZeroGainTwoTests
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Pay the top harmonic projection with a single shear factor.
Every trace discarded at degree j+1 still comes with a small coefficient. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {j m : ℕ}

theorem cost_le (j) : (r.I j + r.R j) =O[sweep] r.rowCost j :=
  left (add_nonneg (r.pI _) (r.pR _)) (r.pU _)

theorem row_order (j) : r.rowCost j =O[sweep] r.orderCost j :=
  left (r.pRow _) (mul_nonneg r.pA (r.pU _))

theorem error_order (j) : r.I j =O[sweep] r.orderCost j :=
  (left (r.pI _) (r.pR _)).trans ((r.cost_le j).trans (r.row_order j))

theorem next_column (l : 4 ≤ j) :
    (r.localShear*r.input (j+1)) =O[sweep] r.orderCost j := by
  have q := right (r.pRow j) (mul_nonneg r.pA (r.pU (j+1)))
  have k := ((r.input_size _).1.trans (r.bInput (by omega : 3 ≤ j+1))).trans (r.bJ _)
  have d : ((r.localShear-r.lambda)*r.input (j+1)) =O[sweep] (r.I j * (1:Sig)) :=
    (r.lambda_move _).mul k
  rw [mul_one,sub_mul] at d
  have e := (prodC r.lambda_size (r.input_size _)).1.trans q
  simpa only [Pi.sub_apply,Pi.add_apply,sub_add_cancel] using!
    (d.trans (r.error_order _)).add e

theorem soft_trace {c : Sig} (k : c =O[sweep] r.S) (e : m+2 ≤ j+1) :
    Soft (c*Δ (r.u' (j+1)) m) (r.orderCost j) (r.J j) := by
  have t := prod k (r.harmonicU (j+1) m e)
  have v : Soft (r.S*r.I (j+1)) (r.orderCost j) (r.J j) := by
    change Soft (r.S*(r.J j+seq (r.mass 4))) _ _
    rw [mul_add]
    exact (Soft.of_o (tiny_times r.tS (isBigO_refl _ _))).add
      (Soft.of_O (times ((r.M_I j).trans (r.error_order _)) r.bS))
  exact v.pre t

theorem forcing (l : 4 ≤ j) (e : m ≤ 1) :
    Soft (r.strain (r.u' (j+1)) m) (r.orderCost j) (r.J j) := by
  have t : sizeC (r.localShear*r.input (j+1)) =O[sweep] r.orderCost j :=
    (r.next_column l).norm_left
  have a : r.ai =O[sweep] r.S := r.smallNL.add r.smallLN
  have both : Soft (Δ (r.strain (r.u' (j+1))) m) (r.orderCost j) (r.J j) := by
    rw [r.strain_shift]
    exact (r.soft_trace (r.smallNN.sub r.smallLL) (by omega)).add (r.soft_trace a (by omega))
  have high : Soft (r.strain (r.u' (j+1)) (m+2)) (r.orderCost j) (r.J j) := by
    interval_cases m
    · have w := (re_cost _).trans t
      rw [r.shear_re] at w
      exact Soft.of_O w
    have w := (im_cost _).trans t
    rw [r.shear_im] at w
    have u := (r.soft_trace a (by omega : 2+2 ≤ j+1)).sub (Soft.of_O w)
    rw [sub_sub_cancel] at u
    exact u
  have k := both.sub high
  rwa [Δ,add_sub_cancel_right] at k

variable {r}

theorem Seventh.lower (h : r.Seventh j) (k : r.Complete j) :
    Soft (r.pairV j) (r.orderCost j) (r.J j) := by
  have l := k.high
  obtain ⟨c,hc,row⟩ := h
  have low (m) (e : m ≤ 1) : Soft (r.v' j m) (r.orderCost j) (r.J j) := by
    have y := ((row m e).scale (r.row_order _)).sub (r.forcing (by omega) e)
    rw [add_sub_cancel_left] at y
    exact y.pre (cancel_cost hc (isBigO_refl _ _))
  have a : Δ (r.v' j) 0 =O[sweep] r.orderCost j := by
    refine parts (IsBigO.trans (k.h.traceV (by omega)) (r.error_order _)) ?_
    have w := (r.Z_R j).trans ((right (r.pI j) (r.pR j)).trans (r.cost_le j))
    exact (times (w.trans (r.row_order j)) r.bκ).neg_left
  have x := (Soft.of_O a).sub (low 0 (by decide))
  have y := (Soft.of_O ((k.h.zeroV le_rfl (by omega)).trans (r.error_order j))).sub
    (low 1 le_rfl)
  rw [Δ,add_sub_cancel_left] at x y
  exact x.pair y

end Run


end
end QS.CoreZero.Orbit
