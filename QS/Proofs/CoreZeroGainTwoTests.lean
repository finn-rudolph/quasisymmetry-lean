module

public import QS.Proofs.CoreZeroGainPaired
public import QS.Proofs.CoreZeroGainAssemble
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Two tests serve as a homogeneous equation in degree j+1
and a forced equation in degree j. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Soft

variable {a b c f g : Sig}

theorem lower (h : Soft f a b) (p : a =O[sweep] c) (q : b =O[sweep] c) :
    f =O[sweep] c := by
  obtain ⟨C,pc,h⟩ := h
  obtain ⟨D,_,k⟩ := q.exists_pos
  obtain ⟨E,_,t⟩ := p.exists_pos
  apply IsBigO.of_bound (C*E+D)
  filter_upwards [h 1 zero_lt_one,k.bound,t.bound] with x hx kx tx
  rw [one_mul] at hx
  rw [add_mul,mul_assoc]
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left tx pc.le) kx)

theorem sub (h : Soft f a b) (k : Soft g a b) : Soft (f-g) a b := by
  rw [sub_eq_add_neg]
  exact h.add (k.pre (isBigO_refl _ _).neg_left)

theorem pair (h : Soft f a b) (k : Soft g a b) : Soft (weight f g) a b := by
  have t (v : Sig) : (fun x => |v x|) =O[sweep] v := by
    simpa only [Real.norm_eq_abs] using (isBigO_refl v sweep).norm_left
  exact (h.pre (t f)).add (k.pre (t g))

end Soft

namespace Run

variable (r : Run) {j m : ℕ}

def rowCost (j) := r.I j + r.R j + r.pairU j

def Seventh (j : ℕ) : Prop :=
  ∃ l : Sig, l =Θ[sweep] (1:Sig) ∧ ∀ m, m ≤ 1 →
    Soft (r.strain (r.u' (j+1)) m + l*r.v' j m) (r.rowCost j) (r.J j)

theorem pRow (j) : 0 ≤ r.rowCost j :=
  add_nonneg (add_nonneg (r.pI _) (r.pR _)) (r.pU _)

theorem bR (l : 2 ≤ j) : r.R j =O[sweep] r.J j := by
  change weight (r.Z j) (r.Wt j) =O[sweep] _
  rw [r.traceW]
  exact weight_of (r.bZ l) (times (r.bRaw l) r.q_unit.1)

theorem row_lower (l : 3 ≤ j) : r.rowCost j =O[sweep] r.I (j+1) :=
  over_sum (over_sum (over_sum ((r.monoJ (Nat.sub_le j 1)).trans (r.J_I _))
    (r.M_I _)) ((r.bR (by omega)).trans (r.J_I _))) ((r.bInput l).trans (r.J_I _))

theorem shear_re (j) : re (r.localShear*r.input j) = r.strain (r.u' j) 2 := by
  funext v
  rw [r.shear_pack]
  simp [re,input,pack,strain,u']

theorem shear_im (j) : im (r.localShear*r.input j) =
    r.ai*Δ (r.u' j) 2 - r.strain (r.u' j) 3 := by
  funext v
  rw [r.shear_pack]
  simp [im,input,pack,strain,Δ,u']
  ring

theorem strain_shift (j m) : Δ (r.strain (r.u' j)) m =
    r.ar*Δ (r.u' j) m + r.ai*Δ (r.u' j) (m+1) := by
  unfold Δ strain
  ring

variable {r}

theorem Seventh.higher (h : r.Seventh j) (l : 4 ≤ j) : r.Tested (j+1) := by
  obtain ⟨c,hc,row⟩ := h
  have u := r.harmonicU (j+1)
  have step (m) (e : m ≤ 1) : r.strain (r.u' (j+1)) (m+2) =O[sweep] r.I (j+1) := by
    have k := (row m e).lower (r.row_lower (by omega)) (r.J_I _)
    have v := times ((r.ordV.at_top (by omega : m ≤ j)).trans (r.J_I _)) hc.1
    rw [add_comm] at k
    apply remove_cost (remove_cost v k)
    change Δ (r.strain (r.u' (j+1))) m =O[sweep] _
    rw [r.strain_shift]
    exact (times (u m (by omega)) r.boundedAr).add (times (u (m+1) (by omega)) r.boundedAi)
  refine ⟨by omega,u,?_⟩
  have k : (r.localShear*r.input (j+1)) =Θ[sweep] sizeC (r.localShear*r.input (j+1)) :=
    IsTheta.of_norm_eventuallyEq (EventuallyEq.refl _ _)
  refine k.1.trans (complex_cost ?_ ?_)
  · rw [r.shear_re]
    exact step 0 (by decide)
  rw [r.shear_im]
  exact (times (u 2 (by omega)) r.boundedAi).sub (step 1 le_rfl)

end Run


end
end QS.CoreZero.Orbit
