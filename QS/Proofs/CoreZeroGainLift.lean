module

public import QS.Proofs.CoreZeroGainResponse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Transfer the shear gains through the exact measurement. The only
next-order pressure term charged is shear times the next u column. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

theorem Soft.compose {f a b c : Sig} (h : Soft f b c) (k : Soft b a c) :
    Soft f a c := by
  obtain ⟨C,p,h⟩ := h
  obtain ⟨D,q,k⟩ := k
  refine ⟨C*D,mul_pos p q,fun ε he => ?_⟩
  filter_upwards [h (ε/2) (by positivity),k (ε/2/C) (by positivity)] with x hx kx
  refine hx.trans ((add_le_add (mul_le_mul_of_nonneg_left kx p.le) le_rfl).trans
    (le_of_eq ?_))
  rw [mul_add,← mul_assoc C (ε/2/C),mul_div_cancel₀ _ p.ne']
  ring

theorem tiny_times {f g a : Sig} (p : Tendsto f sweep (𝓝 0)) (h : g =O[sweep] a) :
    (f*g) =o[sweep] a := by
  have k : f =o[sweep] (1:Sig) := (isLittleO_one_iff ℝ).mpr p
  have b : (f*g) =o[sweep] ((1:Sig)*a) := k.mul_isBigO h
  rwa [one_mul] at b

theorem over_sum {f g a : Sig} (h : f =O[sweep] a) (k : g =O[sweep] a) :
    (f+g) =O[sweep] a := h.add k

theorem extend_sum {f g c a : Sig} (p : f =O[sweep] a) (q : g =O[sweep] a)
    (h : c =O[sweep] (f+g)) : c =O[sweep] a := h.trans (over_sum p q)

namespace Run

variable (r : Run) {j : ℕ}

def orderCost (j) := r.I j + r.R j + r.pairU j + r.A*r.pairU (j+1)

theorem sqA : 0 ≤ r.A^2 := fun x => sq_nonneg (r.A x)
theorem bAA : (r.A^2) =O[sweep] (1:Sig) := by rw [sq]; exact times r.bA r.bA

theorem baseNC (j) : (r.I j+r.R j) =O[sweep] r.nextCost j :=
  left (add_nonneg (r.pI _) (r.pR _)) (mul_nonneg r.sqA (r.pJ _))

theorem lowNC (j) : r.I j =O[sweep] r.nextCost j :=
  (left (r.pI _) (r.pR _)).trans (r.baseNC j)

theorem highNC (j) : (r.A^2*r.J (j+1)) =O[sweep] r.nextCost j :=
  right (add_nonneg (r.pI _) (r.pR _)) (mul_nonneg r.sqA (r.pJ _))

theorem lower_next (j) : Soft (r.A*r.I (j+1)) (r.nextCost j) (r.J j) := by
  change Soft (r.A*(r.J j+seq (r.mass 4))) _ _
  rw [mul_add]
  exact (Soft.of_o (tiny_times r.tA (isBigO_refl _ _))).add
    (Soft.of_O (times ((r.M_I j).trans (r.lowNC _)) r.bA))

theorem charge_next (l : 3 ≤ j) (h : r.Response (j+1)) :
    Soft (r.A*r.pairU (j+1)) (r.nextCost j) (r.J j) := by
  have m := prod (isBigO_refl r.A sweep) (h.one (by omega))
  rw [mul_add r.A,← mul_assoc r.A r.A,← sq] at m
  have k := (prod (isBigO_refl (r.A^2) sweep) (r.bOutput (j := j+1) (by omega))).trans
    (r.highNC _)
  exact ((r.lower_next j).add (Soft.of_O k)).pre m

theorem charge_now (l : 3 ≤ j) (h : r.Response j) :
    Soft (r.pairU j) (r.nextCost j) (r.J j) :=
  ((Soft.of_O (r.lowNC _)).add (Soft.of_o (tiny_times r.tA (r.bOutput l)))).pre (h.one l)

theorem charge_order (l : 3 ≤ j) (h : r.Response j) (k : r.Response (j+1)) :
    Soft (r.orderCost j) (r.nextCost j) (r.J j) :=
  ((Soft.of_O (r.baseNC j)).add (r.charge_now l h)).add (r.charge_next l k)

theorem lifting (l : 3 ≤ j) (c : Cycle (r.I j) (r.top r.chi j) j)
    (h : r.Response j) (k : r.Response (j+1))
    (u : Soft (r.pairV j) (r.orderCost j) (r.J j)) :
    Soft (r.H j) (r.nextCost j) (r.J j) :=
  ((Soft.of_O (r.lowNC _)).add (u.compose (r.charge_order l h k))).pre (r.H_alt c)

theorem square (l : 3 ≤ j) (c : Cycle (r.I j) (r.top r.chi j) j) (h : r.Response j) :
    (r.A^2*r.H j) =O[sweep] r.I j := by
  have e := prod (isBigO_refl (r.A^2) sweep) (r.H_alt c)
  rw [mul_add] at e
  exact extend_sum (times (isBigO_refl _ _) r.bAA) (h.two l) e

def budgetJ (j) := r.I j + r.H j + r.R j

theorem I_budget (j) : r.I j =O[sweep] r.budgetJ j :=
  (left (r.pI _) (r.pH _)).trans (left (add_nonneg (r.pI _) (r.pH _)) (r.pR _))

theorem R_budget (j) : r.R j =O[sweep] r.budgetJ j :=
  right (add_nonneg (r.pI _) (r.pH _)) (r.pR _)

theorem V_budget (c : Cycle (r.I j) (r.top r.chi j) j) : r.pairV j =O[sweep] r.budgetJ j :=
  (r.alt_H c).trans (left (add_nonneg (r.pI _) (r.pH _)) (r.pR _))

theorem U_budget (l : 3 ≤ j) (c : Cycle (r.I j) (r.top r.chi j) j) (h : r.Response j) :
    r.pairU j =O[sweep] r.budgetJ j :=
  extend_sum (r.I_budget j) (times (r.V_budget c) r.bA) (h.one l)

end Run

end
end QS.CoreZero.Orbit
