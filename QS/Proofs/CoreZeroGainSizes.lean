module

public import QS.Proofs.CoreZeroGainSignal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Sizes used before integration. We keep M₄ in the local error at
every order so that the next-degree estimate charges only J and M₄. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def A := seq r.a
def K := seq r.k
def S := seq r.σ
def J (j : ℕ) := signal (r.jets j)
def I (j : ℕ) := r.J (j-1) + seq (r.mass 4)
def H (j : ℕ) := signal (r.measure j)
def R (j : ℕ) := signal (r.reals j)
def Z (j : ℕ) := signal (r.E j)
def Wt (j : ℕ) := signal (r.F j)
def prime (f : ℕ → Wave) := signal (fun i => deriv (f i))

theorem pA : 0 ≤ r.A := fun _ => r.a_nonneg _
theorem pK : 0 ≤ r.K := fun _ => r.k_nonneg _
theorem pS : 0 ≤ r.S := fun _ => r.s_nonneg _
theorem pJ (j) : 0 ≤ r.J j := fun _ => r.jets_pos _ _ _
theorem pM : 0 ≤ seq (r.mass 4) := fun _ => r.positive _ _
theorem pI (j) : 0 ≤ r.I j := add_nonneg (r.pJ _) r.pM
theorem pH (j) : 0 ≤ r.H j := fun _ => r.measure_pos _ _ _
theorem pR (j) : 0 ≤ r.R j := fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem pLower (j) : 0 ≤ signal (r.lower j) := fun _ => r.lower_pos _ _ _

theorem incI {j} (h : 5 ≤ j) : r.I j ≤ signal (r.lower j) :=
  fun x => add_le_add le_rfl (r.mono _ _ (by omega) x.1)

theorem M_I (j) : seq (r.mass 4) =O[sweep] r.I j :=
  right (r.pJ _) r.pM

theorem J_I (j) : r.J j =O[sweep] r.I (j+1) :=
  left (r.pJ _) r.pM

theorem Z_R (j) : r.Z j =O[sweep] r.R j :=
  smaller fun _ => le_add_of_nonneg_right (abs_nonneg _)

theorem W_R (j) : r.Wt j =O[sweep] r.R j :=
  smaller fun _ => le_add_of_nonneg_left (abs_nonneg _)

theorem bJ (j) : r.J j =O[sweep] (1:Sig) := by
  obtain ⟨C,k⟩ := r.jets_bound j
  apply IsBigO.of_bound C
  apply Cylinder.whole_period.mpr
  filter_upwards [k] with i hi t _
  rw [Real.norm_of_nonneg (r.pJ j (i,t)),Pi.one_apply,norm_one,mul_one]
  exact hi t

theorem tS : Tendsto r.S sweep (𝓝 0) :=
  r.sigma_vanish.comp (show Tendsto Prod.fst sweep atTop from tendsto_fst)

theorem tA : Tendsto r.A sweep (𝓝 0) :=
  (left r.pA r.pK).trans_tendsto r.tS

theorem bS : r.S =O[sweep] (1:Sig) := by
  apply IsBigO.of_bound 1
  filter_upwards [r.tS.eventually (gt_mem_nhds zero_lt_one)] with x hx
  rw [Real.norm_of_nonneg (r.pS x),Pi.one_apply,norm_one,one_mul]
  exact hx.le

theorem bK : r.K =O[sweep] (1:Sig) := (right r.pA r.pK).trans r.bS
theorem bA : r.A =O[sweep] (1:Sig) := (left r.pA r.pK).trans r.bS

def nextCost (j) := r.I j + r.R j + r.A^2 * r.J (j+1)
def nextLoss (j) := r.J j + r.S*r.K*|r.Z (j+1)|

theorem posNC (j) : 0 ≤ r.nextCost j := add_nonneg (add_nonneg (r.pI _) (r.pR _))
  (mul_nonneg (fun x => sq_nonneg (r.A x)) (r.pJ _))

theorem posNL (j) : 0 ≤ r.nextLoss j :=
  add_nonneg (r.pJ _) (mul_nonneg (mul_nonneg r.pS r.pK) (abs_nonneg _))

/-- All rows are in undivided form, on one product filter. -/
structure Local (j : ℕ) : Prop where
  full : (r.J j) =O[sweep] (r.I j + r.H j + r.R j)
  shear : (r.A^2*r.H j) =O[sweep] (r.I j)
  trace : (r.K^2*r.Z j) =O[sweep] (r.I j)
  linear : ∃ u : Seq, (r.K*r.Wt j + seq u*r.Z j) =O[sweep] (r.I j + r.K*r.S*r.J j)
  first : (prime (r.E j) - r.Wt j) =O[sweep] (r.I j + r.S*r.J j)

structure Extra (j : ℕ) : Prop where
  second : Soft (prime (r.F j)) (r.I j) (r.nextLoss j)
  lift : Soft (r.H j) (r.nextCost j) (r.J j)

end Run

end
end QS.CoreZero.Orbit
