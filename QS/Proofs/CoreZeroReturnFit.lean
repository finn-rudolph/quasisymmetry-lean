module

public import QS.Proofs.CoreZeroCap
public import QS.Proofs.CoreZeroConsequence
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

/-! The square estimate in cylindrical slots implies the required ordinary spatial estimate through
order five. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


open Background CoreVariation

namespace Motion.Coordinates

variable {q : Basis} {m : Motion q} {b : Background} {g k : Field} {W : Set E3}

theorem uniformBound (c : m.Coordinates b) (s : m.Good b 11 2) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ v in nearTube b, ∀ j : ℕ, j ≤ 5 → ∀ l : Fin j → Fin 3,
      ∀ i : Fin 3, |deltaPartial b i (List.ofFn l) (sample b v)| ≤ C * weight b v := by
  have single (j : ℕ) (le : j ≤ 5) (l : Fin j → Fin 3) (i : Fin 3) :
      ∀ᶠ C : ℝ in atTop, ∀ᶠ v in nearTube b,
        |deltaPartial b i (List.ofFn l) (sample b v)| ≤ C * weight b v := by
    have h := ((c.partials i (List.ofFn l)).higher (by simp; omega : 2*(List.ofFn l).length ≤ 11)).cap c.inc s
    obtain ⟨d,e⟩ := h.bound
    filter_upwards [eventually_ge_atTop d] with C hC
    filter_upwards [e] with v hv
    have p : 0 ≤ weight b v := sq_nonneg _
    rw [Real.norm_of_nonneg p] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hC p)
  simp only [← mem_Iic, eventually_all_finite (finite_Iic (5:ℕ)),eventually_all]
  exact single

theorem smallFit (c : m.Coordinates b) (h : m.Laws b g k) (hw : b.Ready W) :
    b.SmallFit W := by
  obtain ⟨C,cp,e⟩ := ((eventually_gt_atTop 0).and
    (c.uniformBound (h.square (by decide) ⟨5,rfl⟩))).exists
  have a := (approach b).eventually (eventually_mem_set.mpr (q.op.mem_nhdsSet.mpr c.inc))
  have r := (eventually_prod_principal_iff.mp (e.and a)).and
    (eventually_mem_set.mpr (hw.open_fit.mem_nhdsSet.mpr hw.around))
  obtain ⟨V,op,sub,inc⟩ := mem_nhdsSet_iff_exists.mp r
  refine ⟨V,op,sub,fun z hz => (inc hz).2,3^6*C,by positivity,?_⟩
  intro z hz t ht j le
  have k := (inc hz).1 t ht
  have pos : 0 ≤ weight b (z,t) := sq_nonneg _
  have sm : ContDiffOn ℝ ∞ (b.K - fit b.K z) b.U :=
    b.core.extended.action.generator_smooth.sub (contDiff_rot _ _).contDiffOn
  have p := norm_deriv_le b.fill.equilibrium.isOpen sm (c.sub _ k.2)
    (mul_nonneg cp.le pos) (k.1 j le)
  refine p.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show j+1 ≤ 6 by omega)) cp.le) pos

end Motion.Coordinates

end

end QS.CoreZero.Cylinder
