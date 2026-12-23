module

public import QS.Defs.RankOneRows
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The moving zero-state arc of `TransverseKernelRigidity`. Its squared curvature is
`1 + l²`, and the logarithmic derivative of curvature equals the tilt.
We use `r = 1/K` throughout the disk calculation. -/

@[expose] public section

namespace QS.TransverseKernelRigidityWitness

open RankOne Pressure
open scoped ContDiff

noncomputable section

def arc : Data where
  c := {
    h := 0, b := 1, a₃ := 0, d₃ := 0, e := 2, j := 0
    higher := fun i j => if i = 2 ∧ j = 2 then 1 / 2 else 0
    I := 0, P := 0, P₁ := 0, A₁ := 0 }
  k := fun l => Real.sqrt (1 + l ^ 2)
  τ := fun l => -1 / (1 + l ^ 2)
  s := fun l => l / (1 + l ^ 2)
  f := fun _ _ => 0

def r (l : ℝ) : ℝ := (arc.K l)⁻¹

theorem inV : arc.c.InV := by
  norm_num [Profile.InV, arc]

private theorem denominator (l : ℝ) : 0 < 1 + l ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg l)

theorem K_eq (l : ℝ) : arc.K l = 1 + l ^ 2 := Real.sq_sqrt (denominator l).le

theorem K_pos (l : ℝ) : 0 < arc.K l := (K_eq l).symm ▸ denominator l

theorem regular : arc.RegularOn Set.univ := by
  have h : ContDiff ℝ ∞ (fun l : ℝ => 1 + l ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hn := fun l => (denominator l).ne'
  exact ⟨isOpen_univ, fun l _ => Real.sqrt_pos.2 (denominator l),
    (h.sqrt hn).contDiffOn, (contDiff_const.div h hn).contDiffOn,
    (contDiff_id.div h hn).contDiffOn, fun hb => (one_ne_zero hb).elim⟩

private theorem hasDen (l : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * l) l := by
  simpa using (((hasDerivAt_id' l).pow 2).const_add 1)

theorem deriv_k (l : ℝ) : deriv arc.k l = l / arc.k l := by
  rw [show arc.k = fun x => Real.sqrt (1 + x ^ 2) from rfl,
    ((hasDen l).sqrt (denominator l).ne').deriv]
  ring

theorem k_moving (l : ℝ) (hl : 0 < l) : 0 < deriv arc.k l := by
  rw [deriv_k]
  exact div_pos hl (regular.positive l trivial)

theorem log_deriv : arc.L₀ = arc.s := by
  funext l
  rw [Data.L₀, deriv_k, div_div, ← sq, ← Data.K, K_eq]
  rfl

theorem torsion (l : ℝ) : arc.τ l = -r l := by
  rw [r, K_eq, ← one_div, ← neg_div]
  rfl

theorem hasTilt (l : ℝ) : HasDerivAt arc.s (r l ^ 2 - arc.s l ^ 2) l := by
  have h : HasDerivAt arc.s ((1 * (1 + l ^ 2) - l * (2 * l)) / (1 + l ^ 2) ^ 2) l :=
    (hasDerivAt_id' l).div (hasDen l) (denominator l).ne'
  convert h using 1
  rw [r, K_eq, show arc.s l = l / (1 + l ^ 2) from rfl]
  field_simp [(denominator l).ne']
  ring

theorem hasReciprocal (l : ℝ) : HasDerivAt r (-2 * arc.s l * r l) l := by
  have he : r = fun x : ℝ => (1 + x ^ 2)⁻¹ := by funext x; rw [r, K_eq]
  rw [he]
  convert (hasDen l).inv (denominator l).ne' using 1
  rw [show arc.s l = l / (1 + l ^ 2) from rfl]
  field_simp [(denominator l).ne']

theorem riccati : arc.RiccatiOn Set.univ := by
  intro l _
  rw [(hasTilt l).deriv, torsion, show arc.c.h = 0 from rfl,
    show arc.c.b = 1 from rfl, show arc.c.I = 0 from rfl, r]
  ring

theorem zero_state (l : ℝ) : arc.G l = 0 := by
  rw [Data.G, Data.pD, Data.X, Data.T, log_deriv, torsion,
    show arc.c.b = 1 from rfl, show arc.c.I = 0 from rfl, r]
  ring

private theorem scalar_zero : scalar 0 = 0 := MvPolynomial.C_0

private theorem noCorrection (m : ℕ) : arc.nextQ 1 0 m = 1 := by
  have hz : degreePart 0 m = 0 := map_zero _
  simp [Data.nextQ, arc, scalar_zero, hz]

private theorem sources (m : ℕ) : arc.sources m = (1, 0) := by
  induction m with
  | zero => simp [Data.sources, arc, scalar_zero]
  | succ m ih =>
    have hz : degreePart 0 (m+1) = 0 := map_zero _
    simp only [Data.sources, ih, noCorrection]
    simp [arc, scalar_zero, hz]

theorem longitudinal : arc.longitudinal = 1 := by
  simp only [Data.longitudinal, sources, noCorrection]

theorem lambda : arc.lambda = 0 := by
  rw [Data.lambda, sources]

/-- The only nonzero higher coefficient is H₂₂. -/
theorem potential : arc.potential =
    scalar (1 / 2) * (v - axial arc.s * u) ^ 2 +
    u * (v - axial arc.s * u) ^ 2 +
    scalar (1 / 2) * u ^ 2 * (v - axial arc.s * u) ^ 2 := by
  have h1 : scalar 1 = 1 := MvPolynomial.C_1
  norm_num [Data.potential, arc, Finset.sum_Icc_succ_top (show 4 ≤ 5 by decide),
    Finset.sum_range_succ, scalar_zero, h1]

end

end QS.TransverseKernelRigidityWitness
