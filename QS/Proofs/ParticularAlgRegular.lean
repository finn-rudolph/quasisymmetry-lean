module

public import QS.Proofs.ParticularAlgZero
public import QS.Lib.ParticularAlgRows
public import QS.Lib.ParticularAlgPivots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The regular chart. Instead of changing to angular and radial velocities,
use the two independent third-order linear forms in DQ₂ and C. This keeps
the polynomial system in the original jets, at the cost of including one
redundant coordinate. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureRowModel PressureInput Cert RowLift
open scoped ContDiff

noncomputable section

variable {d : PressureData} {J : Set ℝ}

/-- The low variables, with both early oscillator pairs and 1/G. -/
def state (d : PressureData) : Fin 14 → ℝ → ℝ :=
  ![d.k, fun l => (d.k l)⁻¹, d.x,
    d.pD, deriv d.pD, deriv (deriv d.pD),
    d.Yc, deriv d.Yc, deriv (deriv d.Yc),
    d.modes.a 1 1, d.modes.b 1 1, d.modes.a 2 2, d.modes.b 2 2,
    fun l => (d.Gc l)⁻¹]

private theorem smooth_state (hr : d.RegularOn J) (hg : ∀ l ∈ J, 0 < d.Gc l) :
    ∀ i, ContDiffOn ℝ ∞ (state d i) J := by
  have h := contDiffOn_vars hr
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7
  · exact h 12
  · exact h 13
  · exact h 14
  · exact h 19
  · exact h 20
  · exact h 21
  · exact h 22
  · exact (smooth_Gc hr).inv fun l hl => (hg l hl).ne'

private theorem low_poly (d : PressureData) (J : Set ℝ) :
    ∀ i ∈ lowSlots, PolyOn (state d) J (vars (auxData d) i) := by
  intro i hi
  simp only [lowSlots, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact PolyOn.var 0
  · exact PolyOn.var 1
  · exact PolyOn.const d.profiles.n
  · exact PolyOn.const d.profiles.n⁻¹
  · exact PolyOn.var 2
  · exact PolyOn.var 3
  · exact PolyOn.var 4
  · exact PolyOn.var 5
  · exact PolyOn.var 6
  · exact PolyOn.var 7
  · exact PolyOn.var 8
  · exact PolyOn.var 9
  · exact PolyOn.var 10
  · exact PolyOn.var 11
  · exact PolyOn.var 12
  all_goals simp only [vars]; apply PolyOn.const

theorem correction_low : suppOk lowSlots 39 (orAll correction) = true := by decide +kernel

/-- The right sides of the radial and angular equations. -/
def radial (d : PressureData) (l : ℝ) : ℝ := (-1/8) * inputValue (auxData d) radialRest l

def angular (d : PressureData) (l : ℝ) : ℝ :=
  (-1/24) * (inputValue (auxData d) angularRest l + inputValue (auxData d) correction l)

theorem linear_forms (hr : d.RegularOn J) (hp : Pressure.P4 d J) {l : ℝ} (hl : l ∈ J) :
    radial d l = d.pD l * deriv (deriv (deriv d.pD)) l + d.Yc l * deriv (deriv (deriv d.Yc)) l ∧
    angular d l = d.Yc l * deriv (deriv (deriv d.pD)) l - d.pD l * deriv (deriv (deriv d.Yc)) l := by
  let x := vars (auxData d)
  have hv : ∀ p, inputValue (auxData d) p l = val x l p := fun _ => rfl
  obtain ⟨hq, hc⟩ := reduced hr hp hl
  rw [hv] at hq
  rw [hv, hv] at hc
  change radial d l = x 5 l * x 8 l + x 12 l * x 15 l ∧
    angular d l = x 12 l * x 8 l - x 5 l * x 15 l
  constructor
  · rw [radial, hv, val_radial, hq]
    ring
  · rw [angular, hv, hv, val_angular]
    linear_combination (-1/24) * hc

private theorem third_poly (hr : d.RegularOn J) (hp : Pressure.P4 d J)
    (hg : ∀ l ∈ J, 0 < d.Gc l) :
    PolyOn (state d) J (deriv (deriv (deriv d.pD))) ∧
    PolyOn (state d) J (deriv (deriv (deriv d.Yc))) := by
  have h := low_poly d J
  have hr' : PolyOn (state d) J (radial d) :=
    (PolyOn.const _).mul (poly_support radial_low h)
  have ha' : PolyOn (state d) J (angular d) :=
    (PolyOn.const _).mul ((poly_support angular_low h).add (poly_support correction_low h))
  have hP : PolyOn (state d) J d.pD := .var 3
  have hY : PolyOn (state d) J d.Yc := .var 6
  have hi : PolyOn (state d) J (fun l => (d.Gc l)⁻¹) := .var 13
  constructor
  · refine (hi.mul ((hP.mul hr').add (hY.mul ha'))).congr ?_
    intro l hl
    have h0 := (hg l hl).ne'
    dsimp only
    rw [(linear_forms hr hp hl).1, (linear_forms hr hp hl).2]
    field_simp
    unfold PressureData.Gc
    ring
  · refine (hi.mul ((hY.mul hr').sub (hP.mul ha'))).congr ?_
    intro l hl
    have h0 := (hg l hl).ne'
    dsimp only
    rw [(linear_forms hr hp hl).1, (linear_forms hr hp hl).2]
    field_simp
    unfold PressureData.Gc
    ring

private theorem inverse_poly (hr : d.RegularOn J) (hg : ∀ l ∈ J, 0 < d.Gc l) :
    PolyOn (state d) J (deriv fun l => (d.Gc l)⁻¹) := by
  have hi : PolyOn (state d) J (fun l => (d.Gc l)⁻¹) := .var 13
  have hP : PolyOn (state d) J d.pD := .var 3
  have hY : PolyOn (state d) J d.Yc := .var 6
  have hP' : PolyOn (state d) J (deriv d.pD) := .var 4
  have hY' : PolyOn (state d) J (deriv d.Yc) := .var 7
  refine (((PolyOn.const (-2)).mul ((hP.mul hP').add (hY.mul hY'))).mul (hi.pow 2)).congr ?_
  intro l hl
  have hJ := hr.isOpen.mem_nhds hl
  have h0 := (hg l hl).ne'
  have hp := ((contDiffOn_pD hr).differentiableOn (by simp)).differentiableAt hJ
  have hy := ((contDiffOn_Yc hr).differentiableOn (by simp)).differentiableAt hJ
  have hD := ((smooth_Gc hr).differentiableOn (by simp)).differentiableAt hJ
  rw [deriv_fun_inv'' hD h0]
  have he : deriv d.Gc l = 2 * d.pD l * deriv d.pD l + 2 * d.Yc l * deriv d.Yc l := by
    unfold PressureData.Gc
    simpa using! ((hp.hasDerivAt.pow 2).add (hy.hasDerivAt.pow 2)).deriv
  rw [he]
  field_simp

theorem state_poly (hr : d.RegularOn J) (hp : Pressure.P4 d J) (hg : ∀ l ∈ J, 0 < d.Gc l) :
    ∀ i, PolyOn (state d) J (deriv (state d i)) := by
  have hk : PolyOn (state d) J d.k := .var 0
  have hi : PolyOn (state d) J (fun l => (d.k l)⁻¹) := .var 1
  have hx : PolyOn (state d) J d.x := .var 2
  have hP : PolyOn (state d) J d.pD := .var 3
  have hY : PolyOn (state d) J d.Yc := .var 6
  have hn : PolyOn (state d) J (fun _ => d.profiles.n) := .const _
  have h3 := third_poly hr hp hg
  intro i
  fin_cases i
  · exact ((hk.neg.mul hx).add (hk.mul hP)).congr fun _ hl => (deriv_vars_k hr hl).symm
  · exact ((hi.mul hx).sub (hi.mul hP)).congr fun _ hl => (deriv_vars_ki hr hl).symm
  · exact (((((hi.pow 4).neg.mul (hn.pow 2)).add
      ((((PolyOn.const 2).mul (hi.pow 2)).mul hn).mul hY)).add (hn.pow 2)).add
      (hx.pow 2)).congr fun _ hl => (deriv_vars_x hr (ratesOn_of_riccatiOn hr hp.1) hl).symm
  · exact PolyOn.var 4
  · exact PolyOn.var 5
  · exact h3.1
  · exact PolyOn.var 7
  · exact PolyOn.var 8
  · exact h3.2
  · exact (hn.neg.mul (.var 10)).congr fun _ hl => (deriv_vars_a hr hl).symm
  · exact (hn.mul (.var 9)).congr fun _ hl => (deriv_vars_b hr hl).symm
  · exact (((PolyOn.const (-2)).mul hn).mul (.var 12)).congr fun _ hl => (deriv_vars_c hr hl).symm
  · exact (((PolyOn.const 2).mul hn).mul (.var 11)).congr fun _ hl => (deriv_vars_d hr hl).symm
  · exact inverse_poly hr hg

/-- This needs neither the particular hypotheses nor Q₃ or the residual. -/
theorem regular_analytic (hr : d.RegularOn J) (hp : Pressure.P4 d J)
    (hg : ∀ l ∈ J, 0 < d.Gc l) : d.AnalyticOn J := by
  have ha := analytic_polynomial_ode hr.isOpen (smooth_state hr hg) (state_poly hr hp hg)
  exact analytic_geometry hr (ha 0) (ha 2) (ha 6)

end

end QS.ParticularAlg.Rows
