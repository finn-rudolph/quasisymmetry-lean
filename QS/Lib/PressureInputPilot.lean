module

public import QS.Lib.PressureInputSources
public import QS.Lib.PressureRowModelRows
import QS.Lib.CertUnit
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! **Coefficient tables under `PilotRegime`.** The variables are the 39 variables
`QS.PressureRowModel.vars d` (`QS/Data/RowLiftBase.lean`), the derivative is the rate list
`QS.RowLift.rates` with the constants `QS.RowLift.consts`, and the inputs of the shape recursion
are:

| input | certificate polynomial | identity used |
|---|---|---|
| `k`, `1/k`, `1/(2k)` | `k`, `ki`, `ki / 2` | `k ≠ 0` not needed |
| `τ` | `T0 + I2 - nu ki²` | definition of `Y_c` |
| `σ` | `-x ni` | `x = -n σ`, `n ≠ 0` |
| `1/(n k)` | `ni ki` | |
| strengths `b i j`, `2 ≤ i + j ≤ 3` | `b20 … c12`, and `0` for `b 0 3` | `PilotRegime` |
| `j₂`, `j₄`, `j₂ / n²` | `0` | `PilotRegime` |
| pairs `(1,1)`, `(2,2)` | `a b c d` | |

`pilotIns_ok` proves `InsOk` for every degree `1 ≤ n ≤ 3`, using only `RegularOn J`,
`RatesOn J` and `PilotRegime d`. No vanishing of pressure rows is assumed. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel

noncomputable section

/-- The single variable `i`. -/
def var (i : ℕ) : CPoly := [(1, 256 ^ i)]

def pilotB : ℕ → ℕ → CPoly
  | 2, 0 => var 25
  | 1, 1 => var 26
  | 0, 2 => var 27
  | 3, 0 => var 28
  | 2, 1 => var 29
  | 1, 2 => var 30
  | _, _ => []

def pilotP : PIns where
  b := pilotB
  n := var 2
  ni := var 3
  jn := []
  I₂ := var 35
  I₄ := var 36
  j₂ := []
  j₄ := []
  pp := var 37
  pp2 := var 38
  a := fun j => if j = 1 then var 19 else var 21
  bm := fun j => if j = 1 then var 20 else var 22

/-- `τ = T0 + I2 - nu ki²`. -/
def pilotTau : CPoly := [(-1, 256 ^ 2 + 256 ^ 1 + 256 ^ 1), (1, 256 ^ 12), (1, 256 ^ 35)]

/-- `σ = -x ni`. -/
def pilotSigma : CPoly := [(-1, 256 ^ 4 + 256 ^ 3)]

/-- `1/(n k) = ni ki`. -/
def pilotNK : CPoly := [(1, 256 ^ 3 + 256 ^ 1)]

def pilotIns (n : ℕ) : Ins where
  rs := QS.RowLift.rates
  cs := QS.RowLift.consts
  k := cO (var 0)
  τ := cO pilotTau
  σ := cO pilotSigma
  ki := cO (var 1)
  k2i := cstO 2 (var 1)
  nk := pilotNK
  density := densityO n pilotP
  longitudinal := longitudinalO n pilotP
  radial := radialO pilotP
  angular := angularO (n - 1) pilotP
  speed := speedO n pilotP

section Sound

variable {d : PressureData} {J : Set ℝ}

theorem val_var (x : ℕ → ℝ → ℝ) (l : ℝ) (i : ℕ) : val x l (var i) = x i l := by
  simp [val, var, mono_unit]

theorem val_nil' (x : ℕ → ℝ → ℝ) (l : ℝ) : val x l [] = 0 := by simp [val]

theorem mono_two (x : ℕ → ℝ) (i j : ℕ) (h : digit (256 ^ i) j < 255) :
    mono x (256 ^ i + 256 ^ j) = x i * x j := by
  rw [mono_add_unit x _ _ h, mono_unit]

theorem val_tau (x : ℕ → ℝ → ℝ) (l : ℝ) :
    val x l pilotTau = x 12 l + x 35 l - x 2 l * x 1 l * x 1 l := by
  have h1 : digit (256 ^ 2) 1 < 255 := by norm_num [digit]
  have h2 : digit (256 ^ 2 + 256 ^ 1) 1 < 255 := by norm_num [digit]
  simp only [val, pilotTau, eval_cons, eval_nil, mono_unit]
  rw [mono_add_unit _ _ _ h2, mono_two _ 2 1 h1]
  push_cast
  ring

theorem val_sigma (x : ℕ → ℝ → ℝ) (l : ℝ) : val x l pilotSigma = -(x 4 l * x 3 l) := by
  have h1 : digit (256 ^ 4) 3 < 255 := by norm_num [digit]
  simp only [val, pilotSigma, eval_cons, eval_nil]
  rw [mono_two _ 4 3 h1]
  push_cast
  ring

theorem val_nk (x : ℕ → ℝ → ℝ) (l : ℝ) : val x l pilotNK = x 3 l * x 1 l := by
  have h1 : digit (256 ^ 3) 1 < 255 := by norm_num [digit]
  simp only [val, pilotNK, eval_cons, eval_nil]
  rw [mono_two _ 3 1 h1]
  push_cast
  ring

theorem pilotP_ok (hP : PilotRegime d) : PInsOk (vars d) J d pilotP where
  b := by
    intro i j h2 h3 l _
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> first | omega |
      simp [pilotP, pilotB, val_var, vars, val_nil', hP.2.2]
  n := fun l _ => by simp [pilotP, val_var, vars]
  ni := fun l _ => by simp [pilotP, val_var, vars]
  jn := fun l _ => by simp [pilotP, val_nil', hP.1]
  I₂ := fun l _ => by simp [pilotP, val_var, vars]
  I₄ := fun l _ => by simp [pilotP, val_var, vars]
  j₂ := fun l _ => by simp [pilotP, val_nil', hP.1]
  j₄ := fun l _ => by simp [pilotP, val_nil', hP.2.1]
  pp := fun l _ => by simp [pilotP, val_var, vars]
  pp2 := fun l _ => by simp [pilotP, val_var, vars]
  a := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [pilotP, val_var, vars]
  bm := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [pilotP, val_var, vars]

theorem pilot_env (h : d.RegularOn J) (hR : d.RatesOn J) :
    Env (vars d) J QS.RowLift.rates QS.RowLift.consts where
  isOpen := h.isOpen
  smooth := contDiffOn_vars h
  rates := fun c hc l hl => (rates_at h hR hl c hc).symm
  consts := fun j hj l hl => consts_at h hR hl j hj
  guards := fun _ hl => guards_at h hl

theorem pilot_k {m : ℕ} : Rep (vars d) J m (Pressure.axial d.k) (cO (var 0)) :=
  rep_axial fun l _ => by rw [val_var, Nat.cast_one, one_mul]; rfl

theorem pilot_ki {m : ℕ} : Rep (vars d) J m (Pressure.axial fun l => (d.k l)⁻¹) (cO (var 1)) :=
  rep_axial fun l _ => by rw [val_var, Nat.cast_one, one_mul]; rfl

theorem pilot_k2i {m : ℕ} : Rep (vars d) J m (Pressure.axial fun l => 1 / (2 * d.k l)) (cstO 2 (var 1)) :=
  rep_axial fun l _ => by
    rw [val_var]
    show (2 : ℝ) * (1 / (2 * d.k l)) = (d.k l)⁻¹
    rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

theorem pilot_tau (h : d.RegularOn J) {m : ℕ} : Rep (vars d) J m (Pressure.axial d.τ) (cO pilotTau) :=
  rep_axial fun l hl => by
    rw [val_tau, Nat.cast_one, one_mul]
    simp only [vars]
    have hk : d.k l ≠ 0 := k_ne h hl
    simp only [PressureData.Yc, PressureData.kSq]
    field_simp
    ring

theorem pilot_sigma (h : d.RegularOn J) {m : ℕ} : Rep (vars d) J m (Pressure.axial d.σ) (cO pilotSigma) :=
  rep_axial fun l _ => by
    rw [val_sigma, Nat.cast_one, one_mul]
    simp only [vars]
    have hn := h.transverse
    simp only [PressureData.x]
    field_simp

theorem pilot_nk : ∀ l ∈ J, (d.profiles.n)⁻¹ * (d.k l)⁻¹ = val (vars d) l pilotNK := fun l _ => by
  rw [val_nk]; rfl

theorem pilotIns_ok (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) {n : ℕ} (h1 : 1 ≤ n)
    (h3 : n ≤ 3) : InsOk (vars d) J d n (pilotIns n) := by
  have hPo := pilotP_ok (J := J) hP
  refine ⟨h1, pilot_env h hR, fun _ => pilot_k, fun _ => pilot_tau h, fun _ => pilot_sigma h,
    fun _ => pilot_ki, fun _ => pilot_k2i, pilot_nk, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [pilotIns]
  · exact rep_density hPo h3
  · exact rep_longitudinal hPo h3
  · exact rep_radial hPo (by omega)
  · exact rep_angular hPo (by omega)
  · exact rep_speed hPo (by unfold B; omega)

/-- The guards at a point of `J`. -/
theorem pilot_guards (h : d.RegularOn J) {l : ℝ} (hl : l ∈ J) :
    vars d 0 l * vars d 1 l = 1 ∧ vars d 2 l * vars d 3 l = 1 :=
  guards_at h hl

end Sound

end

end QS.PressureInput
