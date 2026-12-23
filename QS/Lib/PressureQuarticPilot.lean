module

public import QS.Lib.PressureQuarticSources
public import QS.Lib.PressureQuarticVars
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! **Tables under `PilotRegime` at degree four.** The variables are `vars4 d`
(`PressureQuarticVars`: the original 39 and `B₄₀`, `b₃₁`, `b₃₃`, `P7`, `T7`), the derivative
uses `rates4`, `consts4`, and the inputs are:

| input | certificate polynomial | identity used |
|---|---|---|
| `k`, `1/k`, `1/(2k)`, `τ`, `σ`, `1/(n k)` | as in `PressureInputPilot` | `RegularOn` |
| strengths `b i j`, `2 ≤ i + j ≤ 4` | `b20 … c12`, `e31 e22 e13 e04`, `B₄₀` (index 39), `0` for `b 0 3` | `PilotRegime` |
| `2 j₂ I₂ - pp2` | `-pp2` | `j₂ = 0` |
| pairs `(3, 1)`, `(3, 3)` | `a3`, `b₃₁` (40), `c3`, `b₃₃` (41) | |

`quarticIns_ok` proves `InsOk` at degree 4 from `RegularOn J`, `RatesOn J` and `PilotRegime d`
only. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureRowModel QS.PressureInput

noncomputable section

/-- The strengths through degree 4. -/
def quarticB : ℕ → ℕ → CPoly
  | 4, 0 => var 39
  | 3, 1 => var 31
  | 2, 2 => var 32
  | 1, 3 => var 33
  | 0, 4 => var 34
  | i, j => pilotB i j

def quarticP : PIns := { pilotP with b := quarticB }

def quarticQ : QIns where
  P := quarticP
  c4 := negP (var 38)
  a31 := var 23
  b31 := var 40
  a33 := var 24
  b33 := var 41

def quarticIns : Ins where
  rs := rates4
  cs := consts4
  k := cO (var 0)
  τ := cO pilotTau
  σ := cO pilotSigma
  ki := cO (var 1)
  k2i := cstO 2 (var 1)
  nk := pilotNK
  density := density4O 4 quarticQ
  longitudinal := longitudinal4O 4 quarticQ
  radial := radial4O quarticQ
  angular := angularO 3 quarticP
  speed := speedO 4 quarticP

section Sound

variable {d : PressureData} {J : Set ℝ}

theorem quarticP_ok (hP : PilotRegime d) : PInsOk (vars4 d) J d quarticP where
  b := by
    intro i j h2 h3 l _
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> first | omega |
      simp [quarticP, quarticB, pilotB, val_var, vars4, vars, val_nil', hP.2.2]
  n := fun l _ => by simp [quarticP, pilotP, val_var, vars4, vars]
  ni := fun l _ => by simp [quarticP, pilotP, val_var, vars4, vars]
  jn := fun l _ => by simp [quarticP, pilotP, val_nil', hP.1]
  I₂ := fun l _ => by simp [quarticP, pilotP, val_var, vars4, vars]
  I₄ := fun l _ => by simp [quarticP, pilotP, val_var, vars4, vars]
  j₂ := fun l _ => by simp [quarticP, pilotP, val_nil', hP.1]
  j₄ := fun l _ => by simp [quarticP, pilotP, val_nil', hP.2.1]
  pp := fun l _ => by simp [quarticP, pilotP, val_var, vars4, vars]
  pp2 := fun l _ => by simp [quarticP, pilotP, val_var, vars4, vars]
  a := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [quarticP, pilotP, val_var, vars4, vars]
  bm := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [quarticP, pilotP, val_var, vars4, vars]

theorem quarticQ_ok (hP : PilotRegime d) : QInsOk (vars4 d) J d quarticQ where
  P := quarticP_ok hP
  b4 := by
    intro i j h l _
    have hi : i ≤ 4 := by omega
    obtain rfl : j = 4 - i := by omega
    interval_cases i <;> simp [quarticQ, quarticP, quarticB, val_var, vars4, vars]
  c4 := fun l _ => by
    show _ = val (vars4 d) l (negP (var 38))
    rw [val_negP, val_var, hP.1]
    simp [vars4, vars]
  a31 := fun l _ => by simp [quarticQ, val_var, vars4, vars]
  b31 := fun l _ => by simp [quarticQ, val_var, vars4]
  a33 := fun l _ => by simp [quarticQ, val_var, vars4, vars]
  b33 := fun l _ => by simp [quarticQ, val_var, vars4]

/-- **Tables under `PilotRegime` at degree four.** -/
theorem quarticIns_ok (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    InsOk (vars4 d) J d 4 quarticIns := by
  have hQ := quarticQ_ok (J := J) hP
  refine ⟨by norm_num, env4 h hR, fun _ => q_k, fun _ => q_tau h, fun _ => q_sigma h,
    fun _ => q_ki, fun _ => q_k2i, q_nk, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [quarticIns]
  · exact rep_density4 hQ le_rfl
  · exact rep_longitudinal4 hQ le_rfl
  · exact rep_radial4 hQ
  · exact rep_angular hQ.P le_rfl
  · exact rep_speed hQ.P (by unfold B; omega)

end Sound

end

end QS.PressureQuartic
