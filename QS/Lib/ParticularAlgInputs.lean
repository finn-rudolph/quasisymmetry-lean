module

public import QS.Lib.PressureInputRow3BF
import Mathlib.Tactic.IntervalCases

/-! Extend the pressure coefficient tables to arbitrary shear and B₀₃.
Only degrees through three are needed for the differential system.
Reuse four inactive high-strength slots of the variable map in `PressureRowModel`. The data
in the shape recurrence are always the original data. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureRowModel Cert

noncomputable section

/-- Auxiliary data solely for evaluating the model. The variables in
slots 31,32,33,34 now read B₀₃, j₂, j₄, j₂/n² respectively. -/
def auxData (d : PressureData) : PressureData :=
  let b := fun i j =>
    if i + j = 4 then
      match j with
      | 1 => d.profiles.b 0 3
      | 2 => d.profiles.j₂
      | 3 => d.profiles.j₄
      | _ => d.profiles.j₂ / d.profiles.n ^ 2
    else d.profiles.b i j
  { d with profiles := { d.profiles with b := b } }

def fullP : PIns := { pilotP with
  b := fun i j => if i = 0 ∧ j = 3 then var 31 else pilotB i j
  j₂ := var 32
  j₄ := var 33
  jn := var 34 }

def fullIns (n : ℕ) : Ins := { pilotIns n with
  cs := [31, 32, 33, 34] ++ RowLift.consts
  density := densityO n fullP
  longitudinal := longitudinalO n fullP
  radial := radialO fullP
  angular := angularO (n-1) fullP
  speed := speedO n fullP }

variable {J : Set ℝ} {d : PressureData}

theorem auxRegular (h : d.RegularOn J) : (auxData d).RegularOn J :=
  ⟨h.isOpen, h.transverse, h.positive, h.curvature, h.torsion, h.tilt, h.modes⟩

theorem auxRates (h : d.RatesOn J) : (auxData d).RatesOn J := h

theorem fullP_ok : PInsOk (vars (auxData d)) J d fullP where
  b := by
    intro i j h2 h3 l _
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> first | omega |
      simp [fullP, pilotB, val_var, vars, auxData]
  n := fun l _ => (val_var (vars (auxData d)) l 2).symm
  ni := fun l _ => (val_var (vars (auxData d)) l 3).symm
  jn := fun l _ => (val_var (vars (auxData d)) l 34).symm
  I₂ := fun l _ => (val_var (vars (auxData d)) l 35).symm
  I₄ := fun l _ => (val_var (vars (auxData d)) l 36).symm
  j₂ := fun l _ => (val_var (vars (auxData d)) l 32).symm
  j₄ := fun l _ => (val_var (vars (auxData d)) l 33).symm
  pp := fun l _ => (val_var (vars (auxData d)) l 37).symm
  pp2 := fun l _ => (val_var (vars (auxData d)) l 38).symm
  a := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [fullP, pilotP, val_var, vars, auxData]
  bm := fun j h1 h2 _ _ => by
    interval_cases j <;> simp [fullP, pilotP, val_var, vars, auxData]

theorem fullIns_ok (h : d.RegularOn J) (hR : d.RatesOn J) {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    InsOk (vars (auxData d)) J d n (fullIns n) := by
  have hh := auxRegular h
  have E := pilot_env hh (auxRates hR)
  have hp := fullP_ok (d := d) (J := J)
  refine ⟨h1, ?_, fun _ => pilot_k (d := auxData d), fun _ => pilot_tau hh, fun _ => pilot_sigma hh,
    fun _ => pilot_ki (d := auxData d), fun _ => pilot_k2i (d := auxData d), pilot_nk (d := auxData d), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨E.isOpen, E.smooth, E.rates, ?_, E.guards⟩
    intro j hj l hl
    change j ∈ [31, 32, 33, 34] ++ RowLift.consts at hj
    rcases List.mem_append.mp hj with hj | hj
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [vars]
    · exact E.consts j hj l hl
  · exact rep_density hp h3
  · exact rep_longitudinal hp h3
  · exact rep_radial hp (by omega)
  · exact rep_angular hp (by omega)
  · exact rep_speed hp (by unfold B; omega)

/-- B₀₃ alters just the v³ term in each correction before the free
coefficient is solved. The checks that follow compare complete tables. -/
def vCube : OTab := mulO B (cO (fullP.b 0 3)) (powO B vO 3)

def fullA : OTab := addO aL (mulO B (fullIns 3).ki vCube)

def fullB : OTab := subO bL (mulO B (mulO B (fullIns 3).k (fullIns 3).σ) vCube)

def before3 : TTab := ⟨addO x2L.N fullA, subO x2L.L fullB, subO x2L.T ttL⟩

end

end QS.ParticularAlg.Rows
