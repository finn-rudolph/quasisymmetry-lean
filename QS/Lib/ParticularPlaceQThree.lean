module

public import QS.Lib.ParticularPlaceCubicQ
import QS.Lib.CertUnit
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Transfer the degree-three tables to the regular pressure recursion. The initial shape steps
repeat the unrestricted input argument of `ParticularPlaceCRows`. Only the two relevant scalar
coefficients are evaluated at each stage. -/

public section

namespace QS.PressurePlace.Rows

open PressureInput PressureRowModel Cert RowLift

variable {J : Set ℝ} {d : PressureData}

theorem shape_three (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (vars (auxData d)) J B (Pressure.shape d 3) fullShape3 := by
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  have hG := hI.env.guards
  have h2 : RepT (vars (auxData d)) J B (Pressure.shape d 2) x2L :=
    repT_eqv hG (rep_shape hI (by decide) 2 (by decide)) check_shape
  have ht : RepT (vars (auxData d)) J B (Pressure.beforeFree d 3 (Pressure.shape d 2)) before3 :=
    rep_bf_split hI h2 le_rfl (by decide) (by decide) check_euler check_long check_jac
  have hw := rep_W hI (ht.mono (by decide))
  have hu := rep_eqv hG (rep_PuAtOf hI hw (ht.mono (by decide))
    (i := 1) (j := 2) (by decide) 0) fullPu3_check
  have hv := rep_eqv hG (rep_PvAtOf hI hw (ht.mono (by decide))
    (i := 2) (j := 1) (by decide) 0) fullPv3_check
  exact rep_advAt hI ht (rep_termAt (i := 1) (j := 1) rfl hu hv B) (by decide)

theorem q3_identity (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    inputValue (auxData d) jet_Q3_0 l + inputValue (auxData d) q3Change l =
      12 * Pressure.Q d 3 l := by
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  have hG := hI.env.guards
  have ht := shape_three h hR
  have hw := repT_eqv hG (rep_W hI (ht.mono (by decide))) fullWx_check
  have hu := rep_eqv hG (rep_PuAtOf hI hw (ht.mono (by decide))
    (i := 2) (j := 1) (by decide) 0) fullPuX_check
  have hv := rep_eqv hG (rep_PvAtOf hI hw (ht.mono (by decide))
    (i := 3) (j := 0) (by decide) 0) fullPvX_check
  have hs := rep_termAt (i := 2) (j := 0) (m := 3) rfl hu hv B
  have hg := hG l hl
  have he := finalCheck_sound hs fullQ3_check (by decide) hl hg.1 hg.2
  rw [fullQ3, val_addP, mono_unit] at he
  change val (vars (auxData d)) l jet_Q3_0 + val (vars (auxData d)) l q3Change = _
  rw [he]
  have hh : vars (auxData d) 2 l = d.profiles.n := rfl
  rw [hh]
  unfold Pressure.Q Pressure.C Pressure.column
  change 24 * _ * _ = _
  norm_num [Pressure.coeff, Pressure.axial, key]
  ring

end QS.PressurePlace.Rows
