module

public import QS.Lib.ParticularAlgCubicQ
import QS.Lib.PressureQuarticU
import QS.Lib.CertSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Identification of the last cubic column with the pressure recurrence at unrestricted profiles. -/

public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureRowModel PressureQuartic Cert RowLift

variable {J : Set ℝ} {d : PressureData}

private theorem coeff_terminal (X : Pressure.Triple) (i j : ℕ) (h : i+j=2) (l : ℝ) :
    Pressure.coeff (Pressure.terminal d X 3) i j l =
      1/4 * (Pressure.coeff (Pressure.Pv d X) (i+1) j l * ((i:ℝ)+1)
        - Pressure.coeff (Pressure.Pu d X) i (j+1) l * ((j:ℝ)+1)) := by
  have h₁ : key i j + Finsupp.single 0 1 = key (i+1) j := by ext c; fin_cases c <;> simp [key]
  have h₂ : key i j + Finsupp.single 1 1 = key i (j+1) := by ext c; fin_cases c <;> simp [key]
  change (Pressure.terminal d X 3).coeff (key i j) l =
    1/4 * ((Pressure.Pv d X).coeff (key (i+1) j) l * ((i:ℝ)+1)
        - (Pressure.Pu d X).coeff (key i (j+1)) l * ((j:ℝ)+1))
  simp only [Pressure.terminal, Pressure.scalar, Pressure.axial, MvPolynomial.coeff_C_mul,
    Pressure.degreePart, MvPolynomial.coeff_homogeneousComponent, degree_key, h]
  rw [ite_true]
  simp only [Pressure.du, Pressure.dv, MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv,
    h₁, h₂, key_apply0, key_apply1, Pi.mul_apply, Pi.sub_apply, Pi.add_apply,
    Pi.natCast_apply, Pi.one_apply]
  norm_num

private theorem terminal_entry (h : d.RegularOn J) (hR : d.RatesOn J)
    {Y : Pressure.Triple} (hy : RepT (vars (auxData d)) J B Y before3) :
    Rep (vars (auxData d)) J B (Pressure.axial (Pressure.coeff (Pressure.terminal d Y 3) 1 1))
      (coeffO 1 1 (termOf 3 beforeU beforeV 3)) := by
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  let x := vars (auxData d)
  have hc (n a : ℕ) (hn : n ≤ B) : RepUT x J n a Y (ufT a before3) :=
    repUT_uf (RepUT.of_rep (hy.mono hn))
  have hw (a : ℕ) : RepUT x J 3 a (Pressure.W d Y) (wCut a) :=
    repUT_uf (repUT_WOf hI (hc 3 a (by decide)) (hc 3 (a + 1) (by decide)))
  have hu : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.Pu d Y) 1 2)) (coeffO 1 2 beforeU) :=
    rep_eqv hI.env.guards (repU_coeff (repU_PuOfU hI (hw 1) (hc 4 2 (by decide)))
      le_rfl (by decide)) cubic_u
  have hv : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.Pv d Y) 2 1)) (coeffO 2 1 beforeV) :=
    rep_eqv hI.env.guards (repU_coeff (repU_PvOfU hI (hw 2) (hc 4 2 (by decide)))
      le_rfl (by decide)) cubic_v
  have ht : Rep x J B (Pressure.axial (fun _ => (1/2 : ℝ))) (cstO 2 [(1,0)]) :=
    rep_axial fun _ _ => by rw [val_one]; norm_num
  have he : Pressure.coeff (Pressure.terminal d Y 3) 1 1 =
      (fun _ => (1/2:ℝ)) * (Pressure.coeff (Pressure.Pv d Y) 2 1 -
        Pressure.coeff (Pressure.Pu d Y) 1 2) := by
    funext l
    rw [coeff_terminal _ _ _ (by decide)]
    norm_num
    ring
  rw [he, Pressure.axial, map_mul, map_sub]
  exact rep_eqv hI.env.guards (rep_mul ht (rep_sub hv hu)) cubic_one

private theorem finish {x : ℕ → ℝ → ℝ} {Y : Pressure.Triple} {t : TTab} {I : Ins} {tt : OTab}
    (hy : RepT x J B Y t) (hf : Rep x J B (Pressure.axial (Pressure.free d 3 Y)) (freeO I 3 tt)) :
    RepT x J B {Y with L := Y.L + Pressure.axial (Pressure.free d 3 Y) * Pressure.u ^ 3}
      (advTOf I 3 t tt) :=
  ⟨hy.1, rep_add hy.2.1 (rep_mul hf (rep_pow rep_u 3)), hy.2.2⟩

theorem shape_three (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (vars (auxData d)) J B (Pressure.shape d 3) fullShape := by
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  have h₂ := repT_eqv hI.env.guards (rep_shape hI (by decide) 2 (by decide)) check_shape
  let Y := Pressure.beforeFree d 3 (Pressure.shape d 2)
  have hy : RepT (vars (auxData d)) J B Y before3 :=
    rep_bf_split hI h₂ le_rfl (by decide) (by decide) check_euler check_long check_jac
  have hf : Rep (vars (auxData d)) J B (Pressure.axial (Pressure.free d 3 Y))
      (freeO (fullIns 3) 3 (termOf 3 beforeU beforeV 3)) := by
    rw [free_eq, Pressure.axial, map_mul]
    refine rep_mulR hI.env.guards (rep_axial fun l hl => ?_) (terminal_entry h hR hy)
    rw [val_shiftP, ← hI.nk l hl]
    norm_num
    ring
  exact finish hy hf

private theorem post_entry (h : d.RegularOn J) (hR : d.RatesOn J) :
    let Y := Pressure.shape d 3
    Rep (vars (auxData d)) J B (Pressure.axial (fun _ => (3:ℝ)) *
      Pressure.axial (Pressure.coeff (Pressure.Pv d Y) 3 0) -
      Pressure.axial (Pressure.coeff (Pressure.Pu d Y) 2 1)) post := by
  let Y := Pressure.shape d 3
  let x := vars (auxData d)
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  have hy := shape_three h hR
  have ht : RepT x J 3 (Pressure.W d Y) fullW :=
    repT_eqv hI.env.guards (rep_W hI (hy.mono (by decide))) cubic_w
  have hw (a : ℕ) : RepUT x J 3 a (Pressure.W d Y) (ufT a fullW) := repUT_uf (RepUT.of_rep ht)
  have hc : RepUT x J 4 3 Y (ufT 3 fullShape) := repUT_uf (RepUT.of_rep (hy.mono (by decide)))
  have hu : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.Pu d Y) 2 1)) (coeffO 2 1 uAfter) :=
    rep_eqv hI.env.guards (repU_coeff (repU_PuOfU hI (hw 2) hc) le_rfl (by decide)) u_end
  have hv : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.Pv d Y) 3 0)) (coeffO 3 0 vAfter) :=
    rep_eqv hI.env.guards (repU_coeff (repU_PvOfU hI (hw 3) hc) le_rfl (by decide)) v_end
  have hs : Rep x J B (Pressure.axial (fun _ => (3:ℝ))) (cstO 1 [(3,0)]) :=
    rep_axial fun _ _ => by simp [val, mono_zero]
  exact rep_sub (rep_mul hs hv) hu

theorem q3_identity (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    inputValue (auxData d) jet_Q3_0 l + inputValue (auxData d) qCorr l =
      12 * Pressure.Q d 3 l := by
  have hg := pilot_guards (auxRegular h) hl
  have he := finalCheck_sound (post_entry h hR) cubic_check (by decide) hl hg.1 hg.2
  rw [val_addP, mono_unit] at he
  change val _ _ jet_Q3_0 + val _ _ qCorr = _
  rw [he, show key 0 0 = 0 by simp [key], Pressure.axial, Pressure.axial, Pressure.axial,
    ← MvPolynomial.C_mul, ← MvPolynomial.C_sub, MvPolynomial.coeff_zero_C]
  have hn : vars (auxData d) 2 l = d.profiles.n := rfl
  rw [hn, Pressure.Q, Pressure.C, Pressure.column, coeff_terminal _ _ _ (by decide)]
  norm_num
  ring

end QS.ParticularAlg.Rows
