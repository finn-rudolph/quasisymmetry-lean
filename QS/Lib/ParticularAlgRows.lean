module

public import QS.Lib.ParticularAlgC
import QS.Lib.PressureQuarticU
import QS.Lib.RowLiftStepsQ2
import QS.Lib.CertSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first two pressure rows with arbitrary profiles. The free binormal
term at degree three cannot contribute to C₃₂. This allows the computation
to stop before solving for that term. -/

public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureRowModel PressureQuartic Cert RowLift Filter Topology

variable {J : Set ℝ} {d : PressureData}

private theorem shape_two (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (vars (auxData d)) J B (Pressure.shape d 2) x2L := by
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  exact repT_eqv hI.env.guards (rep_shape hI (by decide) 2 (by decide)) check_shape

private theorem before_three (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (vars (auxData d)) J B (Pressure.beforeFree d 3 (Pressure.shape d 2)) before3 := by
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  exact rep_bf_split hI (shape_two h hR) le_rfl (by decide) (by decide)
    check_euler check_long check_jac

theorem q_identity (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    inputValue (auxData d) jet_Q2_0 l = 3 * Pressure.Q d 2 l := by
  have hI := fullIns_ok h hR (n := 2) (by decide) (by decide)
  have ht : Rep (vars (auxData d)) J 2 (Pressure.terminal d (Pressure.shape d 2) 2) term2 :=
    rep_terminal hI ((shape_two h hR).mono (by decide)) le_rfl (by decide)
  have hg := hI.env.guards l hl
  have he := finalCheck_sound ht check_q (by decide) hl hg.1 hg.2
  rw [mono_unit] at he
  change val (vars (auxData d)) l jet_Q2_0 = _
  rw [he]
  have hn : vars (auxData d) 2 l = d.profiles.n := rfl
  have hk : key 1 0 = Finsupp.single 0 (2 - 1 - 0) + Finsupp.single 1 0 := rfl
  unfold Pressure.Q Pressure.C Pressure.column Pressure.coeff
  rw [hn, hk]
  push_cast
  ring

/-- The free u³ term is invisible in the v² column of the terminal curl. -/
theorem c_before (d : PressureData) (l : ℝ) :
    Pressure.C d 3 2 l =
      Pressure.coeff (Pressure.terminal d (Pressure.beforeFree d 3 (Pressure.shape d 2)) 3) 0 2 l := by
  have hX := ueqT_advance d 3 (Pressure.shape d 2)
  have hu := ueq_Pu (d := d) (k := 2) hX
  have hv := ueq_Pv (d := d) (k := 2) hX
  change Pressure.coeff (Pressure.terminal d (Pressure.advance d 3 (Pressure.shape d 2)) 3) 0 2 l = _
  rw [coeff_terminal_zero, coeff_terminal_zero]
  simp only [Pressure.coeff]
  rw [hu _ (by simp), hv _ (by simp)]

private theorem axial_sub (c c' : ℝ → ℝ) (l : ℝ) :
    (Pressure.axial c - Pressure.axial (fun _ => (3 : ℝ)) * Pressure.axial c').coeff (key 0 0) l =
      c l - 3 * c' l := by
  have e : key 0 0 = 0 := by simp [key]
  rw [e, Pressure.axial, Pressure.axial, Pressure.axial, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub,
    MvPolynomial.coeff_zero_C]
  rfl

theorem c_identity (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    inputValue (auxData d) jet_C32_0 l + inputValue (auxData d) correction l =
      24 * Pressure.C d 3 2 l := by
  have hI := fullIns_ok h hR (n := 3) (by decide) le_rfl
  let X := Pressure.beforeFree d 3 (Pressure.shape d 2)
  let x := vars (auxData d)
  have hc (n a : ℕ) (hn : n ≤ B) : RepUT x J n a X (ufT a before3) :=
    repUT_uf (RepUT.of_rep ((before_three h hR).mono hn))
  have hw (a : ℕ) : RepUT x J 3 a (Pressure.W d X) (wCut a) :=
    repUT_uf (repUT_WOf hI (hc 3 a (by decide)) (hc 3 (a + 1) (by decide)))
  have hu : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.Pu d X) 0 3)) puEntry :=
    rep_eqv hI.env.guards (repU_coeff (repU_PuOfU hI (hw 0) (hc 4 1 (by decide)))
      le_rfl (by decide)) check_pu
  have hv : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.Pv d X) 1 2)) pvEntry :=
    rep_eqv hI.env.guards (repU_coeff (repU_PvOfU hI (hw 1) (hc 4 1 (by decide)))
      le_rfl (by decide)) check_pv
  have ht : Rep x J B (Pressure.axial (fun _ => (3 : ℝ))) (cstO 1 [(3, 0)]) :=
    rep_axial fun _ _ => by simp [val, mono_zero]
  have hg := hI.env.guards l hl
  have he := finalCheck_sound (rep_sub hv (rep_mul ht hu)) check_c (by decide) hl hg.1 hg.2
  rw [fullC, val_addP, mono_zero, mul_one, axial_sub] at he
  change val x l jet_C32_0 + val x l correction = _
  rw [c_before, coeff_terminal_zero, he]
  norm_num
  unfold X
  ring

theorem deriv_zero {f : ℝ → ℝ} (ho : IsOpen J) (hf : ∀ l ∈ J, f l = 0) :
    ∀ l ∈ J, deriv f l = 0 := by
  intro l hl
  have h : f =ᶠ[𝓝 l] fun _ => 0 := eventuallyEq_of_mem (ho.mem_nhds hl) hf
  exact h.deriv_eq.trans (deriv_const _ _)

/-- D(3 Q₂) and the reduced angular row, scaled by 24. -/
theorem reduced (h : d.RegularOn J) (hp : Pressure.P4 d J) {l : ℝ} (hl : l ∈ J) :
    inputValue (auxData d) jet_Q2_1 l = 0 ∧
    inputValue (auxData d) jet_C_0 l + inputValue (auxData d) correction l = 0 := by
  have hR := ratesOn_of_riccatiOn h hp.1
  have hh := auxRegular h
  have hr := auxRates hR
  have hq : ∀ t ∈ J, inputValue (auxData d) jet_Q2_0 t = 0 := by
    intro t ht
    rw [q_identity h hR ht, (hp.2 t ht).1, mul_zero]
  have hd := deriv_zero h.isOpen hq
  constructor
  · rw [← deriv_inputValue_of_check hh hr deriv_Q2_1 supp_Q2_0 hl, hd l hl]
  · have he := row_C_at hh hr hl
    have h0 : inputValue (auxData d) mult_C_0 l = 1 := by
      exact val_one (x := vars (auxData d)) (l := l)
    have h4 : inputValue (auxData d) mult_C_4 l = -1 := eval_mult_C_4 _
    rw [h0, hq l hl, hd l hl, deriv_zero h.isOpen hd l hl, h4] at he
    have hc := c_identity h hR hl
    rw [(hp.2 l hl).2.1, mul_zero] at hc
    linear_combination hc - he

end QS.ParticularAlg.Rows
