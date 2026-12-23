module

public import QS.Lib.PlaceProjectionShape
public import QS.Lib.PlaceProjectionJac
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The two corrections before the free coefficient. The argument
follows PressureQuarticKeySound with the full source and cubic shape.
The truncations follow by counting u derivatives backwards from
[v⁴] Pu and [uv³] Pv. The last W needs F modulo u³, hence the
Jacobian needs the longitudinal correction modulo u⁴. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic Rows MvPolynomial

variable {d : PressureData} {J : Set ℝ}

private theorem product_checks (c i : ℕ) (hc : c ≤ 2) (hi : i ≤ 3) :
    eqvO (product c i) (productTable c i) = true := by
  interval_cases c <;> interval_cases i
  exacts [product_00, product_01, product_02, product_03, product_10, product_11,
    product_12, product_13, product_20, product_21, product_22, product_23]

private theorem long_checks (i : ℕ) (hi : i ≤ 3) :
    eqvO (longKey i) (coeffO i (4 - i) long4) = true := by
  interval_cases i
  exacts [long_0, long_1, long_2, long_3]

private theorem jac_checks (i : ℕ) (hi : i ≤ 2) :
    eqvO (jacKey4 i) (coeffO i (4 - i) jac4) = true := by
  interval_cases i
  exacts [jac_0, jac_1, jac_2]

private theorem xl_ready : (ready xl.N && ready xl.L && ready xl.T) = true := by decide +kernel

theorem rep_xl (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepUT (expanded d) J 4 3 (Pressure.Xl d (Yp d)) xl := by
  have hi := inputs_ok h hR
  have hx : RepUT (expanded d) J 4 3 (Pressure.Xl d (Yp d)) (XlL 4 inputs Y) :=
    repUT_XlL hi (RepUT.of_rep ((rep_Y4 h hR).mono (by decide)))
  have hs := xl_ready
  simp only [Bool.and_eq_true] at hs
  exact ⟨replace_keys hi.env.guards hx.1 hs.1.1 xl_0,
    replace_keys hi.env.guards hx.2.1 hs.1.2 xl_1,
    replace_keys hi.env.guards hx.2.2 hs.2 xl_2⟩

theorem rep_wy (h : d.RegularOn J) (hR : d.RatesOn J) (c : ℕ) :
    RepU (expanded d) J 4 3 (compP (Pressure.W d (Yp d)) c) (wy c) := by
  rw [compP_W]
  exact repU_add (repU_comp (rep_xl h hR) c)
    (RepU.of_rep (rep_mul (inputs_ok h hR).speed (rep_R ((repT_comp (rep_Y4 h hR) c).mono (by decide)))))

theorem rep_long4 (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepU (expanded d) J 5 3 (aP d) long4 := by
  have hI := inputs_ok h hR
  have G := hI.env.guards
  have hp : ∀ c i, c ≤ 2 → i ≤ 3 → Rep (expanded d) J B (Pressure.axial (Pressure.coeff
      (compP (Pressure.W d (Yp d)) c * compP (Pressure.Xl d (Yp d)) c) i (4 - i))) (productTable c i) :=
    fun c i hc hi => rep_eqv G (repU_coeff (n' := B) (repU_mul (rep_wy h hR c)
      (repU_comp (rep_xl h hR) c)) hi (by omega)) (product_checks c i hc hi)
  refine replace_hom (fun i j hij => ?_) long_hom (fun i hi => rep_eqv G ?_ (long_checks i hi))
  · rw [coeff_aP, key_apply0, key_apply1, ite_eq_right hij]
  · rw [axial_coeff_aP d i (by omega)]
    exact rep_mulR G (hI.k2i B) (rep_sub (rep_add (rep_add (hp 0 i (by decide) hi)
      (hp 1 i (by decide) hi)) (hp 2 i (by decide) hi))
      (rep_coeff (rep_mul hI.density hI.longitudinal) (by omega)))

-- Assemble the corrections with the tables as variables, so projecting
-- an unchanged component never asks for reduction of a large entry.
private theorem add_normal {x : ℕ → ℝ → ℝ} {y : Pressure.Triple} {p : Pressure.Poly}
    {t : TTab} {a : OTab} (hy : RepT x J 5 y t) (ha : RepU x J 5 3 p a) :
    RepUT x J 5 3 ⟨y.N + p, y.L, y.T⟩ ⟨addO t.N a, t.L, t.T⟩ :=
  ⟨repU_add (RepU.of_rep hy.1) ha, RepU.of_rep hy.2.1, RepU.of_rep hy.2.2⟩

private theorem sub_binormal {x : ℕ → ℝ → ℝ} {z : Pressure.Triple} {p : Pressure.Poly}
    {t : TTab} {b : OTab} (hz : RepUT x J 5 2 z t) (hb : RepU x J 5 2 p b) :
    RepUT x J 5 2 ⟨z.N, z.L - p, z.T⟩ ⟨t.N, subO t.L b, t.T⟩ :=
  ⟨hz.1, repU_sub hz.2.1 hb, hz.2.2⟩

theorem rep_Z4 (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepUT (expanded d) J 5 3 (Zp d) Z := by
  have hy := (rep_Y4 h hR).mono (show 5 ≤ B by decide)
  have hz := add_normal hy (rep_long4 h hR)
  have he : Y.N = fullShape3.N := by unfold Y; rfl
  rw [he] at hz
  exact hz

private theorem minor_ready :
    (ready (minorTable 0) && ready (minorTable 1) && ready (minorTable 2)) = true := by decide +kernel

theorem rep_minor (h : d.RegularOn J) (hR : d.RatesOn J) (c : ℕ) (hc : c ≤ 2) :
    RepU (expanded d) J 3 2 (minorP d c) (minorTable c) := by
  have G := (inputs_ok h hR).env.guards
  have hZ := rep_Z4 h hR
  have hu := repUT_Xu (n := 3) (a := 2) (hZ.mono (by decide) (by decide))
  have hv := repUT_Xv (n := 3) (a := 2) (hZ.mono (by decide) (by decide))
  have hs := minor_ready
  simp only [Bool.and_eq_true] at hs
  interval_cases c
  · exact replace_keys G (repU_sub (repU_mul hu.2.1 hv.2.2) (repU_mul hu.2.2 hv.2.1)) hs.1.1 minor_0
  · exact replace_keys G (repU_sub (repU_mul hu.2.2 hv.1) (repU_mul hu.1 hv.2.2)) hs.1.2 minor_1
  · exact replace_keys G (repU_sub (repU_mul hu.1 hv.2.1) (repU_mul hu.2.1 hv.1)) hs.2 minor_2

theorem rep_jac4 (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepU (expanded d) J 5 2 (bP d) jac4 := by
  have hI := inputs_ok h hR
  have G := hI.env.guards
  have hzl : ∀ c, RepU (expanded d) J 3 2 (compP (Pressure.Xl d (Zp d)) c) (comp xl c) :=
    fun c => ((repU_comp (rep_xl h hR) c).mono (by decide) (by decide)).congr_deg (degEq_xlZ d c)
  have hp : ∀ c i, c ≤ 2 → i ≤ 2 → Rep (expanded d) J B (Pressure.axial (Pressure.coeff
      (minorP d c * compP (Pressure.Xl d (Zp d)) c) i (3 - i))) (coeffO i (3 - i) (mulO 3 (minorTable c) (comp xl c))) :=
    fun c i hc hi => repU_coeff (repU_mul (rep_minor h hR c hc) (hzl c)) hi (by omega)
  refine replace_hom (bP_hom d) jac_hom (fun i hi => rep_eqv G ?_ (jac_checks i hi))
  have hj : Rep (expanded d) J B (Pressure.axial ((Pressure.jacResidual d (Zp d)).coeff (key i (3 - i))))
      (detKey i) := by
    rw [coeff_jac]
    have := rep_sub (rep_add (rep_add (hp 0 i (by decide) hi) (hp 1 i (by decide) hi)) (hp 2 i (by decide) hi))
      (rep_coeff (n' := B) hI.density (show i + (3 - i) ≤ 4 by omega))
    exact Rep.congr this (by simp only [Pressure.axial, C_add, C_sub])
  have hs := rep_mulR G (hI.k B) (rep_scaleO (m := 4 - i) (by omega) hj)
  rw [coeff_bP d i (by omega)]
  exact Rep.congr hs (by rw [Pressure.axial, Pressure.axial, Pressure.axial, ← C_mul]; rfl)

theorem rep_before (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepUT (expanded d) J 5 2 (Pressure.beforeFree d 4 (Pressure.shape d 3)) F := by
  rw [beforeFree_eq]
  have hz := (rep_Z4 h hR).mono (n' := 5) (a' := 2) le_rfl (by decide)
  exact sub_binormal hz (rep_jac4 h hR)

end QS.PressurePlace.Quartic
