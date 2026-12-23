module

public import QS.Lib.PlaceProjectionShape
public import QS.Data.ClockDiskInputRow42
public import QS.Proofs.DiskRowsPivot
import QS.Lib.CertSum

/-! The second quartic column on the unrestricted variables.

The same longitudinal and Jacobian tables used modulo powers of u
for C₄₃ also store the u⁴ and u³v terms needed one column earlier.
Check the full corrections by the operations of PressureQuarticChain.
This also gives the whole input to the final free solve for Q₄.

The free solve leaves column 2 unchanged. In its curl, [uv²] sees
only [u²v²]Pv and [uv³]Pu. Thus W modulo u³ suffices, and its rotation
uses F modulo u⁴. Use one comparison with the jet produced by
gen/clock_disk_input.py. All checks include the transported modes. -/

@[expose] public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic Cert DiskRows

noncomputable section

def checkLong : Bool := eqvO (mulR B inputs.k2i (hcO 4 (longO 4 inputs Y))) long4

def checkJac : Bool :=
  eqvO (mulR B inputs.k (intVO (Nat.factorial 4) (hcO 3 (jacO 3 inputs Z)))) jac4

def wind4 := WOfU 2 4 inputs (ufT 2 F) (ufT 3 F)

def curl4 :=
  subO (duO (PvOfU 2 4 inputs wind4 (ufT 2 F))) (dvO (PuOfU 1 4 inputs wind4 (ufT 2 F)))

def check42 : Bool := finalCheck 64 64 row42 24 0 1 2 curl4

variable {d : PressureData} {J : Set ℝ}

/-- The whole triple, including the two keys beyond the C₄₃ computation. -/
theorem before_of_checks (ha : checkLong = true) (hb : checkJac = true)
    (h : d.RegularOn J) (hR : d.RatesOn J) :
    RepT (expanded d) J B (Pressure.beforeFree d 4 (Pressure.shape d 3)) F := by
  unfold checkLong Y at ha
  unfold checkJac Z Y at hb
  unfold F Z Y
  dsimp only at hb ⊢
  exact rep_bf4 (inputs_ok h hR) (rep_shape3 h hR) (rep_euler4 h hR)
    (a := long4) (b := jac4) ha hb

theorem rep_curl4 {X : Pressure.Triple} (hi : InsOk (expanded d) J d 4 inputs)
    (hf : RepT (expanded d) J B X F) :
    RepU (expanded d) J 3 1 (Pressure.du (Pressure.Pv d X) - Pressure.dv (Pressure.Pu d X)) curl4 := by
  have ht (a : ℕ) : RepUT (expanded d) J 5 a X (ufT a F) :=
    repUT_uf (RepUT.of_rep (hf.mono (by decide)))
  have hw : RepUT (expanded d) J 4 2 (Pressure.W d X) wind4 :=
    repUT_WOfU hi ((ht 2).mono (by decide) le_rfl) ((ht 3).mono (by decide) le_rfl)
  exact repU_sub (repU_du (repU_PvOfU hi hw (ht 2)))
    (repU_dv (repU_PuOfU hi (hw.mono le_rfl (by decide)) (ht 2)))

/-- Column two is the pre-solve curl coefficient divided by five. -/
theorem five_C42 (d : PressureData) (l : ℝ) :
    5 * Pressure.C d 4 2 l =
      Pressure.coeff (Pressure.du (Pressure.Pv d (pre d 4)) -
        Pressure.dv (Pressure.Pu d (pre d 4))) 1 2 l := by
  rw [Pressure.C, shape_eq d (by decide), column_trial d (by decide) _ (by decide),
    cf_column _ _ (by decide)]
  norm_num [← mul_assoc]

theorem c42_of_checks (ha : checkLong = true) (hb : checkJac = true) (hc : check42 = true)
    (h : d.RegularOn J) (hR : d.RatesOn J) {l : ℝ} (hl : l ∈ J) :
    val (expanded d) l row42 = 120 * Pressure.C d 4 2 l := by
  have hi := inputs_ok h hR
  obtain ⟨g, hg, hr⟩ := rep_curl4 hi (before_of_checks ha hb h hR)
  have G := hi.env.guards l hl
  have he := finalCheck_sound hr (jet := row42) (S := 64) (S' := 64) (c := 24)
    (iv := 0) (i := 1) (j := 2) hc (by decide) hl G.1 G.2
  rw [he, mono_zero, mul_one, hg (key 1 2) (by rw [key_apply0]; decide)]
  change (↑(24 : ℤ) : ℝ) * Pressure.coeff (Pressure.du (Pressure.Pv d (pre d 4)) -
    Pressure.dv (Pressure.Pu d (pre d 4))) 1 2 l = _
  rw [← five_C42, ← mul_assoc]
  norm_num [← mul_assoc]

end

end QS.PressurePlace.Quartic
