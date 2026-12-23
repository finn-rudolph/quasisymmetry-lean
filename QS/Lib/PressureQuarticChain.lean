module

public import QS.Lib.PressureQuarticPilot
public import QS.Lib.PressureQuarticU
public import QS.Lib.PressureInputRow3
public import QS.Data.RowLiftJetC43
import QS.Lib.CertUnit
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing

/-! **The links from the degree-4 stages to `C₄₃`.**

1. `rep_x3`: the checked chain of row 3 (`x2_check` … `pvx_check`) gives, for the 44 variables
   `vars4 d`, the shape of degree 3 (`x3T`) exactly and `Pu`, `Pv` of it through degree 3
   (`puxL`, `pvxL`).
2. `rep_F`: `beforeFree d 4 (shape d 3)` from three corrections. The Euler correction `tt4`
   comes from `puxL`, `pvxL` directly (`euler = u Pu + v Pv`, degree 4 from degree 3), with no
   check; the longitudinal and Jacobian corrections are literal tables `a`, `b` compared by
   `eqvO` with the table operations at degree 4 (`quarticIns`).
3. `c43_of_reps` in `PressureQuarticChainU` combines the two represented entries
   `[v⁴] Pu d F`, `[u v³] Pv d F` and the final comparison with `jet_C43_0 / 72`.

`PressureQuarticKeySound` and `PressureQuarticKeyChecks` use `Yt`, `Zt`, `Ft`, `tt4` and `rep_x3`
from this module to prove `c43_input` one coefficient at a time. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureRowModel QS.PressureInput QS.PressureInput.Data

noncomputable section

/-- The Euler correction of `beforeFree d 4`: `(1/4) [degree 4] (u Pu + v Pv)` of the shape of degree 3. -/
def tt4 : OTab := mulO B (cstO 4 [(1, 0)]) (hcO 4 (addO (shiftUO puxL) (shiftVO pvxL)))

/-- `X` with the Euler correction (`Y` of `beforeFree`). -/
def Yt : TTab := ⟨x3T.N, x3T.L, subO x3T.T tt4⟩

/-- `Y` with the longitudinal correction `a` (`Z` of `beforeFree`). -/
def Zt (a : OTab) : TTab := ⟨addO x3T.N a, x3T.L, subO x3T.T tt4⟩

/-- `beforeFree d 4 (shape d 3)` from the corrections `a`, `b`. -/
def Ft (a b : OTab) : TTab := ⟨addO x3T.N a, subO x3T.L b, subO x3T.T tt4⟩

/-- The longitudinal correction as computed from the table operations. -/
def aStage : OTab := mulR B quarticIns.k2i (hcO 4 (longO 4 quarticIns Yt))

/-- The Jacobian correction as computed from the table operations, given `a`. -/
def bStage (a : OTab) : OTab :=
  mulR B quarticIns.k (intVO (Nat.factorial 4) (hcO (4 - 1) (jacO (4 - 1) quarticIns (Zt a))))

/-- `[u v³] Pv - 4 [v⁴] Pu` from tables of the two entries. -/
def c43O (pu pv : OTab) : OTab := subO pv (mulO B (cstO 1 [(4, 0)]) pu)

/-- `jet_C43_0` uses only the 39 variables of `PressureRowModel`. -/
theorem jetSmall : small QS.RowLift.jet_C43_0 = true := by decide +kernel

section Sound

variable {d : PressureData} {J : Set ℝ}

/-- The row-3 chain for the extended variables. -/
theorem rep_x3 (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    RepT (vars4 d) J B (Pressure.shape d 3) x3T ∧
      Rep (vars4 d) J 3 (Pressure.Pu d (Pressure.shape d 3)) puxL ∧
      Rep (vars4 d) J 3 (Pressure.Pv d (Pressure.shape d 3)) pvxL := by
  have hI := pilotIns_ok4 h hR hP (n := 3) (by norm_num) (by norm_num)
  have hG := hI.env.guards
  have hn : 3 + 2 ≤ B := by unfold B; norm_num
  have hX2 : RepT (vars4 d) J B (Pressure.shape d 2) x2L :=
    repT_eqv hG (rep_shape hI hn 2 (by norm_num)) x2_check
  have hBF : RepT (vars4 d) J B (Pressure.beforeFree d 3 (Pressure.shape d 2)) bf3T :=
    rep_bf_split hI hX2 le_rfl (by norm_num) hn tt_check a_check b_check
  have hX3 : RepT (vars4 d) J B (Pressure.shape d 3) x3T :=
    rep_adv_split hI hBF le_rfl (by norm_num) hn pu3_check pv3_check
  have h4 : RepT (vars4 d) J (3 + 1) (Pressure.shape d 3) x3T := hX3.mono (by unfold B; norm_num)
  have hW := repT_eqv hG (rep_W hI (h4.mono (by norm_num))) wx_check
  exact ⟨hX3, rep_eqv hG (rep_PuOf hI hW h4) pux_check, rep_eqv hG (rep_PvOf hI hW h4) pvx_check⟩

/-- The Euler correction of degree 4 from `Pu`, `Pv` through degree 3. -/
theorem rep_tt4 (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    Rep (vars4 d) J B (Pressure.scalar (1 / ((4 : ℕ) : ℝ)) *
      Pressure.degreePart (Pressure.euler d (Pressure.shape d 3)) 4) tt4 := by
  obtain ⟨_, hu, hv⟩ := rep_x3 h hR hP
  have he : Rep (vars4 d) J (3 + 1) (Pressure.euler d (Pressure.shape d 3))
      (addO (shiftUO puxL) (shiftVO pvxL)) := rep_add (rep_shiftU hu) (rep_shiftV hv)
  exact rep_mul (rep_scalar_inv (by norm_num)) (rep_hc (n' := B) he le_rfl)

/-- `beforeFree d 4` of a represented triple, from a represented Euler correction and two checked
corrections (`rep_bf_split` with the Euler correction given as a representation). -/
theorem rep_bf4 {x : ℕ → ℝ → ℝ} {I : Ins} (hI : InsOk x J d 4 I) {X : Pressure.Triple} {t : TTab}
    (h : RepT x J B X t) {tt : OTab}
    (htt : Rep x J B (Pressure.scalar (1 / ((4 : ℕ) : ℝ)) * Pressure.degreePart (Pressure.euler d X) 4) tt)
    {a b : OTab} (ha : eqvO (mulR B I.k2i (hcO 4 (longO 4 I ⟨t.N, t.L, subO t.T tt⟩))) a = true)
    (hb : eqvO (mulR B I.k (intVO (Nat.factorial 4)
      (hcO (4 - 1) (jacO (4 - 1) I ⟨addO t.N a, t.L, subO t.T tt⟩)))) b = true) :
    RepT x J B (Pressure.beforeFree d 4 X) ⟨addO t.N a, subO t.L b, subO t.T tt⟩ := by
  have G := hI.env.guards
  have hY : RepT x J B
      ⟨X.N, X.L, X.T - Pressure.scalar (1 / ((4 : ℕ) : ℝ)) * Pressure.degreePart (Pressure.euler d X) 4⟩
      ⟨t.N, t.L, subO t.T tt⟩ :=
    ⟨h.1, h.2.1, rep_sub h.2.2 htt⟩
  have hZ : RepT x J B
      ⟨X.N + Pressure.axial (fun l => 1 / (2 * d.k l)) * Pressure.degreePart (Pressure.longResidual d
        ⟨X.N, X.L, X.T - Pressure.scalar (1 / ((4 : ℕ) : ℝ)) * Pressure.degreePart (Pressure.euler d X) 4⟩) 4,
        X.L, X.T - Pressure.scalar (1 / ((4 : ℕ) : ℝ)) * Pressure.degreePart (Pressure.euler d X) 4⟩
      ⟨addO t.N a, t.L, subO t.T tt⟩ :=
    ⟨rep_add hY.1 (rep_eqv G (rep_mulR G (hI.k2i B)
      (rep_hc (n' := B) (rep_long hI (hY.mono (by unfold B; omega))) le_rfl)) ha), hY.2.1, hY.2.2⟩
  exact ⟨hZ.1, rep_sub hZ.2.1 (rep_eqv G (rep_mulR G (hI.k B) (rep_intV (n := 63)
    (rep_hc (rep_jac (hI.mono (k := 4 - 1) (by norm_num) (by norm_num)) (hZ.mono (by unfold B; omega)))
      le_rfl))) hb), hZ.2.2⟩

/-- **`beforeFree d 4 (shape d 3)`** from the two checked corrections. -/
theorem rep_F (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) {a b : OTab}
    (ha : eqvO aStage a = true) (hb : eqvO (bStage a) b = true) :
    RepT (vars4 d) J B (Pressure.beforeFree d 4 (Pressure.shape d 3)) (Ft a b) :=
  rep_bf4 (quarticIns_ok h hR hP) (rep_x3 h hR hP).1 (rep_tt4 h hR hP) ha hb

theorem coeff_axial_sub (c c' : ℝ → ℝ) (l : ℝ) :
    (Pressure.axial c - Pressure.axial (fun _ => (4 : ℝ)) * Pressure.axial c').coeff (key 0 0) l =
      c l - 4 * c' l := by
  have e : key 0 0 = 0 := by simp [key]
  rw [e, Pressure.axial, Pressure.axial, Pressure.axial, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub,
    MvPolynomial.coeff_zero_C]
  rfl

end Sound

end

end QS.PressureQuartic
