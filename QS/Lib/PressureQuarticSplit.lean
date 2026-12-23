module

public import QS.Lib.PressureQuarticChainU
import Mathlib.Algebra.MvPolynomial.CommRing

/-! **The two entries of `C₄₃` by components.** The entries `[v⁴] Pu d F` and `[u v³] Pv d F`
(`F = beforeFree d 4 (shape d 3)`) as the sums of their four terms: the three terms of the dot
product `W.N ∂F.N + W.L ∂F.L + W.T ∂F.T` and the density term (`Pressure.Pu`, `Pressure.Pv`).
Each term is one small kernel check (`puPiece`, `pvPiece`, `puDen`, `pvDen`) and the sum is
one more (`pieceSum`), so no check evaluates more than one component of `W` (modulo `u` or
`u²`, `PressureQuarticTrunc`). For `Pv` the components `N`, `L` of `W` are checked tables of
their own (`pvPieceW`), and `W` modulo `u²` filters the product `speed · R` too (`WOfU`). The
products are `mulO` without reduction under `coeffO`: the kernel forms only the products of
the one entry. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureRowModel QS.PressureInput

noncomputable section

/-- `W d F` modulo `u` (from `F` modulo `u`, `u²`). -/
def wPu (a b : OTab) : TTab := WOf 4 quarticIns (ufT 0 (Ft a b)) (ufT 1 (Ft a b))

/-- `∂u F` modulo `u` (from `F` modulo `u²`). -/
def xuPu (a b : OTab) : TTab := XuO (ufT 1 (Ft a b))

/-- `W` modulo `u^(a+1)` as `WOf`, with the product `speed · R` filtered at `u`-degree `a` as well. -/
def WOfU (a n : ℕ) (I : Ins) (t₁ t₂ : TTab) : TTab :=
  ⟨addO (XlO n I t₁).N (mulRU a n I.speed (RO t₂.N)), addO (XlO n I t₁).L (mulRU a n I.speed (RO t₂.L)),
    addO (XlO n I t₁).T (mulRU a n I.speed (RO t₂.T))⟩

/-- `W d F` modulo `u²` (from `F` modulo `u²`, `u³`); its entries have `u`-degree at most 1. -/
def wPv (a b : OTab) : TTab := WOfU 1 4 quarticIns (ufT 1 (Ft a b)) (ufT 2 (Ft a b))

/-- `∂v F` modulo `u²`. -/
def xvPv (a b : OTab) : TTab := XvO (ufT 1 (Ft a b))

/-- The component `0 ↦ N`, `1 ↦ L`, otherwise `T` of a triple of tables. -/
def comp (t : TTab) : ℕ → OTab
  | 0 => t.N
  | 1 => t.L
  | _ => t.T

/-- The term `c` of the dot product in `[v⁴] Pu d F`. -/
def puPiece (a b : OTab) (c : ℕ) : OTab := coeffO 0 4 (mulO 4 (comp (wPu a b) c) (comp (xuPu a b) c))

/-- The term `c` of the dot product in `[u v³] Pv d F`. -/
def pvPiece (a b : OTab) (c : ℕ) : OTab := coeffO 1 3 (mulO 4 (comp (wPv a b) c) (comp (xvPv a b) c))

/-- The same with the component `c` of `W d F` modulo `u²` given by a checked table `w` (for `N`, `L`, whose
evaluation together with the products does not fit in 4 GB). -/
def pvPieceW (w a b : OTab) (c : ℕ) : OTab := coeffO 1 3 (mulO 4 w (comp (xvPv a b) c))

/-- The density term of `[v⁴] Pu d F`. -/
def puDen : OTab :=
  coeffO 0 4 (mulR 4 quarticIns.density (subO (shiftUO quarticIns.radial) (shiftVO quarticIns.angular)))

/-- The density term of `[u v³] Pv d F`. -/
def pvDen : OTab :=
  coeffO 1 3 (mulR 4 quarticIns.density (addO (shiftVO quarticIns.radial) (shiftUO quarticIns.angular)))

/-- The three terms of the dot product minus the density term. -/
def pieceSum (n l t dd : OTab) : OTab := subO (addO (addO n l) t) dd

section Sound

variable {d : PressureData} {J : Set ℝ}

/-- The component `0 ↦ N`, `1 ↦ L`, otherwise `T` of a triple. -/
def compP (X : Pressure.Triple) : ℕ → Pressure.Poly
  | 0 => X.N
  | 1 => X.L
  | _ => X.T

theorem repU_comp {x : ℕ → ℝ → ℝ} {n a : ℕ} {X : Pressure.Triple} {t : TTab} (h : RepUT x J n a X t) (c : ℕ) :
    RepU x J n a (compP X c) (comp t c) := by
  rcases c with _ | _ | c
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem repUT_WOfU {x : ℕ → ℝ → ℝ} {n a : ℕ} {I : Ins} {X : Pressure.Triple} {t₁ t₂ : TTab}
    (hI : InsOk x J d n I) (h₁ : RepUT x J n a X t₁) (h₂ : RepUT x J n (a + 1) X t₂) :
    RepUT x J n a (Pressure.W d X) (WOfU a n I t₁ t₂) := by
  have G := hI.env.guards
  have hX := repUT_Xl hI h₁
  have hs : RepU x J n a (Pressure.speed d.profiles) I.speed := RepU.of_rep hI.speed
  exact ⟨repU_add hX.1 (repU_mulRU G hs (repU_R h₂.1)), repU_add hX.2.1 (repU_mulRU G hs (repU_R h₂.2.1)),
    repU_add hX.2.2 (repU_mulRU G hs (repU_R h₂.2.2))⟩

theorem repU_eqv {x : ℕ → ℝ → ℝ} {n a : ℕ} {f : Pressure.Poly} {t t' : OTab} (hG : Guards x J)
    (h : RepU x J n a f t) (he : eqvO t t' = true) : RepU x J n a f t' := by
  obtain ⟨g, hg, hr⟩ := h
  exact ⟨g, hg, rep_eqv hG hr he⟩

theorem repUT_Xu {x : ℕ → ℝ → ℝ} {n a : ℕ} {X : Pressure.Triple} {t : TTab} (h : RepUT x J (n + 1) (a + 1) X t) :
    RepUT x J n a (Pressure.Xu X) (XuO t) :=
  ⟨repU_du h.1, repU_du h.2.1, repU_du h.2.2⟩

theorem repUT_Xv {x : ℕ → ℝ → ℝ} {n a : ℕ} {X : Pressure.Triple} {t : TTab} (h : RepUT x J (n + 1) a X t) :
    RepUT x J n a (Pressure.Xv X) (XvO t) :=
  ⟨repU_dv h.1, repU_dv h.2.1, repU_dv h.2.2⟩

theorem coeff_add_fn (f g : Pressure.Poly) (i j : ℕ) :
    Pressure.coeff (f + g) i j = Pressure.coeff f i j + Pressure.coeff g i j := by
  unfold Pressure.coeff
  exact coeff_add' _ _ _

theorem coeff_sub_fn (f g : Pressure.Poly) (i j : ℕ) :
    Pressure.coeff (f - g) i j = Pressure.coeff f i j - Pressure.coeff g i j := by
  unfold Pressure.coeff
  rw [MvPolynomial.coeff_sub]

/-- The coefficient of a dot product minus a term, as the sum of the coefficients of its four terms. -/
theorem axial_coeff_dot_sub (A Bt : Pressure.Triple) (g : Pressure.Poly) (i j : ℕ) :
    Pressure.axial (Pressure.coeff (Pressure.dot A Bt - g) i j) =
      Pressure.axial (Pressure.coeff (compP A 0 * compP Bt 0) i j) +
        Pressure.axial (Pressure.coeff (compP A 1 * compP Bt 1) i j) +
        Pressure.axial (Pressure.coeff (compP A 2 * compP Bt 2) i j) -
        Pressure.axial (Pressure.coeff g i j) := by
  simp only [Pressure.dot, compP, coeff_sub_fn, coeff_add_fn, Pressure.axial, MvPolynomial.C_add,
    MvPolynomial.C_sub]

/-- `[v⁴] Pu d X` from its four checked terms, for a triple `X` represented by `Ft a b`. -/
theorem rep_pu_split' {X : Pressure.Triple} {a b : OTab} (hI : InsOk (vars4 d) J d 4 quarticIns)
    (hF : RepT (vars4 d) J (4 + 1) X (Ft a b)) {n l t dd s : OTab}
    (hn : eqvO (puPiece a b 0) n = true) (hl : eqvO (puPiece a b 1) l = true)
    (ht : eqvO (puPiece a b 2) t = true) (hd : eqvO puDen dd = true)
    (hs : eqvO (pieceSum n l t dd) s = true) :
    Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (Pressure.Pu d X) 0 4)) s := by
  have G := hI.env.guards
  have hU : ∀ k : ℕ, RepUT (vars4 d) J (4 + 1) k X (ufT k (Ft a b)) := fun k => repUT_uf (RepUT.of_rep hF)
  have hw : RepUT (vars4 d) J 4 0 (Pressure.W d X) (wPu a b) :=
    repUT_WOf hI ((hU 0).mono (by norm_num) le_rfl) ((hU (0 + 1)).mono (by norm_num) le_rfl)
  have hx := repUT_Xu (n := 4) (a := 0) (hU 1)
  have hc : ∀ c : ℕ, Rep (vars4 d) J B
      (Pressure.axial (Pressure.coeff (compP (Pressure.W d X) c * compP (Pressure.Xu X) c) 0 4))
      (puPiece a b c) :=
    fun c => repU_coeff (repU_mul (repU_comp hw c) (repU_comp hx c)) le_rfl (by norm_num)
  have hD : Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (Pressure.density d.profiles *
      (Pressure.u * Pressure.radial d - Pressure.v * Pressure.angular d.profiles)) 0 4)) puDen :=
    rep_coeff (rep_mulR G hI.density (rep_sub ((rep_shiftU hI.radial).mono (by have := hI.pos; omega))
      ((rep_shiftV hI.angular).mono (by have := hI.pos; omega)))) (by norm_num)
  have hsum := rep_eqv G (rep_sub (rep_add (rep_add (rep_eqv G (hc 0) hn) (rep_eqv G (hc 1) hl))
    (rep_eqv G (hc 2) ht)) (rep_eqv G hD hd)) hs
  rw [Pressure.Pu, axial_coeff_dot_sub]
  exact hsum

/-- `[u v³] Pv d X` from its four checked terms, for a triple `X` represented by `Ft a b`. -/
theorem rep_pv_split' {X : Pressure.Triple} {a b : OTab} (hI : InsOk (vars4 d) J d 4 quarticIns)
    (hF : RepT (vars4 d) J (4 + 1) X (Ft a b)) {wn wl n l t dd s : OTab}
    (hwn : eqvO (comp (wPv a b) 0) wn = true) (hn : eqvO (pvPieceW wn a b 0) n = true)
    (hwl : eqvO (comp (wPv a b) 1) wl = true) (hl : eqvO (pvPieceW wl a b 1) l = true)
    (ht : eqvO (pvPiece a b 2) t = true) (hd : eqvO pvDen dd = true)
    (hs : eqvO (pieceSum n l t dd) s = true) :
    Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (Pressure.Pv d X) 1 3)) s := by
  have G := hI.env.guards
  have hU : ∀ k : ℕ, RepUT (vars4 d) J (4 + 1) k X (ufT k (Ft a b)) := fun k => repUT_uf (RepUT.of_rep hF)
  have hw : RepUT (vars4 d) J 4 1 (Pressure.W d X) (wPv a b) :=
    repUT_WOfU hI ((hU 1).mono (by norm_num) le_rfl) ((hU (1 + 1)).mono (by norm_num) le_rfl)
  have hx := repUT_Xv (n := 4) (a := 1) (hU 1)
  have hc : ∀ c : ℕ, Rep (vars4 d) J B
      (Pressure.axial (Pressure.coeff (compP (Pressure.W d X) c * compP (Pressure.Xv X) c) 1 3))
      (pvPiece a b c) :=
    fun c => repU_coeff (repU_mul (repU_comp hw c) (repU_comp hx c)) le_rfl (by norm_num)
  have hcW : ∀ (c : ℕ) (w : OTab), eqvO (comp (wPv a b) c) w = true → Rep (vars4 d) J B
      (Pressure.axial (Pressure.coeff (compP (Pressure.W d X) c * compP (Pressure.Xv X) c) 1 3))
      (pvPieceW w a b c) :=
    fun c w he =>
      repU_coeff (repU_mul (repU_eqv G (repU_comp hw c) he) (repU_comp hx c)) le_rfl (by norm_num)
  have hD : Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (Pressure.density d.profiles *
      (Pressure.v * Pressure.radial d + Pressure.u * Pressure.angular d.profiles)) 1 3)) pvDen :=
    rep_coeff (rep_mulR G hI.density (rep_add ((rep_shiftV hI.radial).mono (by have := hI.pos; omega))
      ((rep_shiftU hI.angular).mono (by have := hI.pos; omega)))) (by norm_num)
  have hsum := rep_eqv G (rep_sub (rep_add (rep_add (rep_eqv G (hcW 0 wn hwn) hn)
    (rep_eqv G (hcW 1 wl hwl) hl)) (rep_eqv G (hc 2) ht)) (rep_eqv G hD hd)) hs
  rw [Pressure.Pv, axial_coeff_dot_sub]
  exact hsum

/-- **`C₄₃` from the checks by components.** -/
theorem c43_of_checksS (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) {a b : OTab}
    (ha : eqvO aStage a = true) (hb : eqvO (bStage a) b = true)
    {pn pl pt pd pu wn wl vn vl vt vd pv : OTab}
    (hpn : eqvO (puPiece a b 0) pn = true) (hpl : eqvO (puPiece a b 1) pl = true)
    (hpt : eqvO (puPiece a b 2) pt = true) (hpd : eqvO puDen pd = true)
    (hps : eqvO (pieceSum pn pl pt pd) pu = true)
    (hwn : eqvO (comp (wPv a b) 0) wn = true) (hvn : eqvO (pvPieceW wn a b 0) vn = true)
    (hwl : eqvO (comp (wPv a b) 1) wl = true) (hvl : eqvO (pvPieceW wl a b 1) vl = true)
    (hvt : eqvO (pvPiece a b 2) vt = true) (hvd : eqvO pvDen vd = true)
    (hvs : eqvO (pieceSum vn vl vt vd) pv = true)
    (hfin : finalCheck 64 64 QS.RowLift.jet_C43_0 72 0 0 0 (c43O pu pv) = true) :
    ∀ l ∈ J, inputValue d QS.RowLift.jet_C43_0 l = 360 * Pressure.C d 4 3 l := by
  have hI := quarticIns_ok h hR hP
  have hF : RepT (vars4 d) J (4 + 1) (Pressure.beforeFree d 4 (Pressure.shape d 3)) (Ft a b) :=
    (rep_F h hR hP ha hb).mono (by unfold B; norm_num)
  exact c43_of_reps h (rep_pu_split' hI hF hpn hpl hpt hpd hps) (rep_pv_split' hI hF hwn hvn hwl hvl hvt hvd hvs)
    hfin

end Sound

end

end QS.PressureQuartic
