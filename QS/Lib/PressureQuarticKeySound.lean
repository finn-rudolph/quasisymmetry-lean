module

public import QS.Lib.PressureQuarticKeyDefs
import QS.Lib.CertSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! **Soundness of the degree-four coefficient checks.**

`c43_of_keys`: `QS.PressureInput.c43_input`'s statement from Boolean checks only: the keyed
comparisons of `PressureQuarticKeyDefs` (`Xl d Y` modulo `u⁴`, the pieces of `a4`, `a4` modulo
`u⁴`, the minors, `b4` modulo `u³`, `W d F` modulo `u²`) and the checks of the two entries
(`puN_check`, …, `c43_final`, unchanged, on the same literals `a4L`, `b4L`, `wvNL`, `wvLL`).
The four results below give the required representations.

- `repU_a`: `a4L` represents `a = (2k)⁻¹ [degree 4] longResidual d Y` modulo `u⁴` through degree
  5;
- `repU_b`: `b4L` represents `b = k ∫ [degree 3] jacResidual d Z dv` modulo `u³`;
- `repUT_F`: `Ft a4L b4L` represents `F = beforeFree d 4 (shape d 3)` modulo `u³` (all that
  `five_C43` reads);
- `repU_wF`: `wvNL`, `wvLL` represent the components `N`, `L` of `W d F` modulo `u²`.

Through degree 3, `Xl d Z` has the coefficients of `Xl d Y` (`degEq_xlZ`: `Z - Y = (a, 0, 0)`
with `a` homogeneous of degree 4, and `DegEq` is kept by `D`, sums and products without any
smoothness). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureRowModel QS.PressureInput MvPolynomial

noncomputable section

/-! ### The polynomials of `beforeFree d 4 (shape d 3)` -/

/-- The Euler correction. -/
def tP (d : PressureData) : Pressure.Poly :=
  Pressure.scalar (1 / ((4 : ℕ) : ℝ)) * Pressure.degreePart (Pressure.euler d (Pressure.shape d 3)) 4

/-- `Y`: the shape of degree 3 with the Euler correction. -/
def Yp (d : PressureData) : Pressure.Triple :=
  ⟨(Pressure.shape d 3).N, (Pressure.shape d 3).L, (Pressure.shape d 3).T - tP d⟩

/-- The longitudinal correction `a`. -/
def aP (d : PressureData) : Pressure.Poly :=
  Pressure.axial (fun l => 1 / (2 * d.k l)) * Pressure.degreePart (Pressure.longResidual d (Yp d)) 4

/-- `Z = Y + (a, 0, 0)`. -/
def Zp (d : PressureData) : Pressure.Triple := ⟨(Yp d).N + aP d, (Yp d).L, (Yp d).T⟩

/-- The Jacobian correction `b`. -/
def bP (d : PressureData) : Pressure.Poly :=
  Pressure.axial d.k * Pressure.integralV (Pressure.degreePart (Pressure.jacResidual d (Zp d)) (4 - 1))

theorem beforeFree_eq (d : PressureData) :
    Pressure.beforeFree d 4 (Pressure.shape d 3) = ⟨(Zp d).N, (Zp d).L - bP d, (Zp d).T⟩ := rfl

/-- The minor `c` of `(Xu Z, Xv Z)`, the factor of `(Xl d Z)_c` in `det`. -/
def minorP (d : PressureData) : ℕ → Pressure.Poly
  | 0 => (Pressure.Xu (Zp d)).L * (Pressure.Xv (Zp d)).T - (Pressure.Xu (Zp d)).T * (Pressure.Xv (Zp d)).L
  | 1 => (Pressure.Xu (Zp d)).T * (Pressure.Xv (Zp d)).N - (Pressure.Xu (Zp d)).N * (Pressure.Xv (Zp d)).T
  | _ => (Pressure.Xu (Zp d)).N * (Pressure.Xv (Zp d)).L - (Pressure.Xu (Zp d)).L * (Pressure.Xv (Zp d)).N

theorem compP_W (d : PressureData) (X : Pressure.Triple) (c : ℕ) :
    compP (Pressure.W d X) c = compP (Pressure.Xl d X) c + Pressure.speed d.profiles * Pressure.R (compP X c) := by
  rcases c with _ | _ | c <;> rfl

theorem degree_eq (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  conv_lhs => rw [← key_eq e]
  exact degree_key _ _

theorem coeff_aP (d : PressureData) (e : Fin 2 →₀ ℕ) :
    (aP d).coeff e = if e 0 + e 1 = 4 then
      (fun l => 1 / (2 * d.k l)) * (Pressure.longResidual d (Yp d)).coeff e else 0 := by
  unfold aP Pressure.axial Pressure.degreePart
  rw [coeff_C_mul, coeff_homogeneousComponent, degree_eq]
  split_ifs <;> simp

theorem aP_low (d : PressureData) : ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 ≤ 3 → (aP d).coeff e = 0 := fun e he => by
  rw [coeff_aP, if_neg (by omega)]

/-- **Through degree 3, `Xl d Z` is `Xl d Y`.** -/
theorem degEq_xlZ (d : PressureData) (c : ℕ) :
    DegEq 3 (compP (Pressure.Xl d (Yp d)) c) (compP (Pressure.Xl d (Zp d)) c) := by
  -- The argument works for any initial triple. Keep its shape out of reduction.
  unfold Zp
  generalize Yp d = Y
  have hN : DegEq 3 Y.N (Y.N + aP d) := (DegEq.add_zero (aP_low d)).symm
  rcases c with _ | _ | c
  · exact ((hN.D.add (DegEq.refl _ _)).sub (DegEq.refl _ _))
  · exact (DegEq.refl _ _).add ((DegEq.refl _ _).mul hN)
  · exact (DegEq.refl _ _).sub ((DegEq.refl _ _).mul hN)

theorem axial_coeff_aP (d : PressureData) (i : ℕ) (hi : i ≤ 4) :
    Pressure.axial (Pressure.coeff (aP d) i (4 - i)) =
      Pressure.axial (fun l => 1 / (2 * d.k l)) *
        (Pressure.axial (Pressure.coeff (compP (Pressure.W d (Yp d)) 0 * compP (Pressure.Xl d (Yp d)) 0) i (4 - i)) +
          Pressure.axial (Pressure.coeff (compP (Pressure.W d (Yp d)) 1 * compP (Pressure.Xl d (Yp d)) 1) i (4 - i)) +
          Pressure.axial (Pressure.coeff (compP (Pressure.W d (Yp d)) 2 * compP (Pressure.Xl d (Yp d)) 2) i (4 - i)) -
          Pressure.axial (Pressure.coeff (Pressure.density d.profiles * Pressure.longitudinal d.profiles) i
            (4 - i))) := by
  rw [← axial_coeff_dot_sub]
  have e : Pressure.coeff (aP d) i (4 - i) =
      (fun l => 1 / (2 * d.k l)) * Pressure.coeff (Pressure.longResidual d (Yp d)) i (4 - i) := by
    unfold Pressure.coeff
    rw [coeff_aP, if_pos (by simp; omega)]
  rw [e, Pressure.axial, Pressure.axial, Pressure.axial, C_mul]
  rfl

theorem coeff_bP (d : PressureData) (i : ℕ) (hi : i ≤ 3) :
    Pressure.coeff (bP d) i (4 - i) = fun l => d.k l *
      ((Pressure.jacResidual d (Zp d)).coeff (key i (3 - i)) l / ((4 - i : ℕ) : ℝ)) := by
  funext l
  have h4 : 4 - i = (3 - i) + 1 := by omega
  show (bP d).coeff (key i (4 - i)) l = _
  unfold bP Pressure.axial
  rw [coeff_C_mul, Pi.mul_apply, h4, coeff_integralV, Pressure.degreePart, coeff_homogeneousComponent,
    degree_key, if_pos (by omega)]
  push_cast
  ring

theorem bP_hom (d : PressureData) (i j : ℕ) (hij : i + j ≠ 4) : (bP d).coeff (key i j) = 0 := by
  funext l
  unfold bP Pressure.axial
  rw [coeff_C_mul, Pi.mul_apply]
  rcases j with _ | j
  · rw [coeff_integralV_zero]
    simp
  · rw [coeff_integralV, Pressure.degreePart, coeff_homogeneousComponent, degree_key, if_neg (by omega)]
    simp

theorem coeff_jac (d : PressureData) (i : ℕ) :
    (Pressure.jacResidual d (Zp d)).coeff (key i (3 - i)) =
      Pressure.coeff (minorP d 0 * compP (Pressure.Xl d (Zp d)) 0) i (3 - i) +
        Pressure.coeff (minorP d 1 * compP (Pressure.Xl d (Zp d)) 1) i (3 - i) +
        Pressure.coeff (minorP d 2 * compP (Pressure.Xl d (Zp d)) 2) i (3 - i) -
        Pressure.coeff (Pressure.density d.profiles) i (3 - i) := by
  show (Pressure.jacResidual d (Zp d)).coeff (Finsupp.single 0 i + Finsupp.single 1 (3 - i)) = _
  simp only [Pressure.jacResidual, Pressure.det, minorP, compP, Pressure.coeff, coeff_sub, coeff_add']

section Sound

variable {d : PressureData} {J : Set ℝ}

theorem repT_comp {x : ℕ → ℝ → ℝ} {n : ℕ} {X : Pressure.Triple} {t : TTab} (h : RepT x J n X t) (c : ℕ) :
    Rep x J n (compP X c) (comp t c) := by
  rcases c with _ | _ | c
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem repUT_XlL {x : ℕ → ℝ → ℝ} {n a : ℕ} {I : Ins} {X : Pressure.Triple} {t : TTab}
    (hI : InsOk x J d n I) (h : RepUT x J n a X t) : RepUT x J n a (Pressure.Xl d X) (XlL n I t) :=
  ⟨repU_sub (repU_add (repU_D hI.env h.1) (repU_mul (RepU.of_rep (hI.k n)) h.2.2))
      (repU_mul (RepU.of_rep (hI.τ n)) h.2.1),
    repU_add (repU_D hI.env h.2.1) (repU_mul (RepU.of_rep (hI.τ n)) h.1),
    repU_sub (repU_add (RepU.of_rep rep_one) (repU_D hI.env h.2.2)) (repU_mul (RepU.of_rep (hI.k n)) h.1)⟩

/-! The three triples over a free table `t` (as in `rep_bf4`): with `t := x3T` the computed tables
are only unfolded, never evaluated, when these are matched against `Yt`, `ZK`, `Ft a4L b4L`. -/

theorem repT_Ymk {x : ℕ → ℝ → ℝ} {n : ℕ} {X : Pressure.Triple} {P : Pressure.Poly} {t : TTab} {tt : OTab}
    (h : RepT x J n X t) (htt : Rep x J n P tt) :
    RepT x J n ⟨X.N, X.L, X.T - P⟩ ⟨t.N, t.L, subO t.T tt⟩ :=
  ⟨h.1, h.2.1, rep_sub h.2.2 htt⟩

theorem repUT_Zmk {x : ℕ → ℝ → ℝ} {n m a : ℕ} {Y : Pressure.Triple} {A : Pressure.Poly} {t : TTab}
    {tt al : OTab} (hm : m ≤ n) (hY : RepT x J n Y ⟨t.N, t.L, subO t.T tt⟩) (ha : RepU x J m a A al) :
    RepUT x J m a ⟨Y.N + A, Y.L, Y.T⟩ ⟨addO t.N al, t.L, subO t.T tt⟩ :=
  ⟨repU_add (RepU.of_rep (hY.1.mono hm)) ha, RepU.of_rep (hY.2.1.mono hm), RepU.of_rep (hY.2.2.mono hm)⟩

theorem repUT_Fmk {x : ℕ → ℝ → ℝ} {m a : ℕ} {Z : Pressure.Triple} {Bp : Pressure.Poly} {t : TTab}
    {tt al bl : OTab} (hZ : RepUT x J m a Z ⟨addO t.N al, t.L, subO t.T tt⟩) (hb : RepU x J m a Bp bl) :
    RepUT x J m a ⟨Z.N, Z.L - Bp, Z.T⟩ ⟨addO t.N al, subO t.L bl, subO t.T tt⟩ :=
  ⟨hZ.1, repU_sub hZ.2.1 hb, hZ.2.2⟩

theorem rep_Y (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d) :
    RepT (vars4 d) J B (Yp d) Yt :=
  repT_Ymk (rep_x3 h hR hP).1 (rep_tt4 h hR hP)

/-- **`Xl d Y` modulo `u⁴`** from the keyed checks of `xlYT`. -/
theorem repU_xlY (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (hk : ∀ c, c ≤ 2 → keyChk (comp (XlL 4 quarticIns Yt) c) (comp xlYT c) (keysU 3 4) = true)
    (c : ℕ) (hc : c ≤ 2) :
    RepU (vars4 d) J 4 3 (compP (Pressure.Xl d (Yp d)) c) (comp xlYT c) := by
  have hI := quarticIns_ok h hR hP
  have hY := rep_Y h hR hP
  have hX : RepUT (vars4 d) J 4 3 (Pressure.Xl d (Yp d)) (XlL 4 quarticIns Yt) :=
    repUT_XlL hI (RepUT.of_rep ⟨hY.1.mono (by unfold B; omega), hY.2.1.mono (by unfold B; omega),
      hY.2.2.mono (by unfold B; omega)⟩)
  rcases c with _ | _ | _ | c
  · exact repU_of_keyChk hI.env.guards hX.1 (by decide) (hk 0 (by omega))
  · exact repU_of_keyChk hI.env.guards hX.2.1 (by decide) (hk 1 (by omega))
  · exact repU_of_keyChk hI.env.guards hX.2.2 (by decide) (hk 2 (by omega))
  · omega

/-- `W d Y` modulo `u⁴`. -/
theorem repU_wY (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (hk : ∀ c, c ≤ 2 → keyChk (comp (XlL 4 quarticIns Yt) c) (comp xlYT c) (keysU 3 4) = true)
    (c : ℕ) (hc : c ≤ 2) :
    RepU (vars4 d) J 4 3 (compP (Pressure.W d (Yp d)) c) (wYK c) := by
  have hI := quarticIns_ok h hR hP
  rw [compP_W]
  exact repU_add (repU_xlY h hR hP hk c hc)
    (RepU.of_rep (rep_mul hI.speed (rep_R ((repT_comp (rep_Y h hR hP) c).mono (by unfold B; omega)))))

/-- **`a` modulo `u⁴`** through degree 5 from the pieces and the four keys. -/
theorem repU_a (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (hk : ∀ c, c ≤ 2 → keyChk (comp (XlL 4 quarticIns Yt) c) (comp xlYT c) (keysU 3 4) = true)
    (hpa : ∀ c i, c ≤ 2 → i ≤ 3 → eqvO (paExpr c i) (paL c i) = true)
    (haK : ∀ i, i ≤ 3 → eqvO (aKey i) (coeffO i (4 - i) a4L) = true)
    (hE : (keysU 3 5).all (fun k => Nat.beq (k.1 + k.2) 4 ||
      isNil (lookT QS.PressureQuartic.Data.a4_T k.1 k.2)) = true) :
    RepU (vars4 d) J 5 3 (aP d) a4L := by
  have hI := quarticIns_ok h hR hP
  have G := hI.env.guards
  have hpiece : ∀ c i, c ≤ 2 → i ≤ 3 → Rep (vars4 d) J B (Pressure.axial (Pressure.coeff
      (compP (Pressure.W d (Yp d)) c * compP (Pressure.Xl d (Yp d)) c) i (4 - i))) (paL c i) :=
    fun c i hc hi => rep_eqv G (repU_coeff (n' := B) (repU_mul (repU_wY h hR hP hk c hc)
      (repU_xlY h hR hP hk c hc)) hi (by omega)) (hpa c i hc hi)
  have hkey : ∀ i, i ≤ 3 → Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (aP d) i (4 - i))) (aKey i) :=
    fun i hi => by
      rw [axial_coeff_aP d i (by omega)]
      exact rep_mulR G (hI.k2i B) (rep_sub (rep_add (rep_add (hpiece 0 i (by omega) hi)
        (hpiece 1 i (by omega) hi)) (hpiece 2 i (by omega) hi))
        (rep_coeff (rep_mul hI.density hI.longitudinal) (by omega)))
  show RepU (vars4 d) J 5 3 (aP d)
    (some (QS.PressureQuartic.Data.a4_N, QS.PressureQuartic.Data.a4_T))
  refine repU_of_hom (m := 4) (by decide) (fun i j hij => ?_) hE (fun i hi _ l hl => ?_)
  · rw [coeff_aP, key_apply0, key_apply1, if_neg hij]
  · exact val_of_rep_coeffO (rep_eqv G (hkey i hi) (haK i hi)) l hl

/-- `Z` modulo `u⁴` through degree 5. -/
theorem repUT_Z (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (ha : RepU (vars4 d) J 5 3 (aP d) a4L) : RepUT (vars4 d) J 5 3 (Zp d) ZK :=
  repUT_Zmk (t := x3T) (tt := tt4) (by unfold B; omega) (rep_Y h hR hP) ha

/-- **The minors** modulo `u³` through degree 3. -/
theorem repU_minor (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (ha : RepU (vars4 d) J 5 3 (aP d) a4L)
    (hm : ∀ c, c ≤ 2 → keyChk (minorK c) (mnL c) (keysU 2 3) = true) (c : ℕ) (hc : c ≤ 2) :
    RepU (vars4 d) J 3 2 (minorP d c) (mnL c) := by
  have G := (quarticIns_ok h hR hP).env.guards
  have hZ := repUT_Z h hR hP ha
  have hu := repUT_Xu (n := 3) (a := 2) (hZ.mono (by norm_num) (by norm_num))
  have hv := repUT_Xv (n := 3) (a := 2) (hZ.mono (by norm_num) (by norm_num))
  rcases c with _ | _ | _ | c
  · exact repU_of_keyChk G (repU_sub (repU_mul hu.2.1 hv.2.2) (repU_mul hu.2.2 hv.2.1)) (by decide)
      (hm 0 (by omega))
  · exact repU_of_keyChk G (repU_sub (repU_mul hu.2.2 hv.1) (repU_mul hu.1 hv.2.2)) (by decide)
      (hm 1 (by omega))
  · exact repU_of_keyChk G (repU_sub (repU_mul hu.1 hv.2.1) (repU_mul hu.2.1 hv.1)) (by decide)
      (hm 2 (by omega))
  · omega

/-- **`b` modulo `u³`** through degree 5 from the minors and the three keys. -/
theorem repU_b (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (hk : ∀ c, c ≤ 2 → keyChk (comp (XlL 4 quarticIns Yt) c) (comp xlYT c) (keysU 3 4) = true)
    (ha : RepU (vars4 d) J 5 3 (aP d) a4L)
    (hm : ∀ c, c ≤ 2 → keyChk (minorK c) (mnL c) (keysU 2 3) = true)
    (hbK : ∀ i, i ≤ 2 → eqvO (bKey i) (coeffO i (4 - i) b4L) = true)
    (hE : (keysU 2 5).all (fun k => Nat.beq (k.1 + k.2) 4 ||
      isNil (lookT QS.PressureQuartic.Data.b4_T k.1 k.2)) = true) :
    RepU (vars4 d) J 5 2 (bP d) b4L := by
  have hI := quarticIns_ok h hR hP
  have G := hI.env.guards
  have hzl : ∀ c, c ≤ 2 → RepU (vars4 d) J 3 2 (compP (Pressure.Xl d (Zp d)) c) (comp xlYT c) :=
    fun c hc => ((repU_xlY h hR hP hk c hc).mono (by norm_num) (by norm_num)).congr_deg (degEq_xlZ d c)
  have hpc : ∀ c i, c ≤ 2 → i ≤ 2 → Rep (vars4 d) J B (Pressure.axial (Pressure.coeff
      (minorP d c * compP (Pressure.Xl d (Zp d)) c) i (3 - i))) (coeffO i (3 - i) (mulO 3 (mnL c) (comp xlYT c))) :=
    fun c i hc hi => repU_coeff (repU_mul (repU_minor h hR hP ha hm c hc) (hzl c hc)) hi (by omega)
  have hkey : ∀ i, i ≤ 2 → Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (bP d) i (4 - i))) (bKey i) := by
    intro i hi
    have hj : Rep (vars4 d) J B (Pressure.axial ((Pressure.jacResidual d (Zp d)).coeff (key i (3 - i))))
        (jacKey i) := by
      rw [coeff_jac]
      have := rep_sub (rep_add (rep_add (hpc 0 i (by omega) hi) (hpc 1 i (by omega) hi)) (hpc 2 i (by omega) hi))
        (rep_coeff (n' := B) hI.density (show i + (3 - i) ≤ 4 by omega))
      exact Rep.congr this (by simp only [Pressure.axial, C_add, C_sub])
    have hs := rep_scaleO (m := 4 - i) (by omega) hj
    have := rep_mulR G (hI.k B) hs
    rw [coeff_bP d i (by omega)]
    exact Rep.congr this (by rw [Pressure.axial, Pressure.axial, Pressure.axial, ← C_mul]; rfl)
  show RepU (vars4 d) J 5 2 (bP d)
    (some (QS.PressureQuartic.Data.b4_N, QS.PressureQuartic.Data.b4_T))
  refine repU_of_hom (m := 4) (by decide) (fun i j hij => bP_hom d i j hij) hE (fun i hi _ l hl => ?_)
  exact val_of_rep_coeffO (rep_eqv G (hkey i hi) (hbK i hi)) l hl

/-- **`F = beforeFree d 4 (shape d 3)` modulo `u³`.** -/
theorem repUT_F (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (ha : RepU (vars4 d) J 5 3 (aP d) a4L) (hb : RepU (vars4 d) J 5 2 (bP d) b4L) :
    RepUT (vars4 d) J 5 2 (Pressure.beforeFree d 4 (Pressure.shape d 3)) (Ft a4L b4L) := by
  rw [beforeFree_eq]
  exact repUT_Fmk (t := x3T) (tt := tt4) (al := a4L) ((repUT_Z h hR hP ha).mono le_rfl (by norm_num)) hb

/-- **`W d F` modulo `u²`**, components `N`, `L`, from the keyed checks against `wvNL`, `wvLL`. -/
theorem repU_wF (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (hF : RepUT (vars4 d) J 5 2 (Pressure.beforeFree d 4 (Pressure.shape d 3)) (Ft a4L b4L))
    {N : ℕ} {T : Table} (hN : N ≠ 0) (c : ℕ) (hc : c ≤ 1)
    (hw : keyChk (wFK c) (some (N, T)) (keysU 1 4) = true) :
    RepU (vars4 d) J 4 1 (compP (Pressure.W d (Pressure.beforeFree d 4 (Pressure.shape d 3))) c) (some (N, T)) := by
  have hI := quarticIns_ok h hR hP
  have hx := repUT_XlL hI (repUT_uf (hF.mono (n' := 4) (a' := 1) (by norm_num) (by norm_num)))
  have hr := repU_R (repU_comp (repUT_uf (hF.mono (n' := 4) (a' := 2) (by norm_num) le_rfl)) c)
  have hwc : RepU (vars4 d) J 4 1 (compP (Pressure.W d (Pressure.beforeFree d 4 (Pressure.shape d 3))) c)
      (wFK c) := by
    rw [compP_W]
    exact repU_add (repU_comp hx c) (repU_mul (RepU.of_rep hI.speed) hr)
  exact repU_of_keyChk hI.env.guards hwc hN hw

/-! ### The two entries, from `F` modulo `u³` (`rep_pu_split'`, `rep_pv_split'`) -/

/-- `[v⁴] Pu d X` from its four checked terms, for `X` represented modulo `u³` by `Ft a b`. -/
theorem rep_pu_splitU {X : Pressure.Triple} {a b : OTab} (hI : InsOk (vars4 d) J d 4 quarticIns)
    (hF : RepUT (vars4 d) J (4 + 1) 2 X (Ft a b)) {n l t dd s : OTab}
    (hn : eqvO (puPiece a b 0) n = true) (hl : eqvO (puPiece a b 1) l = true)
    (ht : eqvO (puPiece a b 2) t = true) (hd : eqvO puDen dd = true)
    (hs : eqvO (pieceSum n l t dd) s = true) :
    Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (Pressure.Pu d X) 0 4)) s := by
  have G := hI.env.guards
  have hU : ∀ k : ℕ, k ≤ 2 → RepUT (vars4 d) J (4 + 1) k X (ufT k (Ft a b)) :=
    fun k hk => repUT_uf (hF.mono le_rfl hk)
  have hw : RepUT (vars4 d) J 4 0 (Pressure.W d X) (wPu a b) :=
    repUT_WOf hI ((hU 0 (by norm_num)).mono (by norm_num) le_rfl) ((hU (0 + 1) (by norm_num)).mono (by norm_num) le_rfl)
  have hx := repUT_Xu (n := 4) (a := 0) (hU 1 (by norm_num))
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

/-- `[u v³] Pv d X` from its four checked terms, with the components `N`, `L` of `W d X` modulo `u²` given. -/
theorem rep_pv_splitU {X : Pressure.Triple} {a b : OTab} (hI : InsOk (vars4 d) J d 4 quarticIns)
    (hF : RepUT (vars4 d) J (4 + 1) 2 X (Ft a b)) {wn wl n l t dd s : OTab}
    (hwn : RepU (vars4 d) J 4 1 (compP (Pressure.W d X) 0) wn) (hn : eqvO (pvPieceW wn a b 0) n = true)
    (hwl : RepU (vars4 d) J 4 1 (compP (Pressure.W d X) 1) wl) (hl : eqvO (pvPieceW wl a b 1) l = true)
    (ht : eqvO (pvPiece a b 2) t = true) (hd : eqvO pvDen dd = true)
    (hs : eqvO (pieceSum n l t dd) s = true) :
    Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (Pressure.Pv d X) 1 3)) s := by
  have G := hI.env.guards
  have hU : ∀ k : ℕ, k ≤ 2 → RepUT (vars4 d) J (4 + 1) k X (ufT k (Ft a b)) :=
    fun k hk => repUT_uf (hF.mono le_rfl hk)
  have hw : RepUT (vars4 d) J 4 1 (Pressure.W d X) (wPv a b) :=
    repUT_WOfU hI ((hU 1 (by norm_num)).mono (by norm_num) le_rfl) ((hU (1 + 1) (by norm_num)).mono (by norm_num) le_rfl)
  have hx := repUT_Xv (n := 4) (a := 1) (hU 1 (by norm_num))
  have hT : Rep (vars4 d) J B
      (Pressure.axial (Pressure.coeff (compP (Pressure.W d X) 2 * compP (Pressure.Xv X) 2) 1 3))
      (pvPiece a b 2) :=
    repU_coeff (repU_mul (repU_comp hw 2) (repU_comp hx 2)) le_rfl (by norm_num)
  have hW : ∀ (c : ℕ) (w : OTab), RepU (vars4 d) J 4 1 (compP (Pressure.W d X) c) w → Rep (vars4 d) J B
      (Pressure.axial (Pressure.coeff (compP (Pressure.W d X) c * compP (Pressure.Xv X) c) 1 3))
      (pvPieceW w a b c) :=
    fun c w hw' => repU_coeff (repU_mul hw' (repU_comp hx c)) le_rfl (by norm_num)
  have hD : Rep (vars4 d) J B (Pressure.axial (Pressure.coeff (Pressure.density d.profiles *
      (Pressure.v * Pressure.radial d + Pressure.u * Pressure.angular d.profiles)) 1 3)) pvDen :=
    rep_coeff (rep_mulR G hI.density (rep_add ((rep_shiftV hI.radial).mono (by have := hI.pos; omega))
      ((rep_shiftU hI.angular).mono (by have := hI.pos; omega)))) (by norm_num)
  have hsum := rep_eqv G (rep_sub (rep_add (rep_add (rep_eqv G (hW 0 wn hwn) hn)
    (rep_eqv G (hW 1 wl hwl) hl)) (rep_eqv G hT ht)) (rep_eqv G hD hd)) hs
  rw [Pressure.Pv, axial_coeff_dot_sub]
  exact hsum

/-- **`C₄₃` from the keyed checks** and the checks of the two entries. -/
theorem c43_of_keys (h : d.RegularOn J) (hR : d.RatesOn J) (hP : PilotRegime d)
    (hk : ∀ c, c ≤ 2 → keyChk (comp (XlL 4 quarticIns Yt) c) (comp xlYT c) (keysU 3 4) = true)
    (hpa : ∀ c i, c ≤ 2 → i ≤ 3 → eqvO (paExpr c i) (paL c i) = true)
    (haK : ∀ i, i ≤ 3 → eqvO (aKey i) (coeffO i (4 - i) a4L) = true)
    (haE : (keysU 3 5).all (fun k => Nat.beq (k.1 + k.2) 4 ||
      isNil (lookT QS.PressureQuartic.Data.a4_T k.1 k.2)) = true)
    (hm : ∀ c, c ≤ 2 → keyChk (minorK c) (mnL c) (keysU 2 3) = true)
    (hbK : ∀ i, i ≤ 2 → eqvO (bKey i) (coeffO i (4 - i) b4L) = true)
    (hbE : (keysU 2 5).all (fun k => Nat.beq (k.1 + k.2) 4 ||
      isNil (lookT QS.PressureQuartic.Data.b4_T k.1 k.2)) = true)
    (hwN : keyChk (wFK 0) wvNL (keysU 1 4) = true) (hwL : keyChk (wFK 1) wvLL (keysU 1 4) = true)
    {pn pl pt pd pu vn vl vt vd pv : OTab}
    (hpn : eqvO (puPiece a4L b4L 0) pn = true) (hpl : eqvO (puPiece a4L b4L 1) pl = true)
    (hpt : eqvO (puPiece a4L b4L 2) pt = true) (hpd : eqvO puDen pd = true)
    (hps : eqvO (pieceSum pn pl pt pd) pu = true)
    (hvn : eqvO (pvPieceW wvNL a4L b4L 0) vn = true) (hvl : eqvO (pvPieceW wvLL a4L b4L 1) vl = true)
    (hvt : eqvO (pvPiece a4L b4L 2) vt = true) (hvd : eqvO pvDen vd = true)
    (hvs : eqvO (pieceSum vn vl vt vd) pv = true)
    (hfin : finalCheck 64 64 QS.RowLift.jet_C43_0 72 0 0 0 (c43O pu pv) = true) :
    ∀ l ∈ J, inputValue d QS.RowLift.jet_C43_0 l = 360 * Pressure.C d 4 3 l := by
  have hI := quarticIns_ok h hR hP
  have ha := repU_a h hR hP hk hpa haK haE
  have hb := repU_b h hR hP hk ha hm hbK hbE
  have hF := repUT_F h hR hP ha hb
  have hwn := repU_wF h hR hP hF (N := QS.PressureQuartic.Data.wvN_N) (by decide) 0 (by norm_num) hwN
  have hwl := repU_wF h hR hP hF (N := QS.PressureQuartic.Data.wvL_N) (by decide) 1 (by norm_num) hwL
  exact c43_of_reps h (rep_pu_splitU hI hF hpn hpl hpt hpd hps)
    (rep_pv_splitU hI hF hwn hvn hwl hvl hvt hvd hvs) hfin

end Sound

end

end QS.PressureQuartic
