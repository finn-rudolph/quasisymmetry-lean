module

public import QS.Lib.PressureInputTable
public import QS.Defs.PressureShape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! **The shape recurrence on tables.**

Every definition of `QS/Defs/PressureShape.lean` (see `statements/PressureRows.md`) has a
table version here, built from the table operations of `PressureInputTable`, with the same
structure and the same order of operations: `dotO`, `detO`, `XuO`, `XvO`, `XlO`, `WO`, `PuO`,
`PvO`, `eulerO`, `longO`, `jacO`, `terminalO`, `leadingO`, `bfO` (`beforeFree`), `freeO`,
`advO` (`advance`), `shapeO`.

The inputs (`Ins`) are tables for `k, τ, σ, 1/k, 1/(2k)`, the value of `1/(n k)`, the rate
list of the derivative, and the five source polynomials of `QS/Defs/PressureSources.lean` at a
total degree `n` (`InsOk`). `rep_shape` then represents the shape through degree `m ≤ n`
exactly (at degree `B`), and `rep_terminal` the terminal polynomial of any represented triple.
Products are truncated at `n` where the factors are not exact (the residuals) and at `B` where
both are (the solved shape). -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert

attribute [local semireducible] Rep

noncomputable section

/-- Tables of the three components of a triple. -/
structure TTab where
  N : OTab
  L : OTab
  T : OTab

def RepT (x : ℕ → ℝ → ℝ) (J : Set ℝ) (n : ℕ) (X : Pressure.Triple) (t : TTab) : Prop :=
  Rep x J n X.N t.N ∧ Rep x J n X.L t.L ∧ Rep x J n X.T t.T

/-- The degree of the exact products (shape, scalars, solved terms). -/
def B : ℕ := 64

/-- The input tables of the recursion. -/
structure Ins where
  rs : List (ℕ × CPoly)
  cs : List ℕ
  k : OTab
  τ : OTab
  σ : OTab
  ki : OTab
  k2i : OTab
  nk : CPoly
  density : OTab
  longitudinal : OTab
  radial : OTab
  angular : OTab
  speed : OTab

/-- The input tables represent the inputs of `d` (the sources through degree `n`). -/
structure InsOk (x : ℕ → ℝ → ℝ) (J : Set ℝ) (d : PressureData) (n : ℕ) (I : Ins) : Prop where
  pos : 1 ≤ n
  env : Env x J I.rs I.cs
  k : ∀ m, Rep x J m (Pressure.axial d.k) I.k
  τ : ∀ m, Rep x J m (Pressure.axial d.τ) I.τ
  σ : ∀ m, Rep x J m (Pressure.axial d.σ) I.σ
  ki : ∀ m, Rep x J m (Pressure.axial fun l => (d.k l)⁻¹) I.ki
  k2i : ∀ m, Rep x J m (Pressure.axial fun l => 1 / (2 * d.k l)) I.k2i
  nk : ∀ l ∈ J, (d.profiles.n)⁻¹ * (d.k l)⁻¹ = val x l I.nk
  density : Rep x J n (Pressure.density d.profiles) I.density
  longitudinal : Rep x J n (Pressure.longitudinal d.profiles) I.longitudinal
  radial : Rep x J (n - 1) (Pressure.radial d) I.radial
  angular : Rep x J (n - 1) (Pressure.angular d.profiles) I.angular
  speed : Rep x J n (Pressure.speed d.profiles) I.speed

/-! ### Table versions of `QS/Defs/PressureShape.lean` -/

def oneO : OTab := cstO 1 [(1, 0)]

def dotO (n : ℕ) (a b : TTab) : OTab :=
  addO (addO (mulR n a.N b.N) (mulR n a.L b.L)) (mulR n a.T b.T)

def detO (n : ℕ) (a b c : TTab) : OTab :=
  addO (addO (mulR n (subO (mulR n a.L b.T) (mulR n a.T b.L)) c.N)
      (mulR n (subO (mulR n a.T b.N) (mulR n a.N b.T)) c.L))
    (mulR n (subO (mulR n a.N b.L) (mulR n a.L b.N)) c.T)

def XuO (t : TTab) : TTab := ⟨duO t.N, duO t.L, duO t.T⟩

def XvO (t : TTab) : TTab := ⟨dvO t.N, dvO t.L, dvO t.T⟩

/-- The arclength derivative followed by the guard reduction and the gcd normalization. -/
def DR (I : Ins) (t : OTab) : OTab := divO (redO (DO I.rs I.cs t))

def XlO (n : ℕ) (I : Ins) (t : TTab) : TTab :=
  ⟨subO (addO (DR I t.N) (mulR n I.k t.T)) (mulR n I.τ t.L),
    addO (DR I t.L) (mulR n I.τ t.N),
    subO (addO oneO (DR I t.T)) (mulR n I.k t.N)⟩

def WO (n : ℕ) (I : Ins) (t : TTab) : TTab :=
  ⟨addO (XlO n I t).N (mulR n I.speed (RO t.N)), addO (XlO n I t).L (mulR n I.speed (RO t.L)),
    addO (XlO n I t).T (mulR n I.speed (RO t.T))⟩

/-- `Pu` from a table `w` of `W d X`. -/
def PuOf (n : ℕ) (I : Ins) (w t : TTab) : OTab :=
  subO (dotO n w (XuO t)) (mulR n I.density (subO (shiftUO I.radial) (shiftVO I.angular)))

/-- `Pv` from a table `w` of `W d X`. -/
def PvOf (n : ℕ) (I : Ins) (w t : TTab) : OTab :=
  subO (dotO n w (XvO t)) (mulR n I.density (addO (shiftVO I.radial) (shiftUO I.angular)))

def PuO (n : ℕ) (I : Ins) (t : TTab) : OTab := PuOf n I (WO n I t) t

def PvO (n : ℕ) (I : Ins) (t : TTab) : OTab := PvOf n I (WO n I t) t

def eulerO (n : ℕ) (I : Ins) (t : TTab) : OTab :=
  addO (mulO n uO (PuO n I t)) (mulO n vO (PvO n I t))

def longO (n : ℕ) (I : Ins) (t : TTab) : OTab :=
  subO (dotO n (WO n I t) (XlO n I t)) (mulO n I.density I.longitudinal)

def jacO (n : ℕ) (I : Ins) (t : TTab) : OTab :=
  subO (detO n (XuO t) (XvO t) (XlO n I t)) I.density

/-- The terminal polynomial from tables of `Pu` and `Pv`. -/
def termOf (n : ℕ) (pu pv : OTab) (m : ℕ) : OTab :=
  mulO n (cstO (m + 1) [(1, 0)]) (hcO (m - 1) (subO (duO pv) (dvO pu)))

def terminalO (n : ℕ) (I : Ins) (t : TTab) (m : ℕ) : OTab := termOf n (PuO n I t) (PvO n I t) m

def leadingO (I : Ins) : TTab :=
  ⟨mulO B I.ki uO, mulO B I.k (addO (mulO B I.σ uO) vO), zeroO⟩

def bfO (n : ℕ) (I : Ins) (m : ℕ) (t : TTab) : TTab :=
  let tt := mulO B (cstO m [(1, 0)]) (hcO m (eulerO n I t))
  let Y : TTab := ⟨t.N, t.L, subO t.T tt⟩
  let a := mulR B I.k2i (hcO m (longO n I Y))
  let Z : TTab := ⟨addO Y.N a, Y.L, Y.T⟩
  -- Only the degree m − 1 part enters the correction. InsOk requires a positive cutoff.
  let b := mulR B I.k (intVO (Nat.factorial m) (hcO (m - 1) (jacO (max 1 (m - 1)) I Z)))
  ⟨Z.N, subO Z.L b, Z.T⟩

def freeO (I : Ins) (m : ℕ) (term : OTab) : OTab :=
  mulR B (cstO (m * (m - 1)) (shiftP ((m + 1 : ℕ) : ℤ) 0 I.nk)) (coeffO (m - 1 - 1) 1 term)

/-- `advance` from the table `bf` of `beforeFree` and the table `term` of its terminal polynomial. -/
def advTOf (I : Ins) (m : ℕ) (bf : TTab) (term : OTab) : TTab :=
  ⟨bf.N, addO bf.L (mulO B (freeO I m term) (powO B uO m)), bf.T⟩

/-- `advance` from the table `bf` of `beforeFree`. -/
def advT (n : ℕ) (I : Ins) (m : ℕ) (bf : TTab) : TTab := advTOf I m bf (terminalO n I bf m)

def advO (n : ℕ) (I : Ins) (m : ℕ) (t : TTab) : TTab := advT n I m (bfO n I m t)

def shapeO (n : ℕ) (I : Ins) : ℕ → TTab
  | 0 => ⟨zeroO, zeroO, zeroO⟩
  | 1 => leadingO I
  | m + 2 => advO n I (m + 2) (shapeO n I (m + 1))

/-! ### Soundness -/

section Sound

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData} {n : ℕ} {I : Ins}

theorem RepT.mono {m : ℕ} {X : Pressure.Triple} {t : TTab} (h : RepT x J n X t) (hm : m ≤ n) :
    RepT x J m X t :=
  ⟨h.1.mono hm, h.2.1.mono hm, h.2.2.mono hm⟩

/-- The input facts hold at every lower degree `k ≥ 1` (the tables stay the same). -/
theorem InsOk.mono (hI : InsOk x J d n I) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : InsOk x J d k I where
  pos := hk
  env := hI.env
  k := hI.k
  τ := hI.τ
  σ := hI.σ
  ki := hI.ki
  k2i := hI.k2i
  nk := hI.nk
  density := hI.density.mono hkn
  longitudinal := hI.longitudinal.mono hkn
  radial := hI.radial.mono (by omega)
  angular := hI.angular.mono (by omega)
  speed := hI.speed.mono hkn

theorem rep_scalar_inv {m : ℕ} (hm : m ≠ 0) {k : ℕ} :
    Rep x J k (Pressure.scalar (1 / (m : ℝ))) (cstO m [(1, 0)]) :=
  rep_axial fun l _ => by
    rw [val_one]
    field_simp

theorem rep_dot (hG : Guards x J) {a b : Pressure.Triple} {ta tb : TTab} (ha : RepT x J n a ta)
    (hb : RepT x J n b tb) : Rep x J n (Pressure.dot a b) (dotO n ta tb) :=
  rep_add (rep_add (rep_mulR hG ha.1 hb.1) (rep_mulR hG ha.2.1 hb.2.1)) (rep_mulR hG ha.2.2 hb.2.2)

theorem rep_det (hG : Guards x J) {a b c : Pressure.Triple} {ta tb tc : TTab} (ha : RepT x J n a ta)
    (hb : RepT x J n b tb) (hc : RepT x J n c tc) :
    Rep x J n (Pressure.det a b c) (detO n ta tb tc) :=
  rep_add (rep_add (rep_mulR hG (rep_sub (rep_mulR hG ha.2.1 hb.2.2) (rep_mulR hG ha.2.2 hb.2.1)) hc.1)
      (rep_mulR hG (rep_sub (rep_mulR hG ha.2.2 hb.1) (rep_mulR hG ha.1 hb.2.2)) hc.2.1))
    (rep_mulR hG (rep_sub (rep_mulR hG ha.1 hb.2.1) (rep_mulR hG ha.2.1 hb.1)) hc.2.2)

theorem rep_Xu {X : Pressure.Triple} {t : TTab} (h : RepT x J (n + 1) X t) :
    RepT x J n (Pressure.Xu X) (XuO t) :=
  ⟨rep_du h.1, rep_du h.2.1, rep_du h.2.2⟩

theorem rep_Xv {X : Pressure.Triple} {t : TTab} (h : RepT x J (n + 1) X t) :
    RepT x J n (Pressure.Xv X) (XvO t) :=
  ⟨rep_dv h.1, rep_dv h.2.1, rep_dv h.2.2⟩

theorem rep_Xl (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J n X t) :
    RepT x J n (Pressure.Xl d X) (XlO n I t) :=
  ⟨rep_sub (rep_add (rep_div (rep_red hI.env.guards (rep_D hI.env h.1))) (rep_mulR hI.env.guards (hI.k n) h.2.2)) (rep_mulR hI.env.guards (hI.τ n) h.2.1),
    rep_add (rep_div (rep_red hI.env.guards (rep_D hI.env h.2.1))) (rep_mulR hI.env.guards (hI.τ n) h.1),
    rep_sub (rep_add rep_one (rep_div (rep_red hI.env.guards (rep_D hI.env h.2.2)))) (rep_mulR hI.env.guards (hI.k n) h.1)⟩

theorem rep_W (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J n X t) :
    RepT x J n (Pressure.W d X) (WO n I t) :=
  ⟨rep_add (rep_Xl hI h).1 (rep_mulR hI.env.guards hI.speed (rep_R h.1)),
    rep_add (rep_Xl hI h).2.1 (rep_mulR hI.env.guards hI.speed (rep_R h.2.1)),
    rep_add (rep_Xl hI h).2.2 (rep_mulR hI.env.guards hI.speed (rep_R h.2.2))⟩

theorem rep_PuOf (hI : InsOk x J d n I) {X : Pressure.Triple} {w t : TTab}
    (hw : RepT x J n (Pressure.W d X) w) (h : RepT x J (n + 1) X t) :
    Rep x J n (Pressure.Pu d X) (PuOf n I w t) :=
  rep_sub (rep_dot hI.env.guards hw (rep_Xu h))
    (rep_mulR hI.env.guards hI.density (rep_sub ((rep_shiftU hI.radial).mono (by have := hI.pos; omega))
      ((rep_shiftV hI.angular).mono (by have := hI.pos; omega))))

theorem rep_PvOf (hI : InsOk x J d n I) {X : Pressure.Triple} {w t : TTab}
    (hw : RepT x J n (Pressure.W d X) w) (h : RepT x J (n + 1) X t) :
    Rep x J n (Pressure.Pv d X) (PvOf n I w t) :=
  rep_sub (rep_dot hI.env.guards hw (rep_Xv h))
    (rep_mulR hI.env.guards hI.density (rep_add ((rep_shiftV hI.radial).mono (by have := hI.pos; omega))
      ((rep_shiftU hI.angular).mono (by have := hI.pos; omega))))

theorem rep_Pu (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J (n + 1) X t) :
    Rep x J n (Pressure.Pu d X) (PuO n I t) :=
  rep_PuOf hI (rep_W hI (h.mono (by omega))) h

theorem rep_Pv (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J (n + 1) X t) :
    Rep x J n (Pressure.Pv d X) (PvO n I t) :=
  rep_PvOf hI (rep_W hI (h.mono (by omega))) h

theorem rep_euler (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J (n + 1) X t) :
    Rep x J n (Pressure.euler d X) (eulerO n I t) :=
  rep_add (rep_mul rep_u (rep_Pu hI h)) (rep_mul rep_v (rep_Pv hI h))

theorem rep_long (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J n X t) :
    Rep x J n (Pressure.longResidual d X) (longO n I t) :=
  rep_sub (rep_dot hI.env.guards (rep_W hI h) (rep_Xl hI h)) (rep_mul hI.density hI.longitudinal)

theorem rep_jac (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J (n + 1) X t) :
    Rep x J n (Pressure.jacResidual d X) (jacO n I t) :=
  rep_sub (rep_det hI.env.guards (rep_Xu h) (rep_Xv h) (rep_Xl hI (h.mono (by omega)))) hI.density

theorem rep_termOf {X : Pressure.Triple} {pu pv : OTab} {m k : ℕ}
    (hu : Rep x J (k + 1) (Pressure.Pu d X) pu) (hv : Rep x J (k + 1) (Pressure.Pv d X) pv)
    (hm : m - 1 ≤ k) : Rep x J (k + 1) (Pressure.terminal d X m) (termOf (k + 1) pu pv m) := by
  have hs : Rep x J (k + 1) (Pressure.scalar (1 / ((m : ℝ) + 1))) (cstO (m + 1) [(1, 0)]) :=
    rep_axial fun l _ => by
      rw [val_one]
      push_cast
      field_simp
  exact rep_mul hs (rep_hc (rep_sub (rep_du hv) (rep_dv hu)) hm)

theorem rep_terminal (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} {m : ℕ}
    (h : RepT x J (n + 1) X t) (hm : m ≤ n) (hm1 : 1 ≤ m) :
    Rep x J n (Pressure.terminal d X m) (terminalO n I t m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact rep_termOf (rep_Pu hI h) (rep_Pv hI h) (by omega)

theorem rep_leading (hI : InsOk x J d n I) : RepT x J B (Pressure.leading d) (leadingO I) :=
  ⟨rep_mul (hI.ki B) rep_u, rep_mul (hI.k B) (rep_add (rep_mul (hI.σ B) rep_u) rep_v), rep_zero⟩

theorem rep_bf (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} {m : ℕ} (h : RepT x J B X t)
    (hm : m ≤ n) (hm1 : 1 ≤ m) (hn : n + 2 ≤ B) :
    RepT x J B (Pressure.beforeFree d m X) (bfO n I m t) := by
  have hY : RepT x J B
      ⟨X.N, X.L, X.T - Pressure.scalar (1 / (m : ℝ)) * Pressure.degreePart (Pressure.euler d X) m⟩
      ⟨t.N, t.L, subO t.T (mulO B (cstO m [(1, 0)]) (hcO m (eulerO n I t)))⟩ :=
    ⟨h.1, h.2.1, rep_sub h.2.2 (rep_mul (rep_scalar_inv (by omega))
      (rep_hc (rep_euler hI (h.mono (by omega))) hm))⟩
  have hZ := And.intro (rep_add hY.1 (rep_mulR hI.env.guards (hI.k2i B)
    (rep_hc (n' := B) (rep_long hI (hY.mono (by omega))) hm))) hY.2
  exact ⟨hZ.1, rep_sub hZ.2.1 (rep_mulR hI.env.guards (hI.k B) (rep_intV (n := 63)
    (rep_hc (rep_jac (hI.mono (k := max 1 (m - 1)) (by omega) (by omega))
      (RepT.mono hZ (by omega))) (by omega)))), hZ.2.2⟩

theorem free_eq (d : PressureData) (m : ℕ) (Y : Pressure.Triple) :
    Pressure.free d m Y = (fun l => ((m + 1 : ℕ) : ℝ) * ((d.profiles.n)⁻¹ * (d.k l)⁻¹) /
      (((m * (m - 1) : ℕ) : ℝ))) * Pressure.coeff (Pressure.terminal d Y m) (m - 1 - 1) 1 := by
  funext l
  simp only [Pressure.free, Pressure.column, Pi.mul_apply]
  rcases Nat.lt_or_ge m 1 with hm | hm
  · obtain rfl : m = 0 := by omega
    simp
  · rw [Nat.cast_mul, Nat.cast_sub hm]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring

theorem rep_free (hI : InsOk x J d n I) {Y : Pressure.Triple} {tt : OTab} {m k : ℕ}
    (hterm : Rep x J k (Pressure.terminal d Y m) tt) (hk : m - 1 - 1 + 1 ≤ k) (hm : 2 ≤ m) :
    Rep x J B (Pressure.axial (Pressure.free d m Y)) (freeO I m tt) := by
  rw [free_eq, Pressure.axial, map_mul]
  refine rep_mulR hI.env.guards (rep_axial fun l hl => ?_) (rep_coeff hterm hk)
  rw [val_shiftP, ← hI.nk l hl]
  have h0 : ((m * (m - 1) : ℕ) : ℝ) ≠ 0 := by
    have : m * (m - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  field_simp
  push_cast
  ring

theorem rep_advTOf (hI : InsOk x J d n I) {X : Pressure.Triple} {tb : TTab} {tt : OTab} {m k : ℕ}
    (hY : RepT x J B (Pressure.beforeFree d m X) tb)
    (ht : Rep x J k (Pressure.terminal d (Pressure.beforeFree d m X) m) tt) (hk : m - 1 - 1 + 1 ≤ k)
    (hm2 : 2 ≤ m) : RepT x J B (Pressure.advance d m X) (advTOf I m tb tt) :=
  ⟨hY.1, rep_add hY.2.1 (rep_mul (rep_free hI ht hk hm2) (rep_pow rep_u m)), hY.2.2⟩

theorem rep_advT (hI : InsOk x J d n I) {X : Pressure.Triple} {tb : TTab} {m : ℕ}
    (hY : RepT x J B (Pressure.beforeFree d m X) tb) (hm : m ≤ n) (hm2 : 2 ≤ m) (hn : n + 2 ≤ B) :
    RepT x J B (Pressure.advance d m X) (advT n I m tb) :=
  rep_advTOf hI hY (rep_terminal hI (hY.mono (by omega)) hm (by omega)) (by omega) hm2

theorem rep_adv (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} {m : ℕ} (h : RepT x J B X t)
    (hm : m ≤ n) (hm2 : 2 ≤ m) (hn : n + 2 ≤ B) :
    RepT x J B (Pressure.advance d m X) (advO n I m t) :=
  rep_advT hI (rep_bf hI h hm (by omega) hn) hm hm2 hn

theorem rep_shape (hI : InsOk x J d n I) (hn : n + 2 ≤ B) :
    ∀ m, m ≤ n → RepT x J B (Pressure.shape d m) (shapeO n I m)
  | 0, _ => ⟨rep_zero, rep_zero, rep_zero⟩
  | 1, _ => rep_leading hI
  | m + 2, hm => rep_adv hI (rep_shape hI hn (m + 1) (by omega)) hm (by omega) hn

/-- **The terminal polynomial of the shape through degree `m`**, the source of the rows `Q m`, `C m i`. -/
theorem rep_row (hI : InsOk x J d n I) (hn : n + 2 ≤ B) {m : ℕ} (hm : m ≤ n) (hm1 : 1 ≤ m) :
    Rep x J n (Pressure.terminal d (Pressure.shape d m) m) (terminalO n I (shapeO n I m) m) :=
  rep_terminal hI ((rep_shape hI hn m hm).mono (by omega)) hm hm1

end Sound

end

end QS.PressureInput
