module

public import QS.Lib.PressureInputEqv
import QS.Lib.CertSum
import QS.Lib.PressureRowModel
import QS.Lib.PressureRowModelRing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! **Single coefficients of products** for the input identities in `PressureInputTable`.

The rows read single coefficients of the terminal polynomial: `C d m i`, `Q d m`, and the free
term of `advance` reads `column d Y m 1`. The terminal polynomial is
`(1/(m+1)) [du Pv - dv Pu]_{m-1}`, so its coefficient of `u^i v^j` (`i + j = m - 1`) is
`((i+1) [Pv]_{i+1,j} - (j+1) [Pu]_{i,j+1}) / (m+1)` (`coeff_terminal`): one coefficient of
`Pu` and one of `Pv`. The tables for `Pu` and `Pv` contain all coefficients through degree
`n`. Here `mulAtO i j` forms only the products of entries whose keys add up to `(i, j)` (the
kernel never forms the others), and the result is a constant table representing
`axial (coeff (f * g) i j)` at every degree (`rep_mulAt`). On top: `PuAtOf`, `PvAtOf`
(`rep_PuAtOf`, `rep_PvAtOf`), the terminal coefficient `termAtO` (`rep_termAt`), the free term
and `advance` from one coefficient (`rep_advAt`).

Also `eulerLowO`: the Euler residual through degree `n + 1` from `Pu`, `Pv` through degree `n`
(`euler = u Pu + v Pv`), so the correction `degreePart (euler d X) m` of `beforeFree` needs
`Pu`, `Pv` only through degree `m - 1`.

The coefficient lemmas are used in `ParticularPlaceCubicU`. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert MvPolynomial

attribute [local semireducible] Rep

noncomputable section

/-! ### Single coefficients of products -/

/-- The pairs of polynomials of entries of `T₁`, `T₂` whose keys add up to `(i, j)`. -/
def pairsAt (i j : ℕ) (T₁ T₂ : Table) : List (CPoly × CPoly) :=
  T₁.flatMap fun a =>
    (T₂.filter fun b => Nat.beq (a.1.1 + b.1.1) i && Nat.beq (a.1.2 + b.1.2) j).map fun b => (a.2, b.2)

/-- The carry checks of the pairs (both orders). -/
def okAt (ps : List (CPoly × CPoly)) : Bool :=
  ps.all fun c => noCarry (orAll c.1) (orAll c.2) && noCarry (orAll c.2) (orAll c.1)

/-- The coefficient of `u^i v^j` of the product, as a constant table (scale `N₁ N₂`). -/
def mulAtO (i j : ℕ) : OTab → OTab → OTab
  | some (N₁, T₁), some (N₂, T₂) =>
    bif okAt (pairsAt i j T₁ T₂) then
      some (N₁ * N₂, [((0, 0), sumAll ((pairsAt i j T₁ T₂).map fun c => mulPair c.1 c.2))])
    else none
  | _, _ => none

section Sound

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {l : ℝ}

theorem coeff_monomial_mul_tpoly (a : (ℕ × ℕ) × CPoly) (T₂ : Table) (i j : ℕ) :
    (monomial (key a.1.1 a.1.2) (val x l a.2) * tpoly x l T₂).coeff (key i j) =
      (((T₂.filter fun b => Nat.beq (a.1.1 + b.1.1) i && Nat.beq (a.1.2 + b.1.2) j).map
        fun b => (a.2, b.2)).map fun c => val x l c.1 * val x l c.2).sum := by
  induction T₂ with
  | nil => simp
  | cons b T₂ ih =>
    rw [tpoly_cons, mul_add, coeff_add', monomial_mul_monomial, ← key_add, coeff_monomial_key, ih,
      List.filter_cons]
    by_cases h : a.1.1 + b.1.1 = i ∧ a.1.2 + b.1.2 = j
    · have hb : (Nat.beq (a.1.1 + b.1.1) i && Nat.beq (a.1.2 + b.1.2) j) = true := by
        rw [h.1, h.2, Nat.beq_refl, Nat.beq_refl, Bool.and_self]
      rw [ite_eq_left hb, ite_eq_left h]
      simp
    · have hb : ¬ (Nat.beq (a.1.1 + b.1.1) i && Nat.beq (a.1.2 + b.1.2) j) = true := by
        intro hc
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hc
        exact h hc
      rw [ite_eq_right hb, ite_eq_right h, zero_add]

theorem coeff_tpoly_mul (T₁ T₂ : Table) (i j : ℕ) :
    (tpoly x l T₁ * tpoly x l T₂).coeff (key i j) =
      ((pairsAt i j T₁ T₂).map fun c => val x l c.1 * val x l c.2).sum := by
  induction T₁ with
  | nil => simp [pairsAt]
  | cons a T₁ ih =>
    rw [tpoly_cons, add_mul, coeff_add', ih, coeff_monomial_mul_tpoly]
    simp only [pairsAt, List.flatMap_cons, List.map_append, List.sum_append]

theorem val_sumAll_mulPair (ps : List (CPoly × CPoly)) (h : okAt ps = true) :
    val x l (sumAll (ps.map fun c => mulPair c.1 c.2)) = (ps.map fun c => val x l c.1 * val x l c.2).sum := by
  unfold val
  rw [eval_sumAll]
  induction ps with
  | nil => simp
  | cons c ps ih =>
    simp only [okAt, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, sumEval_cons, List.sum_cons]
    rw [ih h.2]
    congr 1
    exact val_mulPair c.1 c.2 h.1.1 h.1.2

/-- The value of a constant table. -/
theorem Rep.axial_val {c : ℝ → ℝ} {k N : ℕ} {T : Table} (h : Rep x J k (Pressure.axial c) (some (N, T))) :
    ∀ l ∈ J, (N : ℝ) * c l = val x l (lookT T 0 0) := by
  intro l hl
  have := h l hl 0 0 (by omega)
  rw [coeff_C_mul, coeff_evl, coeff_tpoly] at this
  have e : (Pressure.axial c).coeff (key 0 0) = c := by
    have hk : key 0 0 = 0 := by simp [key]
    rw [hk, Pressure.axial, MvPolynomial.coeff_C, ite_eq_left rfl]
  rw [e] at this
  exact this

/-- **A single coefficient of a product.** -/
theorem rep_mulAt {n : ℕ} {f g : Pressure.Poly} {t s : OTab} (h₁ : Rep x J n f t) (h₂ : Rep x J n g s)
    {i j : ℕ} (hij : i + j ≤ n) (k : ℕ) :
    Rep x J k (Pressure.axial (Pressure.coeff (f * g) i j)) (mulAtO i j t s) := by
  rcases t with _ | ⟨N₁, T₁⟩ <;> rcases s with _ | ⟨N₂, T₂⟩ <;> try trivial
  simp only [mulAtO]
  cases hb : okAt (pairsAt i j T₁ T₂)
  · trivial
  · refine rep_axial fun l hl => ?_
    show ((N₁ * N₂ : ℕ) : ℝ) * (f * g).coeff (key i j) l = _
    rw [val_sumAll_mulPair _ hb, ← coeff_tpoly_mul]
    have hm := (h₁ l hl).mul (h₂ l hl) i j hij
    rw [← hm, ← coeff_evl, map_mul]
    rw [show (C (N₁ : ℝ) * evl l f) * (C (N₂ : ℝ) * evl l g) = C ((N₁ : ℝ) * N₂) * (evl l f * evl l g) by
      rw [C_mul]; ring, coeff_C_mul]
    push_cast
    ring

theorem axial_coeff_add (f g : Pressure.Poly) (i j : ℕ) :
    Pressure.axial (Pressure.coeff (f + g) i j) =
      Pressure.axial (Pressure.coeff f i j) + Pressure.axial (Pressure.coeff g i j) := by
  simp only [Pressure.axial, Pressure.coeff, coeff_add', map_add]

theorem axial_coeff_sub (f g : Pressure.Poly) (i j : ℕ) :
    Pressure.axial (Pressure.coeff (f - g) i j) =
      Pressure.axial (Pressure.coeff f i j) - Pressure.axial (Pressure.coeff g i j) := by
  simp only [Pressure.axial, Pressure.coeff, MvPolynomial.coeff_sub, map_sub]

end Sound

/-! ### `Pu`, `Pv` and the terminal polynomial at one coefficient -/

/-- The coefficient `(i, j)` of `Pu` from a table `w` of `W d X` (the dot product and the source term at that
coefficient only), reduced modulo the guards. -/
def PuAtOf (i j : ℕ) (I : Ins) (w t : TTab) : OTab :=
  divO (redO (subO (addO (addO (mulAtO i j w.N (XuO t).N) (mulAtO i j w.L (XuO t).L))
      (mulAtO i j w.T (XuO t).T))
    (mulAtO i j I.density (subO (shiftUO I.radial) (shiftVO I.angular)))))

/-- The coefficient `(i, j)` of `Pv` from a table `w` of `W d X`. -/
def PvAtOf (i j : ℕ) (I : Ins) (w t : TTab) : OTab :=
  divO (redO (subO (addO (addO (mulAtO i j w.N (XvO t).N) (mulAtO i j w.L (XvO t).L))
      (mulAtO i j w.T (XvO t).T))
    (mulAtO i j I.density (addO (shiftVO I.radial) (shiftUO I.angular)))))

/-- The coefficient `(i, j)` of the terminal polynomial of degree `m` (`i + j + 1 = m`) from the constant
tables of `[Pu]_{i,j+1}` and `[Pv]_{i+1,j}`. -/
def termAtO (m i j : ℕ) : OTab → OTab → OTab
  | some (N₁, T₁), some (N₂, T₂) =>
    some ((m + 1) * N₁ * N₂, [((0, 0), addP (shiftP (((i + 1) * N₁ : ℕ) : ℤ) 0 (lookT T₂ 0 0))
      (negP (shiftP (((j + 1) * N₂ : ℕ) : ℤ) 0 (lookT T₁ 0 0))))])
  | _, _ => none

/-- The free term of `advance` from the constant table of `column d Y m 1`. -/
def freeAtO (I : Ins) (m : ℕ) (tc : OTab) : OTab :=
  mulR B (cstO (m * (m - 1)) (shiftP ((m + 1 : ℕ) : ℤ) 0 I.nk)) tc

/-- `advance` from the table of `beforeFree` and the constant table of `column d Y m 1`. -/
def advAtO (I : Ins) (m : ℕ) (bf : TTab) (tc : OTab) : TTab :=
  ⟨bf.N, addO bf.L (mulO B (freeAtO I m tc) (powO B uO m)), bf.T⟩

/-- The Euler residual through degree `n + 1` from `Pu`, `Pv` through degree `n`. -/
def eulerLowO (n : ℕ) (I : Ins) (t : TTab) : OTab := addO (shiftUO (PuO n I t)) (shiftVO (PvO n I t))

section Sound2

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData} {n : ℕ} {I : Ins}

theorem rep_PuAtOf (hI : InsOk x J d n I) {X : Pressure.Triple} {w t : TTab}
    (hw : RepT x J n (Pressure.W d X) w) (h : RepT x J (n + 1) X t) {i j : ℕ} (hij : i + j ≤ n) (k : ℕ) :
    Rep x J k (Pressure.axial (Pressure.coeff (Pressure.Pu d X) i j)) (PuAtOf i j I w t) := by
  have hS : Rep x J n (Pressure.u * Pressure.radial d - Pressure.v * Pressure.angular d.profiles)
      (subO (shiftUO I.radial) (shiftVO I.angular)) :=
    rep_sub ((rep_shiftU hI.radial).mono (by have := hI.pos; omega))
      ((rep_shiftV hI.angular).mono (by have := hI.pos; omega))
  have hX := rep_Xu h
  refine rep_div (rep_red hI.env.guards ?_)
  rw [Pressure.Pu, Pressure.dot, axial_coeff_sub, axial_coeff_add, axial_coeff_add]
  exact rep_sub (rep_add (rep_add (rep_mulAt hw.1 hX.1 hij k) (rep_mulAt hw.2.1 hX.2.1 hij k))
    (rep_mulAt hw.2.2 hX.2.2 hij k)) (rep_mulAt hI.density hS hij k)

theorem rep_PvAtOf (hI : InsOk x J d n I) {X : Pressure.Triple} {w t : TTab}
    (hw : RepT x J n (Pressure.W d X) w) (h : RepT x J (n + 1) X t) {i j : ℕ} (hij : i + j ≤ n) (k : ℕ) :
    Rep x J k (Pressure.axial (Pressure.coeff (Pressure.Pv d X) i j)) (PvAtOf i j I w t) := by
  have hS : Rep x J n (Pressure.v * Pressure.radial d + Pressure.u * Pressure.angular d.profiles)
      (addO (shiftVO I.radial) (shiftUO I.angular)) :=
    rep_add ((rep_shiftV hI.radial).mono (by have := hI.pos; omega))
      ((rep_shiftU hI.angular).mono (by have := hI.pos; omega))
  have hX := rep_Xv h
  refine rep_div (rep_red hI.env.guards ?_)
  rw [Pressure.Pv, Pressure.dot, axial_coeff_sub, axial_coeff_add, axial_coeff_add]
  exact rep_sub (rep_add (rep_add (rep_mulAt hw.1 hX.1 hij k) (rep_mulAt hw.2.1 hX.2.1 hij k))
    (rep_mulAt hw.2.2 hX.2.2 hij k)) (rep_mulAt hI.density hS hij k)

/-- **The coefficients of the terminal polynomial** (`i + j + 1 = m`). -/
theorem coeff_terminal (X : Pressure.Triple) {m i j : ℕ} (hm : i + j + 1 = m) (l : ℝ) :
    Pressure.coeff (Pressure.terminal d X m) i j l = (1 / ((m : ℝ) + 1)) *
      (((i : ℝ) + 1) * Pressure.coeff (Pressure.Pv d X) (i + 1) j l -
        ((j : ℝ) + 1) * Pressure.coeff (Pressure.Pu d X) i (j + 1) l) := by
  show (Pressure.terminal d X m).coeff (key i j) l = (1 / ((m : ℝ) + 1)) *
    (((i : ℝ) + 1) * (Pressure.Pv d X).coeff (key (i + 1) j) l -
      ((j : ℝ) + 1) * (Pressure.Pu d X).coeff (key i (j + 1)) l)
  rw [← coeff_evl, ← coeff_evl, ← coeff_evl]
  simp only [Pressure.terminal, Pressure.scalar, Pressure.axial, Pressure.degreePart, Pressure.du,
    Pressure.dv, map_mul, evl_C, evl_hc, map_sub, evl_pderiv]
  have h' : i + j = m - 1 := by omega
  rw [coeff_C_mul, MvPolynomial.coeff_sub, coeff_hc_key, coeff_hc_key, ite_eq_left h', ite_eq_left h',
    coeff_pderiv0_key, coeff_pderiv1_key]
  ring

theorem rep_termAt {m i j : ℕ} (hm : i + j + 1 = m) {X : Pressure.Triple} {pu pv : OTab}
    (hu : Rep x J 0 (Pressure.axial (Pressure.coeff (Pressure.Pu d X) i (j + 1))) pu)
    (hv : Rep x J 0 (Pressure.axial (Pressure.coeff (Pressure.Pv d X) (i + 1) j)) pv) (k : ℕ) :
    Rep x J k (Pressure.axial (Pressure.coeff (Pressure.terminal d X m) i j)) (termAtO m i j pu pv) := by
  rcases pu with _ | ⟨N₁, T₁⟩ <;> rcases pv with _ | ⟨N₂, T₂⟩ <;> try trivial
  refine rep_axial fun l hl => ?_
  have h1 := hu.axial_val l hl
  have h2 := hv.axial_val l hl
  rw [val_addP, val_negP, val_shiftP, val_shiftP, ← h1, ← h2, coeff_terminal X hm l]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem rep_freeAt (hI : InsOk x J d n I) {Y : Pressure.Triple} {tc : OTab} {m : ℕ}
    (ht : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.terminal d Y m) (m - 1 - 1) 1)) tc)
    (hm : 2 ≤ m) : Rep x J B (Pressure.axial (Pressure.free d m Y)) (freeAtO I m tc) := by
  rw [free_eq, Pressure.axial, map_mul]
  refine rep_mulR hI.env.guards (rep_axial fun l hl => ?_) ht
  rw [val_shiftP, ← hI.nk l hl]
  have h0 : ((m * (m - 1) : ℕ) : ℝ) ≠ 0 := by
    have : m * (m - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  field_simp
  push_cast
  ring

/-- **`advance` from one coefficient** of the terminal polynomial of `beforeFree`. -/
theorem rep_advAt (hI : InsOk x J d n I) {X : Pressure.Triple} {tb : TTab} {tc : OTab} {m : ℕ}
    (hY : RepT x J B (Pressure.beforeFree d m X) tb)
    (ht : Rep x J B (Pressure.axial (Pressure.coeff (Pressure.terminal d (Pressure.beforeFree d m X) m)
      (m - 1 - 1) 1)) tc) (hm2 : 2 ≤ m) :
    RepT x J B (Pressure.advance d m X) (advAtO I m tb tc) :=
  ⟨hY.1, rep_add hY.2.1 (rep_mul (rep_freeAt hI ht hm2) (rep_pow rep_u m)), hY.2.2⟩

theorem rep_eulerLow (hI : InsOk x J d n I) {X : Pressure.Triple} {t : TTab} (h : RepT x J (n + 1) X t) :
    Rep x J (n + 1) (Pressure.euler d X) (eulerLowO n I t) :=
  rep_add (rep_shiftU (rep_Pu hI h)) (rep_shiftV (rep_Pv hI h))

end Sound2

/-! ### Differentiability of represented coefficients

A table with nonzero scale represents each coefficient by a polynomial in
the smooth variables divided by a constant. -/

section WUpdate

open QS.PressureRowModel

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData} {n : ℕ} {I : Ins} {rs : List (ℕ × CPoly)}
  {cs : List ℕ}

/-- The table is present and its scale is nonzero. -/
def scaleOk : OTab → Bool
  | some (N, _) => !(Nat.beq N 0)
  | none => false

/-- On `J`, a coefficient represented by a table with nonzero scale is differentiable. -/
theorem Rep.differentiableAt (E : Env x J rs cs) {m : ℕ} {f : Pressure.Poly} {t : OTab}
    (h : Rep x J m f t) (ht : scaleOk t = true) {i j : ℕ} (hij : i + j ≤ m) {l : ℝ} (hl : l ∈ J) :
    DifferentiableAt ℝ (f.coeff (key i j)) l := by
  rcases t with _ | ⟨N, T⟩
  · simp [scaleOk] at ht
  have hN0 : N ≠ 0 := fun h0 => by simp [scaleOk, h0] at ht
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  set a : smooth J := eval (fun k => lift J (x k)) (lookT T i j)
  have hev : ∀ l' : J, (a : J → ℝ) l' = (fun s => (N : ℝ) * f.coeff (key i j) s) l' := fun l' => by
    show ev l' a = _
    rw [QS.PressureRowModel.map_eval]
    simp only [ev_lift (E.smooth _)]
    have := h l' l'.2 i j hij
    rw [coeff_C_mul, coeff_evl, coeff_tpoly] at this
    exact this.symm
  have hd : DifferentiableAt ℝ (fun s => (N : ℝ) * f.coeff (key i j) s) l :=
    (differentiableAt_extend E.isOpen a hl).congr_of_eventuallyEq
      (extend_eventuallyEq E.isOpen hev hl).symm
  have e : f.coeff (key i j) = fun s => (N : ℝ)⁻¹ * ((N : ℝ) * f.coeff (key i j) s) := by
    funext s
    field_simp
  rw [e]
  exact hd.const_mul _

end WUpdate

end

end QS.PressureInput
