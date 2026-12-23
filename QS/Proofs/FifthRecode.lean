module

public import QS.Lib.ConicFifth
public import QS.Proofs.FifthClockTerms
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compare a homogeneous part in the signed k,b convention to a table
in the k,1/k,z convention of ConicRecurrence. A column is checked as an
integer identity up to the two units, the conic equation and b₀₃ = 0.
No derivative of the quotient or division by z is involved. -/

@[expose] public section

namespace QS.Fifth.Recode

open Cert Products Conic Arithmetic Sparse PressureInput

noncomputable section

/-- Move a coefficient to the differential chart. The first 22 variables
are those of the statement. A goes to slot 5. There are no inverse A
terms at this stage, and this absence is checked. The extra slots are
the six fifth strengths, I₆, j₄, pp₄ and the four quartic amplitudes. -/
def index : ℕ → ℕ
  | 0 => 5
  | 1 => 11
  | 22 => 50
  | 23 => 45
  | 24 => 40
  | 25 => 35
  | 26 => 30
  | 27 => 25
  | 28 => 51
  | 29 => 15
  | 30 => 52
  | 31 => 53
  | 32 => 54
  | 33 => 55
  | 34 => 56
  | i => fifthIndex i

theorem injective : ∀ i j : Fin 35, index i = index j → i = j := by decide +kernel

/-- n = 22 for the shape or 35 for the sources. -/
structure Chart (x : ℕ → ℝ → ℝ) (J : Set ℝ) (d : PressureData) (ω : ℝ)
    (y : ℕ → ℝ) (n : ℕ) : Prop where
  bound : n ≤ 35
  coords : ∀ i < n, i ≠ 1 → ∀ l ∈ J, x (index i) l = y i
  guards : Guards x J
  k : ∀ l ∈ J, x 0 l = d.k l
  ki : ∀ l ∈ J, x 1 l = (d.k l)⁻¹
  eta : ∀ l ∈ J, x 0 l * x 6 l = η d ω l
  conic : ∀ l ∈ J, val x l face = 0
  strength : ∀ l ∈ J, x 23 l = 0

def rename (n : ℕ) (p : CPoly) : CPoly :=
  p.map fun t => (t.1, remapCode index t.2 n)

def power (p : ℤ) := p.toNat + (-p).toNat * 256

def valid (n N : ℕ) (t : Atom) : Bool :=
  below n t.fac.p && t.fac.p.all (fun a => digit a.2 1 == 0) &&
  decide (-256 < t.p ∧ t.p < 256 ∧ t.e ≤ 1) &&
  (N / t.fac.den * t.fac.den == N)

/-- One signed summand after clearing the common table denominator N.
The factor −kz represents b. -/
def line (n N : ℕ) (t : Atom) : List CPoly :=
  [[((N / t.fac.den : ℕ), power t.p)],
   if t.e = 0 then [(1, 0)] else [(-1, 256^0 + 256^6)], rename n t.fac.p]

def terms (n N : ℕ) (ts : List Atom) (j : ℕ) (q r : CPoly) : List (List CPoly) :=
  [face, q] :: [[(1, 256^23)], r] ::
    (ts.filter fun t => t.i == j).map (line n N)

def columnCheck (n : ℕ) (ts : List Atom) (m j : ℕ) (q r : CPoly) : OTab → Bool
  | some (N, T) => !(N == 0) && ts.all (valid n N) &&
      checkProducts (terms n N ts j q r) (lookT T (m-j) j)
  | none => false

def partCheck (n : ℕ) (ts : List Atom) (m : ℕ) (qs : List (CPoly × CPoly)) (t : OTab) : Bool :=
  ts.all (fun u => Nat.ble u.i m) && (List.range (m+1)).all fun j =>
    let qr := qs[j]?.getD ([], [])
    columnCheck n ts m j qr.1 qr.2 t

/-- Collect quotients for the two equations. This is just a witness
producer. Any bad quotient, including one obtained by stopping too soon,
has to pass the same product check on the original column. -/
def quotients : ℕ → CPoly → CPoly × CPoly
  | 0, p => ([], (p.filter (fun t => 0 < digit t.2 23)).map fun t => (t.1, t.2 - 256^23))
  | k+1, p =>
    let q := (p.filter (fun t => 2 ≤ digit t.2 6)).map fun t => (t.1, t.2 - 2*256^6)
    if q.isEmpty then quotients k p
    else
      let qr := quotients k (redP (addP p (negP (mulP face q))))
      (addP q qr.1, qr.2)

def witnesses (m : ℕ) : OTab → List (CPoly × CPoly)
  | some (_, T) => (List.range (m+1)).map fun j => quotients 6 (lookT T (m-j) j)
  | none => []

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData} {ω l : ℝ} {y : ℕ → ℝ}
    {n N : ℕ} (h : Chart x J d ω y n) (hl : l ∈ J)

include h hl

theorem rename_eval (p : CPoly) (hp : below n p = true)
    (hi : p.all (fun a => digit a.2 1 == 0) = true) :
    val x l (rename n p) = eval y p := by
  induction p with
  | nil => simp [val, rename]
  | cons t p ih =>
    simp only [below, List.all_cons, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hp hi
    have e := ih hp.2 hi.2
    unfold val rename at e ⊢
    rw [List.map_cons, eval_cons, eval_cons, e, mono_eq_prod_lt _ hp.1]
    have inj : ∀ i < n, ∀ j < n, index i = index j → i = j := by
      intro i hi j hj he
      exact congrArg Fin.val (injective ⟨i, hi.trans_le h.bound⟩ ⟨j, hj.trans_le h.bound⟩ he)
    rw [(mono_remap _ _ _ n inj).1]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi'
    by_cases h1 : i = 1
    · simp [h1, hi.1]
    exact congrArg (· ^ digit t.2 i) (h.coords i (Finset.mem_range.mp hi') h1 l hl)

theorem power_eval (p : ℤ) (hp : -256 < p ∧ p < 256) :
    mono (fun i => x i l) (power p) = d.k l ^ p := by
  have hb : power p < 256^2 := by unfold power; omega
  have h0 : digit (power p) 0 = p.toNat := by norm_num [power, digit]; omega
  have h1 : digit (power p) 1 = (-p).toNat := by norm_num [power, digit]; omega
  rw [mono_eq_prod_lt _ hb]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, h0, h1, h.k l hl, h.ki l hl]
  cases p <;> simp [zpow_negSucc]

theorem line_eval (hN : N ≠ 0) (t : Atom) (hv : valid n N t = true) :
    ((line n N t).map (eval fun i => x i l)).prod =
      (N : ℝ) * (t.fac.atPoint y * d.k l ^ t.p * (-η d ω l) ^ t.e) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨hp, hi⟩, hlo, hhi, he⟩, hd⟩ := hv
  have hn : (t.fac.den : ℝ) ≠ 0 := by
    have hd' : t.fac.den ≠ 0 := fun h0 => hN (by rw [← hd, h0, mul_zero])
    exact_mod_cast hd'
  have hc : ((N / t.fac.den : ℕ) : ℝ) * t.fac.den = N := by exact_mod_cast hd
  have hr := rename_eval h hl t.fac.p hp hi
  unfold val at hr
  have hb : eval (fun i => x i l) (if t.e = 0 then [(1, 0)] else [(-1, 256^0 + 256^6)]) =
      (-η d ω l) ^ t.e := by
    rcases (show t.e = 0 ∨ t.e = 1 by omega) with hz | hz
    · simp [hz, mono_zero]
    · simp only [hz, Nat.one_ne_zero, ↓reduceIte, eval_cons, eval_nil, add_zero,
        mono_add_unit _ (256^0) 6 (by decide), mono_unit, Int.cast_neg, Int.cast_one, neg_one_mul,
        h.eta l hl, pow_one]
  simp only [line, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hb, hr,
    eval_cons, eval_nil, add_zero, power_eval h hl _ ⟨hlo, hhi⟩, Int.cast_natCast, Factor.atPoint]
  rw [← hc]
  field_simp

theorem lines_eval (hN : N ≠ 0) (ts : List Atom) (j : ℕ) (hv : ts.all (valid n N) = true) :
    (((ts.filter fun t => t.i == j).map (line n N)).map
      (fun p => (p.map (eval fun i => x i l)).prod)).sum =
    (N : ℝ) * (factor y (d.k l) (-η d ω l) ts).coeff j := by
  induction ts with
  | nil => simp [factor]
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    have e := ih hv.2
    unfold factor at e ⊢
    by_cases hj : t.i = j
    · simp only [List.filter_cons, beq_iff_eq, hj, ↓reduceIte, List.map_cons, List.sum_cons,
        line_eval h hl hN t hv.1, e, Polynomial.coeff_add, Atom.value, Polynomial.coeff_monomial,
        mul_add]
      simp
    · simp only [List.filter_cons, beq_iff_eq, hj, ↓reduceIte, List.map_cons, List.sum_cons,
        e, Polynomial.coeff_add, Atom.value, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hj), zero_add]

attribute [local semireducible] PressureInput.Rep

theorem column_eq {t : OTab} {m M j : ℕ} {P : Pressure.Poly} (hm : m ≤ M)
    (ht : PressureInput.Rep x J M P t) {ts : List Atom} {q r : CPoly}
    (hj : j ≤ m) (hc : columnCheck n ts m j q r t = true) :
    (factor y (d.k l) (-η d ω l) ts).coeff j = Pressure.coeff P (m-j) j l := by
  rcases t with _ | ⟨N, T⟩
  · simp [columnCheck] at hc
  simp only [columnCheck, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  obtain ⟨⟨hN, hv⟩, he⟩ := hc
  have hg := h.guards l hl
  have hp := checkProducts_sound (fun i => x i l) _ _ he hg.1 hg.2
  have hface := h.conic l hl
  have ht' := ht l hl (m-j) j (by omega)
  rw [MvPolynomial.coeff_C_mul, coeff_evl, coeff_tpoly] at ht'
  unfold val at ht' hface
  simp -implicitDefEqProofs only [terms, List.map_cons, List.sum_cons,
    lines_eval h hl hN _ _ hv, ← ht'] at hp
  simp only [List.map_nil, List.prod_cons, List.prod_nil, hface, eval_cons, eval_nil,
    mono_unit, h.strength l hl, mul_zero, zero_mul, zero_add] at hp
  exact mul_left_cancel₀ (by exact_mod_cast hN : (N : ℝ) ≠ 0) hp

omit hl in
theorem part_eq {t : OTab} {m M : ℕ} {P : Pressure.Poly} (hm : m ≤ M)
    (ht : PressureInput.Rep x J M P t) {ts : List Atom} {qs : List (CPoly × CPoly)}
    (hc : partCheck n ts m qs t = true) : Affine.Cell d J ω y ts m P := by
  simp only [partCheck, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hc
  intro l hl
  ext j
  rw [part_coeff]
  by_cases hj : j ≤ m
  · rw [ite_eq_left hj]
    exact column_eq h hl hm ht hj (hc.2 j (List.mem_range.mpr (by omega)))
  rw [ite_eq_right hj]
  have hb : ∀ t ∈ ts, t.i ≠ j := fun t ht => ne_of_lt (lt_of_le_of_lt (hc.1 t ht) (by omega))
  clear hc
  unfold factor
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hne := hb t List.mem_cons_self
    simp [Atom.value, Polynomial.coeff_monomial, Ne.symm hne,
      ih (fun u hu => hb u (List.mem_cons_of_mem _ hu))]

end

end QS.Fifth.Recode
