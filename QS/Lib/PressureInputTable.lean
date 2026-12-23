module

public import QS.Defs.DiskPolynomial
public import QS.Lib.CertCheck
public import QS.Lib.RowLiftSound
public import QS.Lib.RowLiftAltLaurent
public import QS.Lib.PressureRowModelRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import QS.Lib.CertSum
import QS.Lib.PressureRowModel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! **Coefficient tables of the disk polynomials.**

The recurrence of `statements/PressureRows.md` (`QS.Pressure`) works with
`Poly = MvPolynomial (Fin 2) (ℝ → ℝ)`: binary polynomials in `u, v` whose coefficients are
functions of arclength. Here such a polynomial is represented, up to a total degree `n` and on
a set `J` of arclengths, by a *table*: a list of entries `((i, j), P)`, where `P` is a
certificate polynomial (`QS.Cert.CPoly`, integer coefficients, packed monomial codes) in
variables `x i : ℝ → ℝ`, and by a positive integer `N`:

`Rep x J n f (some (N, T))` : for every `l ∈ J` and every `i + j ≤ n`, `N` times the
coefficient of `u^i v^j` of `f` at `l` is the sum of the values at `l` of the polynomials `P`
of the entries with key `(i, j)`.

`none` stands for a failed side check; `Rep x J n f none` is `True`, so every operation lemma
below holds without side conditions, and a single kernel computation at the end (`finalCheck`)
checks that the table of the final polynomial is not `none` and has the required value. Every
operation on these polynomials has a table operation (`addO`, `mulO`, `duO`, `hcO`,
`throughO`, `DO`, `intVO`, ...) and a soundness lemma (`rep_add`, `rep_mul`, ...). The
arclength derivative `Pressure.D` is the derivation `derivD` of the certificate library, for
the rates of the variables (`Env`); this uses the open set `J` and the smooth differential
ring (`QS.PressureRowModel.smooth`). -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert MvPolynomial
open scoped ContDiff

noncomputable section

/-! ### Tables -/

/-- Entries `((i, j), P)`: `P` contributes to the coefficient of `u^i v^j`. -/
abbrev Table := List ((ℕ × ℕ) × CPoly)

/-- A table with its denominator `N`, or `none` after a failed side check. -/
abbrev OTab := Option (ℕ × Table)

/-- The exponent of `u^i v^j`. -/
noncomputable def key (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

/-- The value of a certificate polynomial at arclength `l`. -/
noncomputable def val (x : ℕ → ℝ → ℝ) (l : ℝ) (P : CPoly) : ℝ := eval (fun i => x i l) P

/-- The real binary polynomial of a table at arclength `l`. -/
noncomputable def tpoly (x : ℕ → ℝ → ℝ) (l : ℝ) (T : Table) : MvPolynomial (Fin 2) ℝ :=
  (T.map fun t => monomial (key t.1.1 t.1.2) (val x l t.2)).sum

/-- Evaluation of the coefficient functions at `l`. -/
noncomputable def evl (l : ℝ) : Pressure.Poly →+* MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : ℝ => ℝ) l)

/-- Equality of all coefficients of total degree at most `n`. -/
def TEq (n : ℕ) (p q : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ i j : ℕ, i + j ≤ n → p.coeff (key i j) = q.coeff (key i j)

/-- **The representation.** See the module docstring. -/
def Rep (x : ℕ → ℝ → ℝ) (J : Set ℝ) (n : ℕ) (f : Pressure.Poly) : OTab → Prop
  | none => True
  | some (N, T) => ∀ l ∈ J, TEq n (C (N : ℝ) * evl l f) (tpoly x l T)

/-! ### Table operations (evaluated by the kernel) -/

def smulT (c : ℤ) (T : Table) : Table := T.map fun t => (t.1, shiftP c 0 t.2)

def negT (T : Table) : Table := T.map fun t => (t.1, negP t.2)

/-- Merge the entry `e` into a table: an entry with the same key gets the coefficients of `e` added
(`addP`). -/
def insT (e : (ℕ × ℕ) × CPoly) : Table → Table
  | [] => [e]
  | f :: T => bif Nat.beq e.1.1 f.1.1 && Nat.beq e.1.2 f.1.2 then (f.1, addP e.2 f.2) :: T
      else f :: insT e T

/-- One entry per key (keeps the tables small: without it the entries multiply along the recursion). -/
def normT (T : Table) : Table := T.foldr insT []

def addO : OTab → OTab → OTab
  | some (N₁, T₁), some (N₂, T₂) =>
    bif Nat.beq N₁ N₂ then some (N₁, normT (T₁ ++ T₂))
    else some (Nat.lcm N₁ N₂,
      normT (smulT ((Nat.lcm N₁ N₂ / N₁ : ℕ) : ℤ) T₁ ++ smulT ((Nat.lcm N₁ N₂ / N₂ : ℕ) : ℤ) T₂))
  | _, _ => none

def negO : OTab → OTab
  | some (N, T) => some (N, negT T)
  | none => none

def subO (a b : OTab) : OTab := addO a (negO b)

/-- The entries of total degree at most `m`. -/
def thT (m : ℕ) (T : Table) : Table := T.filter fun t => Nat.ble (t.1.1 + t.1.2) m

/-- The entries of total degree `m`. -/
def hcT (m : ℕ) (T : Table) : Table := T.filter fun t => Nat.beq (t.1.1 + t.1.2) m

/-- The product of two polynomials with the shorter one first (`mulP q p` merges one shifted copy of `p` per
term of `q`). -/
def mulPair (a b : CPoly) : CPoly := bif Nat.ble a.length b.length then mulP a b else mulP b a

/-- All products of entries (the product of the polynomials). -/
def mulAll (T₁ T₂ : Table) : Table :=
  T₁.flatMap fun a => T₂.map fun b => ((a.1.1 + b.1.1, a.1.2 + b.1.2), mulPair a.2 b.2)

/-- The carry checks of all products (both orders). -/
def mulOk (T₁ T₂ : Table) : Bool :=
  T₁.all fun a => T₂.all fun b => noCarry (orAll a.2) (orAll b.2) && noCarry (orAll b.2) (orAll a.2)

/-- The product, truncated at total degree `n` (the kernel never forms the dropped products). -/
def mulO (n : ℕ) : OTab → OTab → OTab
  | some (N₁, T₁), some (N₂, T₂) =>
    bif mulOk T₁ T₂ then some (N₁ * N₂, normT (thT n (mulAll T₁ T₂))) else none
  | _, _ => none

def powO (n : ℕ) (t : OTab) : ℕ → OTab
  | 0 => some (1, [((0, 0), [(1, 0)])])
  | k + 1 => mulO n (powO n t k) t

def duT (T : Table) : Table :=
  T.filterMap fun t => bif Nat.beq t.1.1 0 then none else some ((t.1.1 - 1, t.1.2), shiftP t.1.1 0 t.2)

def dvT (T : Table) : Table :=
  T.filterMap fun t => bif Nat.beq t.1.2 0 then none else some ((t.1.1, t.1.2 - 1), shiftP t.1.2 0 t.2)

def duO : OTab → OTab := Option.map fun a => (a.1, duT a.2)

def dvO : OTab → OTab := Option.map fun a => (a.1, dvT a.2)

def hcO (m : ℕ) : OTab → OTab := Option.map fun a => (a.1, hcT m a.2)

def throughO (m : ℕ) : OTab → OTab := Option.map fun a => (a.1, thT m a.2)

/-- The arclength derivative of every entry, for the rate list `rs`. -/
def DT (rs : List (ℕ × CPoly)) (T : Table) : Table := T.map fun t => (t.1, derivD 0 0 rs t.2)

/-- The side checks of `derivStep` for every entry: carries, and every variable a rate variable or a
constant of `cs`. -/
def dOk (rs : List (ℕ × CPoly)) (cs : List ℕ) (T : Table) : Bool :=
  T.all fun t => compsOk t.2 rs 0 && QS.RowLift.suppOk (cs ++ rs.map Prod.fst) 64 (orAll t.2)

def DO (rs : List (ℕ × CPoly)) (cs : List ℕ) : OTab → OTab
  | some (N, T) => bif dOk rs cs T then some (N, DT rs T) else none
  | none => none

/-- Integration in `v` from `0`, scaled by `L` (every `j + 1` must divide `L`). -/
def intVT (L : ℕ) (T : Table) : Table :=
  T.map fun t => ((t.1.1, t.1.2 + 1), shiftP ((L / (t.1.2 + 1) : ℕ) : ℤ) 0 t.2)

def intVOk (L : ℕ) (T : Table) : Bool := T.all fun t => Nat.beq (L % (t.1.2 + 1)) 0

def intVO (L : ℕ) : OTab → OTab
  | some (N, T) => bif intVOk L T then some (N * L, intVT L T) else none
  | none => none

def shiftUT (T : Table) : Table := T.map fun t => ((t.1.1 + 1, t.1.2), t.2)

def shiftVT (T : Table) : Table := T.map fun t => ((t.1.1, t.1.2 + 1), t.2)

/-- The rotation `R f = u ∂_v f - v ∂_u f`, degree by degree. -/
def RT (T : Table) : Table := shiftUT (dvT T) ++ negT (shiftVT (duT T))

def RO : OTab → OTab := Option.map fun a => (a.1, RT a.2)

/-- Multiplication by `u` (degrees shift by one). -/
def shiftUO : OTab → OTab := Option.map fun a => (a.1, shiftUT a.2)

/-- Multiplication by `v`. -/
def shiftVO : OTab → OTab := Option.map fun a => (a.1, shiftVT a.2)

/-- `min (digit m i) (digit m j)`. -/
def minD (i j m : ℕ) : ℕ :=
  bif Nat.ble (Nat.mod (Nat.div m (Nat.pow 256 i)) 256) (Nat.mod (Nat.div m (Nat.pow 256 j)) 256)
  then Nat.mod (Nat.div m (Nat.pow 256 i)) 256 else Nat.mod (Nat.div m (Nat.pow 256 j)) 256

/-- The code `m` with `min (digit i, digit j)` factors `x i x j` removed. -/
def cancelCode (i j m : ℕ) : ℕ :=
  Nat.sub (Nat.sub m (Nat.mul (minD i j m) (Nat.pow 256 j))) (Nat.mul (minD i j m) (Nat.pow 256 i))

/-- **The guard reduction** of a code: `k ki = 1` (variables `0, 1`) and `nu ni = 1` (variables `2, 3`). -/
def redCode (m : ℕ) : ℕ := cancelCode 2 3 (cancelCode 0 1 m)

/-- The guard reduction of every code, re-sorted and merged by insertion from the right. -/
def redP (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ r => addAux (t.1, redCode t.2) (fun ys => ys) r) p

def redT (T : Table) : Table := T.map fun t => (t.1, redP t.2)

def redO : OTab → OTab := Option.map fun a => (a.1, redT a.2)

/-- The gcd of the scale and of all coefficients. -/
def gcdT (N : ℕ) (T : Table) : ℕ :=
  T.foldr (fun e g => e.2.foldr (fun t g' => Nat.gcd t.1.natAbs g') g) N

def divT (g : ℕ) (T : Table) : Table := T.map fun e => (e.1, e.2.map fun t => (t.1 / (g : ℤ), t.2))

def divOk (g : ℕ) (T : Table) : Bool := T.all fun e => e.2.all fun t => intIsZero (t.1 % (g : ℤ))

/-- The scale and all coefficients divided by their gcd (with the divisibility checked); keeps the scales
from growing along the products. -/
def divO : OTab → OTab
  | some (N, T) =>
    bif Nat.blt 1 (gcdT N T) && Nat.beq (N % gcdT N T) 0 && divOk (gcdT N T) T then
      some (N / gcdT N T, divT (gcdT N T) T)
    else some (N, T)
  | none => none

/-- The product followed by the guard reduction and the gcd normalization. -/
def mulR (n : ℕ) (a b : OTab) : OTab := divO (redO (mulO n a b))

/-- The sum of `G 0, …, G (k - 1)`. -/
def sumO (G : ℕ → OTab) : ℕ → OTab
  | 0 => some (1, [])
  | k + 1 => addO (sumO G k) (G k)

/-- The empty table: every coefficient up to the degree vanishes. -/
def zeroO : OTab := some (1, [])

/-- The polynomial of the entries with key `(i, j)`. -/
def lookT (T : Table) (i j : ℕ) : CPoly :=
  (T.filter fun t => Nat.beq t.1.1 i && Nat.beq t.1.2 j).flatMap Prod.snd

/-- The coefficient of `u^i v^j` as a constant table. -/
def coeffO (i j : ℕ) : OTab → OTab := Option.map fun a => (a.1, [((0, 0), lookT a.2 i j)])

/-- A function of arclength: `N` times it is the value of `P`. -/
def cstO (N : ℕ) (P : CPoly) : OTab := some (N, [((0, 0), P)])

def uO : OTab := some (1, [((1, 0), [(1, 0)])])

def vO : OTab := some (1, [((0, 1), [(1, 0)])])

/-! ### Basic facts on tables -/

section Basic

variable {x : ℕ → ℝ → ℝ} {l : ℝ}

theorem coeff_add' {R : Type*} [CommSemiring R] (e : Fin 2 →₀ ℕ) (p q : MvPolynomial (Fin 2) R) :
    (p + q).coeff e = p.coeff e + q.coeff e := by simp

theorem key_add (a b c d : ℕ) : key (a + c) (b + d) = key a b + key c d := by
  simp only [key, Finsupp.single_add]
  abel

theorem key_eq (e : Fin 2 →₀ ℕ) : key (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp [key]

theorem key_apply0 (i j : ℕ) : key i j 0 = i := by simp [key]

theorem key_apply1 (i j : ℕ) : key i j 1 = j := by simp [key]

theorem key_inj {a b c d : ℕ} : key a b = key c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp only [key_apply0, key_apply1] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem degree_key (i j : ℕ) : (key i j).degree = i + j := by
  simp [key, Finsupp.degree_single]

@[simp] theorem tpoly_nil : tpoly x l [] = 0 := by simp [tpoly]

theorem tpoly_cons (t : (ℕ × ℕ) × CPoly) (T : Table) :
    tpoly x l (t :: T) = monomial (key t.1.1 t.1.2) (val x l t.2) + tpoly x l T := by
  simp [tpoly]

theorem tpoly_append (T₁ T₂ : Table) : tpoly x l (T₁ ++ T₂) = tpoly x l T₁ + tpoly x l T₂ := by
  simp [tpoly]

theorem val_nil : val x l [] = 0 := by simp [val]

theorem val_append (P Q : CPoly) : val x l (P ++ Q) = val x l P + val x l Q := by
  simp [val, eval_append]

theorem val_shiftP (c : ℤ) (P : CPoly) : val x l (shiftP c 0 P) = c * val x l P := by
  unfold val
  rw [eval_shiftP _ c 0 P fun t _ i => by simpa [digit_zero_left] using digit_lt t.2 i, mono_zero,
    mul_one]

theorem val_negP (P : CPoly) : val x l (negP P) = - val x l P := by
  simp [val, eval_negP]

theorem val_one : val x l [(1, 0)] = 1 := by simp [val, mono_zero]

theorem val_addP (P Q : CPoly) : val x l (addP P Q) = val x l P + val x l Q := by
  simp [val, eval_addP]

theorem tpoly_insT (e : (ℕ × ℕ) × CPoly) (T : Table) : tpoly x l (insT e T) = tpoly x l (e :: T) := by
  induction T with
  | nil => rfl
  | cons f T ih =>
    simp only [insT]
    cases hb : (Nat.beq e.1.1 f.1.1 && Nat.beq e.1.2 f.1.2)
    · simp only [Bool.cond_false]
      rw [tpoly_cons, ih, tpoly_cons, tpoly_cons, tpoly_cons]
      abel
    · simp only [Bool.cond_true]
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      rw [tpoly_cons, tpoly_cons, tpoly_cons, val_addP, map_add, hb.1, hb.2]
      abel

theorem tpoly_normT (T : Table) : tpoly x l (normT T) = tpoly x l T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    simp only [normT, List.foldr_cons] at ih ⊢
    rw [tpoly_insT, tpoly_cons, ih, tpoly_cons]

theorem tpoly_smulT (c : ℤ) (T : Table) : tpoly x l (smulT c T) = C (c : ℝ) * tpoly x l T := by
  induction T with
  | nil => simp [smulT]
  | cons t T ih =>
    simp only [smulT, List.map_cons] at ih ⊢
    rw [tpoly_cons, tpoly_cons, ih, val_shiftP, mul_add, C_mul_monomial]

theorem tpoly_negT (T : Table) : tpoly x l (negT T) = - tpoly x l T := by
  induction T with
  | nil => simp [negT]
  | cons t T ih =>
    simp only [negT, List.map_cons] at ih ⊢
    rw [tpoly_cons, tpoly_cons, ih, val_negP, map_neg, neg_add]

theorem coeff_monomial_key (a b i j : ℕ) (c : ℝ) :
    (monomial (key a b) c).coeff (key i j) = if a = i ∧ b = j then c else 0 := by
  rw [coeff_monomial]
  simp only [key_inj]

theorem eval_lookT_cons {A : Type*} [CommRing A] (y : ℕ → A) (t : (ℕ × ℕ) × CPoly) (T : Table)
    (i j : ℕ) : eval y (lookT (t :: T) i j) = (if t.1.1 = i ∧ t.1.2 = j then eval y t.2 else 0) +
      eval y (lookT T i j) := by
  unfold lookT
  rw [List.filter_cons]
  by_cases h : t.1.1 = i ∧ t.1.2 = j
  · have hb : (Nat.beq t.1.1 i && Nat.beq t.1.2 j) = true := by
      rw [h.1, h.2, Nat.beq_refl, Nat.beq_refl, Bool.and_self]
    rw [ite_eq_left hb, ite_eq_left h, List.flatMap_cons, eval_append]
  · have hb : ¬ (Nat.beq t.1.1 i && Nat.beq t.1.2 j) = true := by
      intro hc
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hc
      exact h hc
    rw [ite_eq_right hb, ite_eq_right h, zero_add]

theorem val_lookT_cons (t : (ℕ × ℕ) × CPoly) (T : Table) (i j : ℕ) :
    val x l (lookT (t :: T) i j) = (if t.1.1 = i ∧ t.1.2 = j then val x l t.2 else 0) +
      val x l (lookT T i j) :=
  eval_lookT_cons _ t T i j

theorem coeff_tpoly (T : Table) (i j : ℕ) : (tpoly x l T).coeff (key i j) = val x l (lookT T i j) := by
  induction T with
  | nil => simp [lookT, val_nil]
  | cons t T ih => rw [tpoly_cons, coeff_add', ih, coeff_monomial_key, val_lookT_cons]

/-- A filter on keys keeps the coefficients it keeps. -/
theorem coeff_tpoly_filter (p : ℕ → ℕ → Bool) (T : Table) (i j : ℕ) :
    (tpoly x l (T.filter fun t => p t.1.1 t.1.2)).coeff (key i j) =
      if p i j then (tpoly x l T).coeff (key i j) else 0 := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.filter_cons]
    split_ifs with h1 h2 h2
    · rw [tpoly_cons, tpoly_cons, coeff_add', coeff_add', ih, ite_eq_left h2]
    · rw [tpoly_cons, coeff_add', ih, ite_eq_right h2, add_zero, coeff_monomial_key, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact h2 h1
    · rw [ih, ite_eq_left h2, tpoly_cons, coeff_add', coeff_monomial_key, ite_eq_right, zero_add]
      rintro ⟨rfl, rfl⟩
      exact h1 h2
    · rw [ih, ite_eq_right h2]

theorem coeff_tpoly_thT (m : ℕ) (T : Table) (i j : ℕ) :
    (tpoly x l (thT m T)).coeff (key i j) = if i + j ≤ m then (tpoly x l T).coeff (key i j) else 0 := by
  unfold thT
  rw [coeff_tpoly_filter (fun a b => Nat.ble (a + b) m)]
  simp

theorem coeff_tpoly_hcT (m : ℕ) (T : Table) (i j : ℕ) :
    (tpoly x l (hcT m T)).coeff (key i j) = if i + j = m then (tpoly x l T).coeff (key i j) else 0 := by
  unfold hcT
  rw [coeff_tpoly_filter (fun a b => Nat.beq (a + b) m)]
  simp

theorem val_mulPair (a b : CPoly) (h1 : noCarry (orAll a) (orAll b) = true)
    (h2 : noCarry (orAll b) (orAll a) = true) : val x l (mulPair a b) = val x l a * val x l b := by
  unfold mulPair val
  cases Nat.ble a.length b.length
  · rw [Bool.cond_false, eval_mulP _ _ _ h2, mul_comm]
  · rw [Bool.cond_true, eval_mulP _ _ _ h1]

theorem tpoly_mulRow (a : (ℕ × ℕ) × CPoly) (T₂ : Table)
    (h : (T₂.all fun b => noCarry (orAll a.2) (orAll b.2) && noCarry (orAll b.2) (orAll a.2)) = true) :
    tpoly x l (T₂.map fun b => ((a.1.1 + b.1.1, a.1.2 + b.1.2), mulPair a.2 b.2)) =
      monomial (key a.1.1 a.1.2) (val x l a.2) * tpoly x l T₂ := by
  induction T₂ with
  | nil => simp
  | cons b T₂ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, tpoly_cons, ih h.2, tpoly_cons, mul_add, monomial_mul_monomial, key_add]
    congr 2
    exact val_mulPair _ _ h.1.1 h.1.2

theorem tpoly_mulAll (T₁ T₂ : Table) (h : mulOk T₁ T₂ = true) :
    tpoly x l (mulAll T₁ T₂) = tpoly x l T₁ * tpoly x l T₂ := by
  induction T₁ with
  | nil => simp [mulAll]
  | cons a T₁ ih =>
    simp only [mulOk, List.all_cons, Bool.and_eq_true] at h
    simp only [mulAll, List.flatMap_cons] at ih ⊢
    rw [tpoly_append, tpoly_mulRow a T₂ h.1, ih h.2, tpoly_cons, add_mul]

theorem tpoly_duT (T : Table) : tpoly x l (duT T) = pderiv 0 (tpoly x l T) := by
  induction T with
  | nil => simp [duT]
  | cons a T ih =>
    rw [tpoly_cons, map_add, pderiv_monomial, ← ih]
    simp only [duT, List.filterMap_cons]
    cases hb : Nat.beq a.1.1 0
    · simp only [Bool.cond_false]
      rw [tpoly_cons]
      have hi : a.1.1 ≠ 0 := fun h0 => by simp [h0] at hb
      congr 1
      have hk : key a.1.1 a.1.2 - Finsupp.single 0 1 = key (a.1.1 - 1) a.1.2 := by
        ext c; fin_cases c <;> simp [key]
      rw [hk, key_apply0, val_shiftP, mul_comm]
      push_cast
      rfl
    · have hi : a.1.1 = 0 := Nat.eq_of_beq_eq_true hb
      simp only [Bool.cond_true, key_apply0, hi, Nat.cast_zero, mul_zero, monomial_zero, zero_add]

theorem tpoly_dvT (T : Table) : tpoly x l (dvT T) = pderiv 1 (tpoly x l T) := by
  induction T with
  | nil => simp [dvT]
  | cons a T ih =>
    rw [tpoly_cons, map_add, pderiv_monomial, ← ih]
    simp only [dvT, List.filterMap_cons]
    cases hb : Nat.beq a.1.2 0
    · simp only [Bool.cond_false]
      rw [tpoly_cons]
      have hi : a.1.2 ≠ 0 := fun h0 => by simp [h0] at hb
      congr 1
      have hk : key a.1.1 a.1.2 - Finsupp.single 1 1 = key a.1.1 (a.1.2 - 1) := by
        ext c; fin_cases c <;> simp [key]
      rw [hk, key_apply1, val_shiftP, mul_comm]
      push_cast
      rfl
    · have hi : a.1.2 = 0 := Nat.eq_of_beq_eq_true hb
      simp only [Bool.cond_true, key_apply1, hi, Nat.cast_zero, mul_zero, monomial_zero, zero_add]

end Basic

/-! ### Truncated equality -/

section TEqSec

variable {n : ℕ} {p q p' q' : MvPolynomial (Fin 2) ℝ}

theorem TEq.refl (n : ℕ) (p : MvPolynomial (Fin 2) ℝ) : TEq n p p := fun _ _ _ => rfl

theorem TEq.of_eq (h : p = q) : TEq n p q := h ▸ TEq.refl n p

theorem TEq.symm (h : TEq n p q) : TEq n q p := fun i j hij => (h i j hij).symm

theorem TEq.trans {r : MvPolynomial (Fin 2) ℝ} (h₁ : TEq n p q) (h₂ : TEq n q r) : TEq n p r :=
  fun i j hij => (h₁ i j hij).trans (h₂ i j hij)

theorem TEq.mono {m : ℕ} (h : TEq n p q) (hm : m ≤ n) : TEq m p q :=
  fun i j hij => h i j (hij.trans hm)

theorem TEq.add (h₁ : TEq n p q) (h₂ : TEq n p' q') : TEq n (p + p') (q + q') :=
  fun i j hij => by rw [coeff_add', coeff_add', h₁ i j hij, h₂ i j hij]

theorem TEq.neg (h : TEq n p q) : TEq n (-p) (-q) :=
  fun i j hij => by rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, h i j hij]

theorem TEq.C_mul (c : ℝ) (h : TEq n p q) : TEq n (C c * p) (C c * q) :=
  fun i j hij => by rw [coeff_C_mul, coeff_C_mul, h i j hij]

theorem teq_iff_degree : TEq n p q ↔ ∀ e : Fin 2 →₀ ℕ, e.degree ≤ n → p.coeff e = q.coeff e := by
  constructor
  · intro h e he
    rw [← key_eq e]
    refine h _ _ ?_
    rw [← degree_key, key_eq]
    exact he
  · intro h i j hij
    exact h _ (by rw [degree_key]; exact hij)

theorem TEq.mul (h₁ : TEq n p q) (h₂ : TEq n p' q') : TEq n (p * p') (q * q') := by
  classical
  rw [teq_iff_degree] at h₁ h₂ ⊢
  intro e he
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_antidiagonal] at hc
  have hd : c.1.degree + c.2.degree = e.degree := by rw [← map_add, hc]
  rw [h₁ c.1 (by omega), h₂ c.2 (by omega)]

theorem TEq.pderiv0 (h : TEq (n + 1) p q) : TEq n (pderiv 0 p) (pderiv 0 q) := fun i j hij => by
  rw [coeff_pderiv, coeff_pderiv]
  have : key i j + Finsupp.single 0 1 = key (i + 1) j := by
    ext c; fin_cases c <;> simp [key]
  rw [this, h (i + 1) j (by omega)]

theorem TEq.pderiv1 (h : TEq (n + 1) p q) : TEq n (pderiv 1 p) (pderiv 1 q) := fun i j hij => by
  rw [coeff_pderiv, coeff_pderiv]
  have : key i j + Finsupp.single 1 1 = key i (j + 1) := by
    ext c; fin_cases c <;> simp [key]
  rw [this, h i (j + 1) (by omega)]

theorem coeff_hc_key (m i j : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    (homogeneousComponent m p).coeff (key i j) = if i + j = m then p.coeff (key i j) else 0 := by
  rw [coeff_homogeneousComponent, degree_key]

theorem TEq.hc {m n' : ℕ} (h : TEq n p q) (hm : m ≤ n) :
    TEq n' (homogeneousComponent m p) (homogeneousComponent m q) := fun i j _ => by
  rw [coeff_hc_key, coeff_hc_key]
  split_ifs with h'
  · exact h i j (by omega)
  · rfl

end TEqSec

/-! ### The evaluation map -/

section Evl

theorem coeff_evl (l : ℝ) (f : Pressure.Poly) (e : Fin 2 →₀ ℕ) : (evl l f).coeff e = f.coeff e l := by
  simp [evl, coeff_map]

theorem evl_C (l : ℝ) (c : ℝ → ℝ) : evl l (C c) = C (c l) := by simp [evl]

theorem evl_X (l : ℝ) (i : Fin 2) : evl l (X i) = X i := by simp [evl]

theorem evl_pderiv (l : ℝ) (i : Fin 2) (f : Pressure.Poly) : evl l (pderiv i f) = pderiv i (evl l f) := by
  simp only [evl]
  rw [pderiv_map]

theorem evl_hc (l : ℝ) (m : ℕ) (f : Pressure.Poly) :
    evl l (homogeneousComponent m f) = homogeneousComponent m (evl l f) := by
  ext e
  simp only [coeff_evl, coeff_homogeneousComponent]
  split_ifs <;> rfl

end Evl

/-! ### Soundness of the operations -/

section Ops

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n : ℕ} {f g : Pressure.Poly} {t s : OTab}

theorem Rep.mono {m : ℕ} (h : Rep x J n f t) (hm : m ≤ n) : Rep x J m f t := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · exact fun l hl => (h l hl).mono hm

theorem Rep.congr (h : Rep x J n f t) (e : f = g) : Rep x J n g t := e ▸ h

theorem rep_add (h₁ : Rep x J n f t) (h₂ : Rep x J n g s) : Rep x J n (f + g) (addO t s) := by
  rcases t with _ | ⟨N₁, T₁⟩ <;> rcases s with _ | ⟨N₂, T₂⟩ <;> try trivial
  simp only [addO]
  cases hb : Nat.beq N₁ N₂
  · intro l hl
    rw [tpoly_normT, tpoly_append, tpoly_smulT, tpoly_smulT, map_add, mul_add]
    have h1 : ((Nat.lcm N₁ N₂ / N₁ : ℕ) : ℝ) * N₁ = Nat.lcm N₁ N₂ := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left N₁ N₂)
    have h2 : ((Nat.lcm N₁ N₂ / N₂ : ℕ) : ℝ) * N₂ = Nat.lcm N₁ N₂ := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right N₁ N₂)
    have e1 : C ((Nat.lcm N₁ N₂ : ℕ) : ℝ) * evl l f =
        C ((((Nat.lcm N₁ N₂ / N₁ : ℕ) : ℤ)) : ℝ) * (C (N₁ : ℝ) * evl l f) := by
      rw [← mul_assoc, ← C_mul, Int.cast_natCast, h1]
    have e2 : C ((Nat.lcm N₁ N₂ : ℕ) : ℝ) * evl l g =
        C ((((Nat.lcm N₁ N₂ / N₂ : ℕ) : ℤ)) : ℝ) * (C (N₂ : ℝ) * evl l g) := by
      rw [← mul_assoc, ← C_mul, Int.cast_natCast, h2]
    rw [e1, e2]
    exact ((h₁ l hl).C_mul _).add ((h₂ l hl).C_mul _)
  · have he : N₁ = N₂ := Nat.eq_of_beq_eq_true hb
    subst he
    intro l hl
    rw [tpoly_normT, tpoly_append, map_add, mul_add]
    exact (h₁ l hl).add (h₂ l hl)

theorem rep_neg (h : Rep x J n f t) : Rep x J n (-f) (negO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl
    rw [tpoly_negT, map_neg, mul_neg]
    exact (h l hl).neg

theorem rep_sub (h₁ : Rep x J n f t) (h₂ : Rep x J n g s) : Rep x J n (f - g) (subO t s) := by
  rw [sub_eq_add_neg]
  exact rep_add h₁ (rep_neg h₂)

theorem rep_mul (h₁ : Rep x J n f t) (h₂ : Rep x J n g s) : Rep x J n (f * g) (mulO n t s) := by
  rcases t with _ | ⟨N₁, T₁⟩ <;> rcases s with _ | ⟨N₂, T₂⟩ <;> try trivial
  simp only [mulO]
  cases hb : mulOk T₁ T₂
  · trivial
  · intro l hl
    have e : C ((N₁ * N₂ : ℕ) : ℝ) * evl l (f * g) = (C (N₁ : ℝ) * evl l f) * (C (N₂ : ℝ) * evl l g) := by
      rw [map_mul]; push_cast; rw [C_mul]; ring
    rw [e]
    refine ((h₁ l hl).mul (h₂ l hl)).trans fun i j hij => ?_
    rw [tpoly_normT, coeff_tpoly_thT, ite_eq_left hij, tpoly_mulAll _ _ hb]

theorem lt_of_ble_false' {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  rw [Nat.ble_eq_true_of_le (by omega)] at h
  exact Bool.false_ne_true h.symm

/-- The guards `k ki = 1`, `nu ni = 1` (variables `0, 1` and `2, 3`) on `J`. -/
def Guards (x : ℕ → ℝ → ℝ) (J : Set ℝ) : Prop := ∀ l ∈ J, x 0 l * x 1 l = 1 ∧ x 2 l * x 3 l = 1

theorem minD_eq (i j m : ℕ) : minD i j m = min (digit m i) (digit m j) := by
  have hi : Nat.mod (Nat.div m (Nat.pow 256 i)) 256 = digit m i := rfl
  have hj : Nat.mod (Nat.div m (Nat.pow 256 j)) 256 = digit m j := rfl
  unfold minD
  rw [hi, hj]
  cases h : Nat.ble (digit m i) (digit m j)
  · have := lt_of_ble_false' h
    simp only [Bool.cond_false]
    omega
  · have := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true]
    omega

theorem mono_cancelCode (y : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) (hy : y i * y j = 1) (m : ℕ) :
    mono y (cancelCode i j m) = mono y m ∧ ∀ l, l ≠ i → l ≠ j → digit (cancelCode i j m) l = digit m l := by
  have hc : cancelCode i j m = m - minD i j m * 256 ^ j - minD i j m * 256 ^ i := rfl
  rw [hc, minD_eq]
  set c := min (digit m i) (digit m j)
  obtain ⟨h1, h2⟩ := QS.RowLiftAlt.mono_sub_units y (j := j) c m (min_le_right _ _)
  obtain ⟨h3, h4⟩ := QS.RowLiftAlt.mono_sub_units y (j := i) c (m - c * 256 ^ j)
    (by rw [h2 i hij]; exact min_le_left _ _)
  refine ⟨?_, fun l hli hlj => by rw [h4 l hli, h2 l hlj]⟩
  rw [h1, h3, mul_assoc, ← mul_pow, hy, one_pow, mul_one]

theorem mono_redCode (y : ℕ → ℝ) (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1) (m : ℕ) :
    mono y (redCode m) = mono y m := by
  unfold redCode
  rw [(mono_cancelCode y (by norm_num) h23 _).1, (mono_cancelCode y (by norm_num) h01 _).1]

theorem val_redP {l : ℝ} (hg : x 0 l * x 1 l = 1 ∧ x 2 l * x 3 l = 1) (p : CPoly) : val x l (redP p) = val x l p := by
  unfold val
  induction p with
  | nil => rfl
  | cons t p ih =>
    show QS.Cert.eval _ (addAux (t.1, redCode t.2) (fun ys => ys) (redP p)) = _
    rw [eval_addAux _ _ (fun ys => ys) 0 (fun zs => by simp), ih, eval_cons,
      mono_redCode (fun k => x k l) hg.1 hg.2]
    ring

theorem tpoly_redT {l : ℝ} (hg : x 0 l * x 1 l = 1 ∧ x 2 l * x 3 l = 1) (T : Table) :
    tpoly x l (redT T) = tpoly x l T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [redT, List.map_cons] at ih ⊢
    rw [tpoly_cons, tpoly_cons, ih, val_redP hg]

theorem rep_red (hG : Guards x J) (h : Rep x J n f t) : Rep x J n f (redO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl
    show TEq n _ (tpoly x l (redT T))
    rw [tpoly_redT (hG l hl)]
    exact h l hl

theorem val_divP {l : ℝ} {g : ℕ} (hg : (g : ℝ) ≠ 0) (p : CPoly) (h : ∀ t ∈ p, (g : ℤ) ∣ t.1) :
    val x l (p.map fun t => (t.1 / (g : ℤ), t.2)) = val x l p / g := by
  induction p with
  | nil => simp [val]
  | cons t p ih =>
    simp only [List.map_cons, val, eval_cons] at ih ⊢
    rw [ih fun s hs => h s (List.mem_cons_of_mem _ hs),
      Int.cast_div (h t List.mem_cons_self) (by exact_mod_cast hg)]
    push_cast
    ring

theorem tpoly_divT {l : ℝ} {g : ℕ} (hg : (g : ℝ) ≠ 0) (T : Table) (h : ∀ e ∈ T, ∀ t ∈ e.2, (g : ℤ) ∣ t.1) :
    tpoly x l (divT g T) = C (1 / (g : ℝ)) * tpoly x l T := by
  induction T with
  | nil => simp [divT, tpoly]
  | cons e T ih =>
    simp only [divT, List.map_cons] at ih ⊢
    rw [tpoly_cons, tpoly_cons, ih fun e' he' => h e' (List.mem_cons_of_mem _ he'),
      val_divP hg _ (h e List.mem_cons_self), mul_add, C_mul_monomial]
    congr 2
    ring

theorem rep_div (h : Rep x J n f t) : Rep x J n f (divO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  simp only [divO]
  cases hb : (Nat.blt 1 (gcdT N T) && Nat.beq (N % gcdT N T) 0 && divOk (gcdT N T) T)
  · exact h
  · simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have hg1 : 1 < gcdT N T := by simpa [Nat.blt_eq] using h1
    have hg0 : ((gcdT N T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show gcdT N T ≠ 0 by omega)
    have hgN : gcdT N T ∣ N := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)
    have hdiv : ∀ e ∈ T, ∀ t ∈ e.2, ((gcdT N T : ℕ) : ℤ) ∣ t.1 := by
      intro e he t ht
      simp only [divOk, List.all_eq_true] at h3
      exact Int.dvd_of_emod_eq_zero ((intIsZero_iff _).mp (h3 e he t ht))
    intro l hl i j hij
    show (C ((N / gcdT N T : ℕ) : ℝ) * evl l f).coeff _ = (tpoly x l (divT (gcdT N T) T)).coeff _
    rw [tpoly_divT hg0 T hdiv, coeff_C_mul, coeff_C_mul, ← h l hl i j hij, coeff_C_mul,
      Nat.cast_div hgN hg0]
    field_simp

theorem rep_mulR (hG : Guards x J) (h₁ : Rep x J n f t) (h₂ : Rep x J n g s) :
    Rep x J n (f * g) (mulR n t s) :=
  rep_div (rep_red hG (rep_mul h₁ h₂))

theorem rep_pow (h : Rep x J n f t) (k : ℕ) : Rep x J n (f ^ k) (powO n t k) := by
  induction k with
  | zero =>
    intro l hl
    simp only [pow_zero, map_one, Nat.cast_one, mul_one]
    refine TEq.of_eq ?_
    rw [tpoly_cons, tpoly_nil, add_zero, val_one]
    simp [key]
  | succ k ih =>
    rw [pow_succ]
    exact rep_mul ih h

theorem rep_du (h : Rep x J (n + 1) f t) : Rep x J n (Pressure.du f) (duO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl
    have e : C (N : ℝ) * evl l (Pressure.du f) = pderiv 0 (C (N : ℝ) * evl l f) := by
      rw [Pressure.du, evl_pderiv, pderiv_C_mul]
    rw [e]
    exact (h l hl).pderiv0.trans (TEq.of_eq (tpoly_duT T).symm)

theorem rep_dv (h : Rep x J (n + 1) f t) : Rep x J n (Pressure.dv f) (dvO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl
    have e : C (N : ℝ) * evl l (Pressure.dv f) = pderiv 1 (C (N : ℝ) * evl l f) := by
      rw [Pressure.dv, evl_pderiv, pderiv_C_mul]
    rw [e]
    exact (h l hl).pderiv1.trans (TEq.of_eq (tpoly_dvT T).symm)

theorem rep_hc {m n' : ℕ} (h : Rep x J n f t) (hm : m ≤ n) :
    Rep x J n' (Pressure.degreePart f m) (hcO m t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl
    have e : C (N : ℝ) * evl l (Pressure.degreePart f m) =
        homogeneousComponent m (C (N : ℝ) * evl l f) := by
      rw [Pressure.degreePart, evl_hc, homogeneousComponent_C_mul]
    rw [e]
    refine ((h l hl).hc (n' := n') hm).trans fun i j _ => ?_
    rw [coeff_hc_key, coeff_tpoly_hcT]

theorem rep_axial {N : ℕ} {P : CPoly} {c : ℝ → ℝ} (hc : ∀ l ∈ J, (N : ℝ) * c l = val x l P) :
    Rep x J n (Pressure.axial c) (cstO N P) := by
  intro l hl
  refine TEq.of_eq ?_
  rw [Pressure.axial, evl_C, ← C_mul, hc l hl, tpoly_cons, tpoly_nil, add_zero, C_apply]
  simp [key]

theorem rep_u : Rep x J n Pressure.u uO := by
  intro l _
  refine TEq.of_eq ?_
  rw [Pressure.u, evl_X, Nat.cast_one, C_1, one_mul, tpoly_cons, tpoly_nil, add_zero, val_one]
  simp [key, X]

theorem rep_v : Rep x J n Pressure.v vO := by
  intro l _
  refine TEq.of_eq ?_
  rw [Pressure.v, evl_X, Nat.cast_one, C_1, one_mul, tpoly_cons, tpoly_nil, add_zero, val_one]
  simp [key, X]

theorem rep_one : Rep x J n (1 : Pressure.Poly) (cstO 1 [(1, 0)]) := by
  intro l _
  refine TEq.of_eq ?_
  rw [map_one, Nat.cast_one, C_1, one_mul, tpoly_cons, tpoly_nil, add_zero, val_one]
  simp [key]

theorem rep_zero : Rep x J n (0 : Pressure.Poly) (some (1, [])) := by
  intro l _
  refine TEq.of_eq ?_
  simp

theorem rep_coeff {i j n' : ℕ} (h : Rep x J n f t) (hij : i + j ≤ n) :
    Rep x J n' (Pressure.axial (Pressure.coeff f i j)) (coeffO i j t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · simp only [coeffO, Option.map_some]
    refine rep_axial fun l hl => ?_
    have := h l hl i j hij
    rw [coeff_C_mul, coeff_evl, coeff_tpoly] at this
    exact this

end Ops

/-! ### The rotation, sums, and vanishing low coefficients -/

section More

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n : ℕ} {f g : Pressure.Poly} {t s : OTab} {l : ℝ}

theorem X0_mul_monomial (i j : ℕ) (c : ℝ) :
    (X 0 : MvPolynomial (Fin 2) ℝ) * monomial (key i j) c = monomial (key (i + 1) j) c := by
  have e : Finsupp.single (0 : Fin 2) 1 + key i j = key (i + 1) j := by
    simp only [key, Finsupp.single_add]; abel
  rw [X, monomial_mul_monomial, one_mul, e]

theorem X1_mul_monomial (i j : ℕ) (c : ℝ) :
    (X 1 : MvPolynomial (Fin 2) ℝ) * monomial (key i j) c = monomial (key i (j + 1)) c := by
  have e : Finsupp.single (1 : Fin 2) 1 + key i j = key i (j + 1) := by
    simp only [key, Finsupp.single_add]; abel
  rw [X, monomial_mul_monomial, one_mul, e]

theorem tpoly_shiftUT (T : Table) : tpoly x l (shiftUT T) = X 0 * tpoly x l T := by
  induction T with
  | nil => simp [shiftUT]
  | cons a T ih =>
    simp only [shiftUT, List.map_cons] at ih ⊢
    rw [tpoly_cons, tpoly_cons, ih, mul_add, X0_mul_monomial]

theorem tpoly_shiftVT (T : Table) : tpoly x l (shiftVT T) = X 1 * tpoly x l T := by
  induction T with
  | nil => simp [shiftVT]
  | cons a T ih =>
    simp only [shiftVT, List.map_cons] at ih ⊢
    rw [tpoly_cons, tpoly_cons, ih, mul_add, X1_mul_monomial]

/-- The rotation on real binary polynomials. -/
noncomputable def Rr (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 0 * pderiv 1 p - X 1 * pderiv 0 p

theorem tpoly_RT (T : Table) : tpoly x l (RT T) = Rr (tpoly x l T) := by
  rw [RT, tpoly_append, tpoly_negT, tpoly_shiftUT, tpoly_shiftVT, tpoly_dvT, tpoly_duT, Rr, sub_eq_add_neg]

theorem coeff_X0_mul_succ (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    (X 0 * p).coeff (key (i + 1) j) = p.coeff (key i j) := by
  classical
  rw [coeff_X_mul', ite_eq_left (by simp [key])]
  congr 1
  ext a; fin_cases a <;> simp [key]

theorem coeff_X0_mul_zero (p : MvPolynomial (Fin 2) ℝ) (j : ℕ) : (X 0 * p).coeff (key 0 j) = 0 := by
  classical
  rw [coeff_X_mul', ite_eq_right (by simp [key])]

theorem coeff_X1_mul_succ (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    (X 1 * p).coeff (key i (j + 1)) = p.coeff (key i j) := by
  classical
  rw [coeff_X_mul', ite_eq_left (by simp [key])]
  congr 1
  ext a; fin_cases a <;> simp [key]

theorem coeff_X1_mul_zero (p : MvPolynomial (Fin 2) ℝ) (i : ℕ) : (X 1 * p).coeff (key i 0) = 0 := by
  classical
  rw [coeff_X_mul', ite_eq_right (by simp [key])]

theorem coeff_pderiv0_key (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    (pderiv 0 p).coeff (key i j) = p.coeff (key (i + 1) j) * ((i : ℝ) + 1) := by
  rw [coeff_pderiv, key_apply0]
  congr 2
  ext a; fin_cases a <;> simp [key]

theorem coeff_pderiv1_key (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    (pderiv 1 p).coeff (key i j) = p.coeff (key i (j + 1)) * ((j : ℝ) + 1) := by
  rw [coeff_pderiv, key_apply1]
  congr 2
  ext a; fin_cases a <;> simp [key]

theorem TEq.R {p q : MvPolynomial (Fin 2) ℝ} (h : TEq n p q) : TEq n (Rr p) (Rr q) := by
  intro i j hij
  have hu : (X 0 * pderiv 1 p).coeff (key i j) = (X 0 * pderiv 1 q).coeff (key i j) := by
    cases i with
    | zero => rw [coeff_X0_mul_zero, coeff_X0_mul_zero]
    | succ i => rw [coeff_X0_mul_succ, coeff_X0_mul_succ, coeff_pderiv1_key, coeff_pderiv1_key,
        h i (j + 1) (by omega)]
  have hv : (X 1 * pderiv 0 p).coeff (key i j) = (X 1 * pderiv 0 q).coeff (key i j) := by
    cases j with
    | zero => rw [coeff_X1_mul_zero, coeff_X1_mul_zero]
    | succ j => rw [coeff_X1_mul_succ, coeff_X1_mul_succ, coeff_pderiv0_key, coeff_pderiv0_key,
        h (i + 1) j (by omega)]
  rw [Rr, Rr, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, hu, hv]

theorem evl_R (l : ℝ) (f : Pressure.Poly) : evl l (Pressure.R f) = Rr (evl l f) := by
  simp only [Pressure.R, Pressure.u, Pressure.v, Pressure.du, Pressure.dv, map_sub, map_mul, evl_X,
    evl_pderiv, Rr]

theorem Rr_C_mul (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) : Rr (C c * p) = C c * Rr p := by
  simp only [Rr, pderiv_C_mul]
  ring

/-- **The rotation**, at the same degree. -/
theorem rep_R (h : Rep x J n f t) : Rep x J n (Pressure.R f) (RO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl
    show TEq n _ (tpoly x l (RT T))
    rw [evl_R, ← Rr_C_mul, tpoly_RT]
    exact (h l hl).R

theorem rep_shiftU (h : Rep x J n f t) : Rep x J (n + 1) (Pressure.u * f) (shiftUO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl i j hij
    show _ = (tpoly x l (shiftUT T)).coeff _
    rw [tpoly_shiftUT, map_mul, Pressure.u, evl_X, mul_left_comm]
    cases i with
    | zero => rw [coeff_X0_mul_zero, coeff_X0_mul_zero]
    | succ i => rw [coeff_X0_mul_succ, coeff_X0_mul_succ, h l hl i j (by omega)]

theorem rep_shiftV (h : Rep x J n f t) : Rep x J (n + 1) (Pressure.v * f) (shiftVO t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl i j hij
    show _ = (tpoly x l (shiftVT T)).coeff _
    rw [tpoly_shiftVT, map_mul, Pressure.v, evl_X, mul_left_comm]
    cases j with
    | zero => rw [coeff_X1_mul_zero, coeff_X1_mul_zero]
    | succ j => rw [coeff_X1_mul_succ, coeff_X1_mul_succ, h l hl i j (by omega)]

theorem rep_sum_range (F : ℕ → Pressure.Poly) (G : ℕ → OTab) (k : ℕ)
    (h : ∀ a < k, Rep x J n (F a) (G a)) : Rep x J n (∑ a ∈ Finset.range k, F a) (sumO G k) := by
  induction k with
  | zero => simpa [sumO] using (rep_zero (x := x) (J := J) (n := n))
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact rep_add (ih fun a ha => h a (by omega)) (h k (by omega))

theorem rep_sum_Icc (F : ℕ → Pressure.Poly) (G : ℕ → OTab) (a k : ℕ)
    (h : ∀ i < k + 1, Rep x J n (F (a + i)) (G (a + i))) :
    Rep x J n (∑ i ∈ Finset.Icc a (a + k), F i) (sumO (fun i => G (a + i)) (k + 1)) := by
  have e : ∀ k, ∑ i ∈ Finset.Icc a (a + k), F i = ∑ i ∈ Finset.range (k + 1), F (a + i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a + (k + 1) = a + k + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
        Finset.sum_range_succ (n := k + 1)]
      rw [show a + k + 1 = a + (k + 1) by omega]
  rw [e]
  exact rep_sum_range _ _ _ h

/-- `through f m` agrees with `f` below its cut. -/
theorem rep_through_low {m : ℕ} (h : Rep x J n f t) (hm : n ≤ m) :
    Rep x J n (Pressure.through f m) t := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl i j hij
    rw [← h l hl i j hij, coeff_C_mul, coeff_C_mul, Pressure.through, map_sum, coeff_sum]
    simp only [Pressure.degreePart, evl_hc, coeff_hc_key]
    rw [Finset.sum_ite_eq, ite_eq_left (by simp; omega)]

/-- All coefficients of total degree below `m` vanish. -/
def LowZero (m : ℕ) (f : Pressure.Poly) : Prop := ∀ i j : ℕ, i + j < m → f.coeff (key i j) = 0

theorem LowZero.coeff {m : ℕ} (h : LowZero m f) (e : Fin 2 →₀ ℕ) (he : e.degree < m) : f.coeff e = 0 := by
  rw [← key_eq e]
  refine h _ _ ?_
  rw [← degree_key, key_eq]
  exact he

theorem lowZero_zero_deg (f : Pressure.Poly) : LowZero 0 f := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem LowZero.mono {m m' : ℕ} (h : LowZero m f) (hm : m' ≤ m) : LowZero m' f :=
  fun i j hij => h i j (by omega)

theorem LowZero.add {m : ℕ} (h₁ : LowZero m f) (h₂ : LowZero m g) : LowZero m (f + g) :=
  fun i j hij => by rw [coeff_add', h₁ i j hij, h₂ i j hij, add_zero]

theorem LowZero.neg {m : ℕ} (h : LowZero m f) : LowZero m (-f) :=
  fun i j hij => by rw [MvPolynomial.coeff_neg, h i j hij, neg_zero]

theorem LowZero.sub {m : ℕ} (h₁ : LowZero m f) (h₂ : LowZero m g) : LowZero m (f - g) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem LowZero.mul {a b : ℕ} (h₁ : LowZero a f) (h₂ : LowZero b g) : LowZero (a + b) (f * g) := by
  classical
  intro i j hij
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [Finset.mem_antidiagonal] at hc
  have hd : c.1.degree + c.2.degree = i + j := by rw [← map_add, hc, degree_key]
  by_cases h1 : c.1.degree < a
  · rw [h₁.coeff c.1 h1, zero_mul]
  · rw [h₂.coeff c.2 (by omega), mul_zero]

theorem lowZero_u : LowZero 1 Pressure.u := fun i j hij => by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
  have e : key 0 0 = 0 := by simp [key]
  rw [Pressure.u, e, coeff_zero_X]

theorem lowZero_v : LowZero 1 Pressure.v := fun i j hij => by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
  have e : key 0 0 = 0 := by simp [key]
  rw [Pressure.v, e, coeff_zero_X]

theorem LowZero.pow {a : ℕ} (h : LowZero a f) (k : ℕ) : LowZero (a * k) (f ^ k) := by
  induction k with
  | zero => exact lowZero_zero_deg _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

theorem lowZero_q : LowZero 2 Pressure.q := by
  have hu : LowZero 2 (Pressure.u ^ 2) := by simpa using lowZero_u.pow 2
  have hv : LowZero 2 (Pressure.v ^ 2) := by simpa using lowZero_v.pow 2
  exact hu.add hv

theorem lowZero_hc (f : Pressure.Poly) (m : ℕ) : LowZero m (Pressure.degreePart f m) := fun i j hij => by
  rw [Pressure.degreePart, coeff_homogeneousComponent, degree_key, ite_eq_right (by omega)]

theorem LowZero.du {m : ℕ} (h : LowZero (m + 1) f) : LowZero m (Pressure.du f) := fun i j hij => by
  have e : key i j + Finsupp.single 0 1 = key (i + 1) j := by ext c; fin_cases c <;> simp [key]
  rw [Pressure.du, coeff_pderiv, e, h (i + 1) j (by omega), zero_mul]

theorem LowZero.dv {m : ℕ} (h : LowZero (m + 1) f) : LowZero m (Pressure.dv f) := fun i j hij => by
  have e : key i j + Finsupp.single 1 1 = key i (j + 1) := by ext c; fin_cases c <;> simp [key]
  rw [Pressure.dv, coeff_pderiv, e, h i (j + 1) (by omega), zero_mul]

theorem LowZero.R {m : ℕ} (h : LowZero m f) : LowZero m (Pressure.R f) := by
  cases m with
  | zero => exact lowZero_zero_deg _
  | succ m =>
    have h1 : LowZero (1 + m) (Pressure.u * Pressure.dv f) := lowZero_u.mul h.dv
    have h2 : LowZero (1 + m) (Pressure.v * Pressure.du f) := lowZero_v.mul h.du
    rw [Nat.add_comm] at h1 h2
    exact h1.sub h2

theorem LowZero.mul_left {b : ℕ} (h : LowZero b g) (f : Pressure.Poly) : LowZero b (f * g) := by
  simpa using (lowZero_zero_deg f).mul h

theorem LowZero.mul_right {a : ℕ} (h : LowZero a f) (g : Pressure.Poly) : LowZero a (f * g) := by
  simpa using h.mul (lowZero_zero_deg g)

/-- A polynomial vanishing below degree `m > n` is represented by the empty table. -/
theorem rep_lowZero {m : ℕ} (h : LowZero m f) (hm : n < m) : Rep x J n f zeroO := by
  intro l _ i j hij
  rw [coeff_C_mul, coeff_evl, h i j (by omega)]
  simp

end More

/-! ### The arclength derivative -/

/-- The analytic data of the derivative: `J` open, every variable `C^∞` on `J`, the rates `rs` and the
constants `cs` hold at every point of `J`. -/
structure Env (x : ℕ → ℝ → ℝ) (J : Set ℝ) (rs : List (ℕ × CPoly)) (cs : List ℕ) : Prop where
  isOpen : IsOpen J
  smooth : ∀ i, ContDiffOn ℝ ∞ (x i) J
  rates : ∀ c ∈ rs, ∀ l ∈ J, deriv (x c.1) l = val x l c.2
  consts : ∀ j ∈ cs, ∀ l ∈ J, deriv (x j) l = 0
  guards : Guards x J

theorem addP_negP_self (P : CPoly) : addP P (negP P) = [] := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    have e : negP (t :: P) = (Int.neg t.1, t.2) :: negP P := rfl
    have h1 : Nat.blt t.2 t.2 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
    have h3 : intIsZero (Int.add t.1 (Int.neg t.1)) = true :=
      (intIsZero_iff _).mpr (Int.add_right_neg t.1)
    rw [e, addP_cons, addAux_cons, h1, Nat.beq_refl, h3]
    exact ih

theorem checkDeriv_self (rs : List (ℕ × CPoly)) (P : CPoly) (h : compsOk P rs 0 = true) :
    checkDeriv 0 0 rs P (derivD 0 0 rs P) = true := by
  unfold checkDeriv
  rw [h, addP_negP_self]
  rfl

/-- `Pressure.D` differentiates each coefficient, by `coeff_D` for any exponent. -/
theorem coeff_D_any (f : Pressure.Poly) (e : Fin 2 →₀ ℕ) : (Pressure.D f).coeff e = deriv (f.coeff e) := by
  classical
  simp only [Pressure.D, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hs
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    funext t
    exact (deriv_const t (0 : ℝ)).symm

section Deriv

open QS.PressureRowModel

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n : ℕ} {f : Pressure.Poly} {rs : List (ℕ × CPoly)} {cs : List ℕ}

theorem eval_lookT_DT (E : Env x J rs cs) (T : Table) (hT : dOk rs cs T = true) (i j : ℕ) :
    eval (fun k => lift J (x k)) (lookT (DT rs T) i j) =
      δ E.isOpen (eval (fun k => lift J (x k)) (lookT T i j)) := by
  induction T with
  | nil => simp [DT, lookT]
  | cons t T ih =>
    simp only [dOk, List.all_cons, Bool.and_eq_true] at hT
    have hT' : dOk rs cs T = true := hT.2
    simp only [DT, List.map_cons] at ih ⊢
    rw [eval_lookT_cons, eval_lookT_cons, ih hT', map_add]
    congr 1
    split_ifs
    · exact QS.RowLift.derivStep rs cs 64 (checkDeriv_self rs t.2 hT.1.1) hT.1.2 _ _
        (rates_lift E.isOpen E.smooth fun c hc l hl => E.rates c hc l hl)
        (consts_lift E.isOpen E.smooth fun j hj l hl => E.consts j hj l hl)
    · rw [map_zero]

/-- **The derivative.** On open `J`, with the rates of the variables, `Pressure.D` acts on a table as the
derivation `derivD` on each entry. -/
theorem rep_D (E : Env x J rs cs) {t : OTab} (h : Rep x J n f t) :
    Rep x J n (Pressure.D f) (DO rs cs t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  simp only [DO]
  cases hb : dOk rs cs T
  · trivial
  intro l hl i j hij
  rw [coeff_C_mul, coeff_evl, coeff_tpoly, coeff_D_any]
  have hev : ∀ l' : J, ev l' (eval (fun k => lift J (x k)) (lookT T i j)) =
      (fun s => (N : ℝ) * f.coeff (key i j) s) l' := fun l' => by
    rw [QS.PressureRowModel.map_eval]
    simp only [ev_lift (E.smooth _)]
    have := h l' l'.2 i j hij
    rw [coeff_C_mul, coeff_evl, coeff_tpoly] at this
    exact this.symm
  have e1 := ev_δ_of (f := fun s => (N : ℝ) * f.coeff (key i j) s) E.isOpen hev ⟨l, hl⟩
  rw [← eval_lookT_DT E T hb, QS.PressureRowModel.map_eval] at e1
  simp only [ev_lift (E.smooth _)] at e1
  rw [val, e1, deriv_const_mul_field']

end Deriv

/-! ### Integration in `v` -/

theorem coeff_integralV (f : Pressure.Poly) (l : ℝ) (i j : ℕ) :
    (Pressure.integralV f).coeff (key i (j + 1)) l = f.coeff (key i j) l / ((j : ℝ) + 1) := by
  classical
  simp only [Pressure.integralV, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have he : ∀ e : Fin 2 →₀ ℕ, (e + Finsupp.single 1 1 = key i (j + 1)) ↔ e = key i j := by
    intro e
    have : key i (j + 1) = key i j + Finsupp.single 1 1 := by ext c; fin_cases c <;> simp [key]
    rw [this, add_left_inj]
  simp only [he]
  rw [Finset.sum_ite_eq']
  split_ifs with hs
  · simp [key_apply1]
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    simp

theorem coeff_integralV_zero (f : Pressure.Poly) (i : ℕ) :
    (Pressure.integralV f).coeff (key i 0) = 0 := by
  classical
  simp only [Pressure.integralV, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [ite_eq_right]
  intro h
  have := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  simp [key_apply1] at this

section IntV

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n : ℕ} {f : Pressure.Poly} {l : ℝ}

theorem val_lookT_intVT (L : ℕ) (T : Table) (i j : ℕ) :
    val x l (lookT (intVT L T) i (j + 1)) = ((L / (j + 1) : ℕ) : ℝ) * val x l (lookT T i j) := by
  induction T with
  | nil => simp [intVT, lookT, val_nil]
  | cons t T ih =>
    simp only [intVT, List.map_cons] at ih ⊢
    rw [val_lookT_cons, val_lookT_cons, ih, mul_add]
    congr 1
    by_cases h : t.1.1 = i ∧ t.1.2 = j
    · rw [ite_eq_left (by simp [h.1, h.2]), ite_eq_left h, val_shiftP, h.2]
      push_cast
      rfl
    · rw [ite_eq_right (by simpa using h), ite_eq_right h, mul_zero]

theorem val_lookT_intVT_zero (L : ℕ) (T : Table) (i : ℕ) : val x l (lookT (intVT L T) i 0) = 0 := by
  induction T with
  | nil => simp [intVT, lookT, val_nil]
  | cons t T ih =>
    simp only [intVT, List.map_cons] at ih ⊢
    rw [val_lookT_cons, ih, ite_eq_right (by simp), zero_add]

theorem lookT_eq_nil_of_ok (L : ℕ) (T : Table) (h : intVOk L T = true) (i j : ℕ)
    (hj : ¬ (j + 1) ∣ L) : lookT T i j = [] := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [intVOk, List.all_cons, Bool.and_eq_true] at h
    unfold lookT at ih ⊢
    rw [List.filter_cons, ite_eq_right, ih h.2]
    intro hb
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hb
    have h1 := h.1
    rw [Nat.beq_eq, hb.2] at h1
    exact hj (Nat.dvd_of_mod_eq_zero h1)

theorem rep_intV {L : ℕ} {t : OTab} (h : Rep x J n f t) :
    Rep x J (n + 1) (Pressure.integralV f) (intVO L t) := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  simp only [intVO]
  cases hb : intVOk L T
  · trivial
  intro l hl i j hij
  rw [coeff_C_mul, coeff_evl, coeff_tpoly]
  cases j with
  | zero => rw [coeff_integralV_zero, val_lookT_intVT_zero, Pi.zero_apply, mul_zero]
  | succ j =>
    rw [coeff_integralV, val_lookT_intVT]
    have hr := h l hl i j (by omega)
    rw [coeff_C_mul, coeff_evl, coeff_tpoly] at hr
    by_cases hd : (j + 1) ∣ L
    · rw [Nat.cast_div hd (by positivity), ← hr]
      push_cast
      field_simp
    · rw [lookT_eq_nil_of_ok L T hb i j hd, val_nil] at hr
      rw [lookT_eq_nil_of_ok L T hb i j hd, val_nil, mul_zero]
      have : (N : ℝ) * f.coeff (key i j) l = 0 := hr
      calc ((N * L : ℕ) : ℝ) * (f.coeff (key i j) l / ((j : ℝ) + 1))
          = (L : ℝ) * ((N : ℝ) * f.coeff (key i j) l) / ((j : ℝ) + 1) := by push_cast; ring
        _ = 0 := by rw [this]; simp

end IntV

/-! ### The final comparison -/

/-- `true` iff the table is present, `N ≠ 0`, and `N · jet = c · x_iv · (entry (i, j))` modulo the
guards `x 0 x 1 = 1`, `x 2 x 3 = 1` (Laurent check with shifts `S`, `S'`). -/
def finalCheck (S S' : ℕ) (jet : CPoly) (c : ℤ) (iv i j : ℕ) : OTab → Bool
  | some (N, T) => !(Nat.beq N 0) &&
      QS.RowLiftAlt.checkLaurent 0 1 2 3 S S'
        [((0, 0), [((N : ℤ), 0)], jet), ((0, 0), [(-c, iv)], lookT T i j)]
  | none => false

theorem finalCheck_sound {x : ℕ → ℝ → ℝ} {J : Set ℝ} {n : ℕ} {f : Pressure.Poly} {t : OTab}
    {S S' : ℕ} {jet : CPoly} {c : ℤ} {iv i j : ℕ} (h : Rep x J n f t)
    (hc : finalCheck S S' jet c iv i j t = true) (hij : i + j ≤ n) {l : ℝ} (hl : l ∈ J)
    (hk : x 0 l * x 1 l = 1) (hn : x 2 l * x 3 l = 1) :
    val x l jet = c * mono (fun k => x k l) iv * f.coeff (key i j) l := by
  rcases t with _ | ⟨N, T⟩
  · simp [finalCheck] at hc
  simp only [finalCheck, Bool.and_eq_true, Bool.not_eq_true'] at hc
  have hN : N ≠ 0 := fun h0 => by simp [h0] at hc
  have hL := QS.RowLiftAlt.checkLaurent_sound (fun k => x k l) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk hn _ hc.2
  have hr := h l hl i j hij
  rw [coeff_C_mul, coeff_evl, coeff_tpoly] at hr
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_cons, eval_nil, mono_zero]
    at hL
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  apply mul_left_cancel₀ hN'
  have hv : val x l (lookT T i j) = eval (fun k => x k l) (lookT T i j) := rfl
  rw [← hv, ← hr] at hL
  simp only [val]
  push_cast at hL
  linear_combination hL

end

/- `Rep` matches on its table, so `whnf` of `Rep … T` evaluates `T`. It is irreducible in importing
modules. The soundness proofs unseal it locally. -/
attribute [irreducible] Rep

end QS.PressureInput
