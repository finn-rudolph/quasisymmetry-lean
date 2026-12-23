module

public import QS.Proofs.FifthResponse
public import QS.Proofs.FifthProducts
import Mathlib.Tactic.Ring

/-! A sparse projection from homogeneous polynomials of lower inputs.
At fixed total disk degree write u=1 and v=X, so the v exponent is the
ordinary polynomial index. The K and b indices are kept separate from it.
Each block is one signed product in the four lower residual formulas. -/

@[expose] public section

namespace QS.Fifth.Sparse

open Polynomial Arithmetic

noncomputable section

/-- A coefficient of a lower homogeneous shape, velocity or source. -/
structure Atom where
  i : ℕ
  p : ℤ
  e : ℕ
  fac : Factor

/-- A scalar times a product of lower homogeneous factors. -/
structure Block where
  mult : ℤ
  args : List (List Atom)

/-- One term prior to reducing b². -/
structure Raw where
  i : ℕ
  p : ℤ
  e : ℕ
  mult : ℤ
  fs : List Factor

def Atom.prepend (t : Atom) (r : Raw) : Raw :=
  ⟨t.i+r.i, t.p+r.p, t.e+r.e, r.mult, t.fac::r.fs⟩

def expand (c : ℤ) (args : List (List Atom)) : List Raw :=
  args.foldr (fun L rs => L.flatMap (fun t => rs.map (t.prepend))) [⟨0,0,0,c,[]⟩]

def raw (ts : List Block) : List Raw := ts.flatMap (fun t => expand t.mult t.args)

def column (ts : List Block) (i : ℕ) : List Raw :=
  (raw ts).filter (fun t => t.i == i)

variable (y : ℕ → ℝ) (k b : ℝ)

def Atom.value (t : Atom) : ℝ[X] :=
  monomial t.i (t.fac.atPoint y * k^t.p * b^t.e)

def factor (L : List Atom) : ℝ[X] := (L.map (Atom.value y k b)).sum

def Block.value (t : Block) : ℝ[X] :=
  C (t.mult : ℝ) * (t.args.map (factor y k b)).prod

def hom (ts : List Block) : ℝ[X] := (ts.map (Block.value y k b)).sum

def Raw.value (t : Raw) : ℝ :=
  (t.mult : ℝ) * (t.fs.map (Factor.atPoint y)).prod * k^t.p * b^t.e

def Raw.poly (t : Raw) : ℝ[X] := monomial t.i (t.value y k b)

theorem prepend_ok (hk : k ≠ 0) (t : Atom) (r : Raw) :
    (t.prepend r).poly y k b = t.value y k b * r.poly y k b := by
  simp only [Atom.prepend, Atom.value, Raw.poly, Raw.value, List.map_cons, List.prod_cons,
    monomial_mul_monomial, zpow_add₀ hk, pow_add]
  congr 1
  ring

theorem distribute (hk : k ≠ 0) (L : List Atom) (rs : List Raw) :
    ((L.flatMap (fun t => rs.map t.prepend)).map (Raw.poly y k b)).sum =
      factor y k b L * (rs.map (Raw.poly y k b)).sum := by
  induction L with
  | nil => simp [factor]
  | cons t L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    have h : ((rs.map t.prepend).map (Raw.poly y k b)).sum =
        t.value y k b * (rs.map (Raw.poly y k b)).sum := by
      clear ih
      induction rs with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons, List.sum_cons, mul_add, prepend_ok y k b hk, ih]
    rw [h]
    simp only [factor, List.map_cons, List.sum_cons, add_mul]

theorem expand_ok (hk : k ≠ 0) (t : Block) :
    ((expand t.mult t.args).map (Raw.poly y k b)).sum = t.value y k b := by
  rcases t with ⟨c,args⟩
  unfold Block.value expand
  induction args with
  | nil => simp [Raw.poly, Raw.value, monomial_zero_left]
  | cons L args ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, distribute y k b hk, ih]
    ring

theorem raw_ok (hk : k ≠ 0) (ts : List Block) :
    ((raw ts).map (Raw.poly y k b)).sum = hom y k b ts := by
  induction ts with
  | nil => simp [raw, hom]
  | cons t ts ih =>
    unfold raw hom at *
    rw [List.flatMap_cons, List.map_append, List.sum_append, expand_ok y k b hk, ih]
    simp

theorem column_ok (hk : k ≠ 0) (ts : List Block) (i : ℕ) :
    (hom y k b ts).coeff i = ((column ts i).map (Raw.value y k b)).sum := by
  rw [← raw_ok y k b hk, column]
  generalize raw ts = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    by_cases h : r.i=i <;>
      simp only [List.map_cons, List.sum_cons, coeff_add, ih, Raw.poly, coeff_monomial,
        List.filter_cons, beq_iff_eq, h, ↓reduceIte] <;> simp [h, Ne.symm]

/-- One reduced monomial at grade-relative K index j. -/
structure Hit where
  j : ℕ
  odd : Bool
  term : Piece

def Hit.pair (t : Hit) : Pair :=
  let v := monomial t.j (t.term.actual y)
  if t.odd then ⟨0,v⟩ else ⟨v,0⟩

def assemble (ts : List Hit) : Pair :=
  ts.foldr (fun t F => (t.pair y).sum F) Pair.empty

def Raw.idx (s : ℤ) (t : Raw) : ℕ := (t.p-s).toNat/2

def Raw.valid (s : ℤ) (t : Raw) : Bool :=
  (t.p == s + 2 * (t.idx s : ℤ)) && Nat.ble t.e 3

def Raw.reduce (s : ℤ) (t : Raw) : List Hit :=
  let j := t.idx s
  let e := t.e % 2 == 1
  if t.e < 2 then [⟨j,e,⟨t.mult,false,t.fs⟩⟩]
  else [⟨j,e,⟨-t.mult,false,t.fs⟩⟩, ⟨j+1,e,⟨2*t.mult,true,t.fs⟩⟩, ⟨j+2,e,⟨-t.mult,false,t.fs⟩⟩]

def hits (s : ℤ) (ts : List Raw) := ts.flatMap (Raw.reduce s)

def select (ts : List Hit) (j : ℕ) (odd : Bool) : List Piece :=
  (ts.filter (fun t => t.j == j && t.odd == odd)).map Hit.term

def readAt (F : Pair) (j : ℕ) (odd : Bool) : ℝ :=
  Pair.read (if odd then F.q else F.p) (j : ℤ)

theorem assemble_append (ts us : List Hit) :
    assemble y (ts ++ us) = (assemble y ts).sum (assemble y us) := by
  unfold assemble
  induction ts with
  | nil => simp [Pair.empty, Pair.sum]
  | cons t ts ih =>
    rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih]
    simp only [Pair.sum, add_assoc]

theorem at_sum (F G : Pair) (x : ℝ) :
    (F.sum G).atK x b = F.atK x b + G.atK x b := by
  simp only [Pair.sum, Pair.atK, eval_add]
  ring

theorem reduce_ok (hk : k ≠ 0) (hb : b^2 = 2*y 0*(k^2)-(k^2)^2-1)
    (s : ℤ) (t : Raw) (hv : t.valid s = true) :
    t.value y k b = k^s * (assemble y (t.reduce s)).atK (k^2) b := by
  rw [Raw.valid, Bool.and_eq_true, beq_iff_eq] at hv
  have he : t.e ≤ 3 := Nat.ble_eq.mp hv.2
  have hp : k^t.p = k^s * (k^2)^(t.idx s) := by
    rw [hv.1, zpow_add₀ hk, zpow_mul, zpow_natCast, zpow_ofNat]
  have h : t.e = 0 ∨ t.e = 1 ∨ t.e = 2 ∨ t.e = 3 := by omega
  rcases h with h | h | h | h <;>
    simp [Raw.value, hp, Raw.reduce, h, assemble, Hit.pair, Piece.actual, Pair.atK,
      Pair.empty, Pair.sum, eval_monomial, pow_succ, hb] <;> ring

theorem hits_ok (hk : k ≠ 0) (hb : b^2 = 2*y 0*(k^2)-(k^2)^2-1)
    (s : ℤ) (ts : List Raw) (hv : ts.all (Raw.valid s) = true) :
    (ts.map (Raw.value y k b)).sum = k^s * (assemble y (hits s ts)).atK (k^2) b := by
  induction ts with
  | nil => simp [hits, assemble, Pair.empty, Pair.atK]
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    unfold hits at *
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, assemble_append, at_sum, mul_add,
      ih hv.2, reduce_ok y k b hk hb s t hv.1]

theorem select_ok (ts : List Hit) (j : ℕ) (odd : Bool) :
    readAt (assemble y ts) j odd = ((select ts j odd).map (Piece.actual y)).sum := by
  unfold assemble select readAt
  induction ts with
  | nil => cases odd <;> simp [Pair.empty, Pair.read]
  | cons t ts ih =>
    rcases t with ⟨k,e,v⟩
    by_cases h : k=j <;> cases odd <;> cases e <;>
      simp [Pair.sum, Hit.pair, Pair.read, coeff_monomial, h, Ne.symm] at ih ⊢ <;>
      rw [ih]

theorem realize (hk : k ≠ 0) (hb : b^2 = 2*y 0*(k^2)-(k^2)^2-1)
    (g : List Block) (s : ℤ) (i : ℕ) (hv : (column g i).all (Raw.valid s) = true) :
    (hom y k b g).coeff i = k^s * (assemble y (hits s (column g i))).atK (k^2) b :=
  (column_ok y k b hk g i).trans (hits_ok y k b hk hb s _ hv)

end

end QS.Fifth.Sparse
