module

public import QS.Proofs.FifthSparse
import Mathlib.Tactic.Ring

/-! The sparse computation can start directly at four homogeneous formulas
in u=1, v=X. It supplies all three expansion bounds, including for columns
whose coefficients are never queried in the final projections. -/

@[expose] public section

namespace QS.Fifth.Sparse

open Pressure Conic Arithmetic

noncomputable section

/-- The four signed sums E,G,J and six times C. -/
structure Forms where
  E : List Block
  G : List Block
  J : List Block
  C : List Block

def entries (ts : List Block) (s : ℤ) (i : ℕ) : List Hit :=
  hits (sh s i) (column ts i)

def arr (y : ℕ → ℝ) (ts : List Block) (s : ℤ) : Arr :=
  fun i => assemble y (entries ts s i)

def grade (ts : List Block) (s : ℤ) (i : ℕ) : Prop :=
  (column ts i).all (Raw.valid (sh s i)) = true

namespace Forms

variable (g : Forms) (y : ℕ → ℝ) (d : PressureData) (S : Set ℝ) (ω : ℝ) (P : Triple)

def forces : Forces where
  E := arr y g.E (-16)
  G := arr y g.G (-18)
  J := arr y g.J (-16)
  C i := (arr y g.C (-18) i).scale (1/6)

structure Graded : Prop where
  E : ∀ i ≤ 5, grade g.E (-16) i
  G : ∀ i ≤ 5, grade g.G (-18) i
  J : ∀ i < 5, grade g.J (-16) i
  C : ∀ i < 5, grade g.C (-18) i

def atL (ts : List Block) (i : ℕ) (l : ℝ) : ℝ :=
  (hom y (d.k l) (-η d ω l) ts).coeff i

/-- Just the four homogeneous product identities at the given lower shape. -/
structure Correct : Prop where
  E : ∀ i ≤ 5, ∀ l ∈ S, five (Pressure.euler d P) i l = atL y d ω g.E i l
  G : ∀ i ≤ 5, ∀ l ∈ S, five (longResidual d P) i l = atL y d ω g.G i l
  J : ∀ i < 5, ∀ l ∈ S, four (jacResidual d P) i l = atL y d ω g.J i l
  C : ∀ i < 5, ∀ l ∈ S, 6 * Pressure.column d P 5 i l = atL y d ω g.C i l

variable {g y d S ω P} {A : ℝ}

theorem arr_rep (hr : d.RegularOn S) (ho : Orbit d S A ω) (hy : y 0 = A)
    {ts : List Block} {s : ℤ} {i : ℕ} (h : grade ts s i) :
    Rep d S ω (sh s i) (atL y d ω ts i) (arr y ts s i) := by
  intro l hl
  have hb : (-η d ω l)^2 = 2*y 0*(d.k l^2)-(d.k l^2)^2-1 := by
    rw [neg_sq, hy]
    exact ho.sq hl
  exact realize y (d.k l) (-η d ω l) (hr.positive l hl).ne' hb ts (sh s i) i h

theorem Correct.rep (h : g.Correct y d S ω P) (hg : g.Graded)
    (hr : d.RegularOn S) (ho : Orbit d S A ω) (hy : y 0 = A) :
    Represents d S ω P (g.forces y) := by
  constructor
  · intro i hi
    exact (arr_rep hr ho hy (hg.E i hi)).congr (h.E i hi)
  · intro i hi
    exact (arr_rep hr ho hy (hg.G i hi)).congr (h.G i hi)
  · intro i hi
    exact (arr_rep hr ho hy (hg.J i hi)).congr (h.J i hi)
  · intro i hi
    refine ((arr_rep hr ho hy (hg.C i hi)).scale (1/6)).congr ?_
    intro l hl
    rw [← h.C i hi l hl]
    ring

end Forms

/-- The selected products are computed directly from the homogeneous
inputs. In a terminal column, account for the division by six here. -/
theorem read_slot (y : ℕ → ℝ) (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1)
    (D : ℕ) (ts : List Hit) (j : ℕ) (odd : Bool) (p : Cert.CPoly)
    (h : checkSlot D 1 (select ts j odd) p = true) :
    Cert.eval y p = (D : ℝ) * readAt (assemble y ts) j odd := by
  refine slot_ok y h01 h23 D 1 _ p h (by decide) _ ?_
  rw [select_ok, Nat.cast_one, one_mul]
  rfl

theorem read_terminal (y : ℕ → ℝ) (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1)
    (D : ℕ) (ts : List Hit) (j : ℕ) (odd : Bool) (p : Cert.CPoly)
    (h : checkSlot D 6 (select ts j odd) p = true) :
    Cert.eval y p = (D : ℝ) * readAt ((assemble y ts).scale (1/6)) j odd := by
  refine slot_ok y h01 h23 D 6 _ p h (by decide) _ ?_
  unfold sourceSum
  rw [← select_ok]
  cases odd <;> simp only [readAt, Bool.false_eq_true, ↓reduceIte, Pair.scale, Pair.read_const,
    Nat.cast_ofNat] <;> ring

end

end QS.Fifth.Sparse
