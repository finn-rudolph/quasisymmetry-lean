module

public import QS.Lib.QuarticRigidityNear
public import QS.Lib.CertUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weight certificates on the constant-k jet chart. The positive
number p is the unit of weight. The T derivatives have weights z+j
with a common possible improvement ε. For bounded T take z=0 and
ε>0 from the power rule at weight zero. -/

@[expose] public section

namespace QS.Quartic.Pole.Place

open Cert

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {D : K → K} {I x T : K} {v : Place D I x T}
  {a : ℕ → K} {z n : ℕ} {p ε : ℚ} {P : CPoly}

def cost (z m : ℕ) : ℕ :=
  digit m 4 * z + digit m 5 * (z+1) + digit m 6 + digit m 7 * (z+2) +
  digit m 8 * (z+3) + digit m 9 * (z+4) + digit m 10 * (z+5) + digit m 11 * (z+6)

def count (m : ℕ) : ℕ :=
  digit m 5 + digit m 7 + digit m 8 + digit m 9 + digit m 10 + digit m 11

def small (z n : ℕ) (P : CPoly) : Bool :=
  P.all fun t => decide (cost z t.2 < n ∨ (z = 0 ∧ cost z t.2 = n ∧ 0 < count t.2))

def limited (z n : ℕ) (P : CPoly) : Bool :=
  P.all fun t => decide (cost z t.2 ≤ n)

structure Weights (v : Place D I x T) (a : ℕ → K) (z : ℕ) (p ε : ℚ) : Prop where
  pos : 0 < p
  nonneg : 0 ≤ ε
  strict : z = 0 → 0 < ε
  constants : ∀ i, i < 4 ∨ 12 ≤ i → v.Bound (a i) 0
  t : v.Bound (a 4) (z*p)
  u : v.Bound (a 5) (((z:ℚ)+1)*p-ε)
  x : v.Bound (a 6) p
  d : ∀ j : ℕ, j ≤ 4 → v.Bound (a (7+j)) (((z:ℚ)+2+j)*p-ε)

theorem int_bound (v : Place D I x T) (i : ℤ) : v.Bound (i:K) 0 := by
  simpa only [Rat.cast_intCast] using v.rat (i:ℚ)

theorem Weights.tail (h : v.Weights a z p ε) (m l : ℕ) :
    v.Bound (∏ i ∈ Finset.range l, a (12+i) ^ digit m (12+i)) 0 := by
  induction l with
  | zero => simpa using v.int_bound 1
  | succ l ih =>
    rw [Finset.prod_range_succ]
    simpa only [mul_zero, add_zero] using
      ih.mul ((h.constants (12+l) (Or.inr (by omega))).pow (digit m (12+l)))

theorem Weights.monomial (h : v.Weights a z p ε) (m : ℕ) :
    v.Bound (mono a m) ((cost z m : ℚ)*p - (count m : ℚ)*ε) := by
  rw [mono_eq_prod a (show m ≤ 12+m by omega), Finset.prod_range_add]
  have ha := (h.constants 0 (Or.inl (by decide))).pow (digit m 0)
  have hb := ha.mul ((h.constants 1 (Or.inl (by decide))).pow (digit m 1))
  have hc := hb.mul ((h.constants 2 (Or.inl (by decide))).pow (digit m 2))
  have hd := hc.mul ((h.constants 3 (Or.inl (by decide))).pow (digit m 3))
  have he := hd.mul (h.t.pow (digit m 4))
  have hf := he.mul (h.u.pow (digit m 5))
  have hg := hf.mul (h.x.pow (digit m 6))
  have hh := hg.mul ((h.d 0 (by decide)).pow (digit m 7))
  have hi := hh.mul ((h.d 1 (by decide)).pow (digit m 8))
  have hj := hi.mul ((h.d 2 (by decide)).pow (digit m 9))
  have hk := hj.mul ((h.d 3 (by decide)).pow (digit m 10))
  have hl := hk.mul ((h.d 4 (by decide)).pow (digit m 11))
  have hm := hl.mul (h.tail m m)
  have hp : ∏ i ∈ Finset.range 12, a i ^ digit m i =
      a 0 ^ digit m 0 * a 1 ^ digit m 1 * a 2 ^ digit m 2 * a 3 ^ digit m 3 *
      a 4 ^ digit m 4 * a 5 ^ digit m 5 * a 6 ^ digit m 6 * a 7 ^ digit m 7 *
      a 8 ^ digit m 8 * a 9 ^ digit m 9 * a 10 ^ digit m 10 * a 11 ^ digit m 11 := by
    repeat rw [Finset.prod_range_succ]
    simp
  rw [hp]
  convert hm using 1
  unfold cost count
  push_cast
  ring

theorem Weights.upper (h : v.Weights a z p ε) (hl : limited z n P = true) :
    v.Bound (Cert.eval a P) ((n:ℚ)*p) := by
  induction P with
  | nil => rw [eval_nil]; exact Bound.zero _ _
  | cons t P ih =>
    simp only [limited, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [eval_cons]
    refine Bound.add (((v.int_bound t.1).mul (h.monomial t.2)).mono ?_) (ih hl.2)
    have hs : (cost z t.2 : ℚ) ≤ n := by exact_mod_cast hl.1
    linarith [mul_le_mul_of_nonneg_right hs h.pos.le,
      mul_nonneg (Nat.cast_nonneg (α := ℚ) (count t.2)) h.nonneg]

theorem Weights.lower (h : v.Weights a z p ε) (hl : small z n P = true) :
    v.Lower (Cert.eval a P) ((n:ℚ)*p) := by
  induction P with
  | nil => rw [eval_nil]; exact Lower.zero _ _
  | cons t P ih =>
    simp only [small, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [eval_cons]
    refine Lower.add (((v.int_bound t.1).mul (h.monomial t.2)).lt ?_) (ih hl.2)
    rcases hl.1 with he | ⟨hz,he,hc⟩
    · have hs : (cost z t.2 : ℚ) < n := by exact_mod_cast he
      linarith [mul_lt_mul_of_pos_right hs h.pos,
        mul_nonneg (Nat.cast_nonneg (α := ℚ) (count t.2)) h.nonneg]
    · have hs : (0:ℚ) < count t.2 := by exact_mod_cast hc
      rw [he]
      linarith [mul_pos hs (h.strict hz)]

end

end QS.Quartic.Pole.Place
