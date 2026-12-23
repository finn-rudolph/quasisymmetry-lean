module

public import QS.Proofs.AlgFastRowsTransfer
public import QS.Lib.ActiveClockFieldPacked
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Packed polynomials for the two short series tests. Digit zero
counts powers of z. The next two digits can carry the spin slots,
at cost three each in the highest-part test. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open HahnSeries LaurentSeries Cert ActiveClock

noncomputable section

structure Cut where
  n : ℕ
  d : ℕ
  fee : ℕ

def high : Cut := ⟨14,3,3⟩
def low : Cut := ⟨4,5,0⟩

def charge (c : Cut) (m : ℕ) := c.fee * (digit m 1 + digit m 2)

def skip (c : Cut) (d m : ℕ) :=
  Nat.blt c.n (digit m 0) || Nat.ble (d + charge c m) (digit m 0)

def trim (c : Cut) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ q => bif skip c c.d t.2 then q else t :: q) p

def test (c : Cut) (d : ℕ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ q => skip c d t.2 && q) p

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {c : Cut} {y : ℕ → F}

def atZ (y : ℕ → F) (j : ℕ) : F⸨X⸩ :=
  single (if j = 0 then (1:ℤ) else 0) (y j)

structure Values (c : Cut) (b : Budget F) (y : ℕ → F) : Prop where
  one : y 0 = 1
  first : Level b c.fee (y 1)
  second : Level b c.fee (y 2)
  rest : ∀ i, 3 ≤ i → Level b 0 (y i)

theorem split {K : Type} [CommMonoid K] (y : ℕ → K) (m : ℕ) :
    mono y m = mono (fun i => y (i+1)) (m/256) * (y 0)^digit m 0 := by
  rw [mono_eq_prod y (le_refl m).step,Finset.prod_range_succ',
    mono_eq_prod (fun i => y (i+1)) (Nat.div_le_self m 256)]
  simp only [digit_succ]

omit [Algebra ℂ F] in
theorem mono_zero_single (y : ℕ → F) (m : ℕ) :
    mono (fun i => (single (0:ℤ) (y i) : F⸨X⸩)) m = single 0 (mono y m) := by
  unfold mono
  suffices ∀ k, (∏ i ∈ Finset.range k, single (0:ℤ) (y i) ^ digit m i) =
      single 0 (∏ i ∈ Finset.range k, y i ^ digit m i) from this m
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih,single_pow,smul_zero,
      single_mul_single,add_zero]

omit [Algebra ℂ F] in
theorem mono_atZ (y : ℕ → F) (m : ℕ) :
    mono (atZ y) m = single (digit m 0 : ℤ) (mono y m) := by
  rw [split,split y,show (fun i => atZ y (i+1)) =
    (fun i => single (0:ℤ) (y (i+1))) from funext fun _ => rfl,
    mono_zero_single,atZ,single_pow,single_mul_single]
  simp

theorem int_single (k : ℤ) :
    (k:F⸨X⸩) = single 0 (k:F) := by
  simpa only [map_intCast] using constant_map (F := F) (k:ℂ)

theorem term_atZ (y : ℕ → F) (t : ℤ × ℕ) :
    (t.1:F⸨X⸩)*mono (atZ y) t.2 = single (digit t.2 0:ℤ) ((t.1:F)*mono y t.2) := by
  rw [mono_atZ,int_single,single_mul_single,zero_add]

private theorem lev_pow {x : F} {i : ℤ} (h : Level b i x) (j : ℕ) :
    Level b (i*j) (x^j) := by
  induction j with
  | zero => simpa using Level.scalar b 1
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

namespace Values

variable (h : Values c b y)
include h

theorem mono_level (m : ℕ) : Level b (charge c m) (mono y m) := by
  have ht : Level b 0 (mono (fun i => y (i+1+1+1)) (m/256/256/256)) := by
    unfold mono
    generalize m / 256 / 256 / 256 = k
    suffices ∀ l, Level b 0 (∏ i ∈ Finset.range l, y (i+1+1+1) ^ digit k i) from this k
    intro l
    induction l with
    | zero => simpa using Level.scalar b 1
    | succ l ih =>
      rw [Finset.prod_range_succ]
      simpa only [zero_mul,zero_add] using ih.mul (lev_pow (h.rest (l+1+1+1) (by omega)) (digit k l))
  rw [split,h.one,one_pow,mul_one,split,split]
  have hs := (ht.mul (lev_pow h.second (digit m 2))).mul (lev_pow h.first (digit m 1))
  rw [digit_succ m 1,digit_succ (m/256) 0,digit_succ m 0] at hs
  convert hs using 1
  simp only [charge,Nat.cast_mul,Nat.cast_add,digit_succ m 1,digit_succ (m/256) 0,digit_succ m 0]
  ring

theorem dropped {d : ℕ} {t : ℤ × ℕ} (hs : skip c d t.2 = true) :
    Bound b c.n d ((t.1:F⸨X⸩)*mono (atZ y) t.2) := by
  rw [term_atZ]
  simp only [skip,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at hs
  rcases hs with hs | hs
  · constructor
    · intro i hi
      rw [coeff_single_of_ne (by omega : i ≠ (digit t.2 0:ℤ))]
    · intro i hi
      rw [coeff_single_of_ne (by omega : i ≠ (digit t.2 0:ℤ))]
      exact .zero _ _
  · exact Bound.single (by omega) (((h.mono_level t.2).times_int _).mono (by omega))

theorem tested {d : ℕ} {p : CPoly} (hp : test c d p = true) :
    Bound b c.n d (Cert.eval (atZ y) p) := by
  induction p with
  | nil => rw [eval_nil]; exact .zero
  | cons t p ih =>
    simp only [test,Bool.and_eq_true] at hp
    rw [eval_cons]
    exact (h.dropped hp.1).add (ih hp.2)

theorem trimmed (p : CPoly) :
    Bound b c.n c.d (Cert.eval (atZ y) p - Cert.eval (atZ y) (trim c p)) := by
  induction p with
  | nil => rw [show trim c [] = [] from rfl,sub_self]; exact .zero
  | cons t p ih =>
    rw [show trim c (t::p) = (bif skip c c.d t.2 then trim c p else t::trim c p) from rfl,
      eval_cons]
    cases hs : skip c c.d t.2 with
    | true =>
      rw [Bool.cond_true,add_sub_assoc]
      exact (h.dropped hs).add ih
    | false =>
      rw [Bool.cond_false,eval_cons,add_sub_add_left_eq_sub]
      exact ih

end Values

end

end QS.ParticularAlg.Fast.Rows.Code
