module

public import QS.Proofs.AlgFastRowsArithmetic
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Substitution into normalized rows. Clear the inverse-curvature
powers by multiplying by (−4)⁶. Digits 0 and 1 of each input
monomial carry curvature and its reciprocal. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open HahnSeries LaurentSeries Cert RowLift ActiveClock Packed

noncomputable section

def even (m : ℕ) :=
  Nat.beq (digit m 0 % 2) 0 && Nat.beq (digit m 1 % 2) 0 && Nat.ble (digit m 1) 12

def scaled (m : ℕ) : ℤ := (-4:ℤ) ^ (6 + digit m 0 / 2 - digit m 1 / 2)

def subMono (c : Cut) (σ : ℕ → Packed) (m : ℕ) : ℕ → Packed :=
  Nat.rec (const 1) fun i r =>
    let e := digit m (i+2)
    bif Nat.beq e 0 then r else timesCut c r (power c (σ (i+2)) e)

def term (c : Cut) (σ : ℕ → Packed) (k : ℕ) (t : ℤ × ℕ) : Packed :=
  let e := (gap k t.2).toNat
  bif Nat.ble c.d e then raw []
  else
    let a := timesCut c (const (scaled t.2 * t.1)) (power c (v 0) e)
    let p := timesCut c a (subMono c σ t.2 37)
    ⟨p.terms,even t.2 && p.ok⟩

def compile (c : Cut) (σ : ℕ → Packed) (k : ℕ) (p : CPoly) : Packed :=
  List.rec (motive := fun _ => Packed) (raw []) (fun t _ r => plus (term c σ k t) r) p

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {c : Cut} {y : ℕ → F}
  {σ : ℕ → Packed} {f : ℕ → F⸨X⸩}

theorem scaled_eq {m : ℕ} {r : F⸨X⸩} (hr : r^2 = -4) (he : even m = true) :
    (scaled m : F⸨X⸩) = 4096 * r^digit m 0 * r⁻¹^digit m 1 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F⸨X⸩).injective
  simp only [even, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at he
  have hr' : (-4:F⸨X⸩) ≠ 0 := by norm_num
  have h1 : digit m 0 = 2*(digit m 0/2) := by omega
  have h2 : digit m 1 = 2*(digit m 1/2) := by omega
  have hx : r ^ digit m 0 = (-4)^ (digit m 0 / 2) := by
    conv_lhs => rw [h1,pow_mul,hr]
  have hy : r ^ digit m 1 = (-4)^ (digit m 1 / 2) := by
    conv_lhs => rw [h2,pow_mul,hr]
  unfold scaled
  rw [hx,inv_pow,hy,Int.cast_pow, Int.cast_neg,Int.cast_ofNat,
    ← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hr'),← pow_add,Nat.sub_add_cancel (by omega),pow_add]
  norm_num

structure Assignment (c : Cut) (b : Budget F) (y : ℕ → F) (σ : ℕ → Packed)
    (f : ℕ → F⸨X⸩) : Prop where
  values : Values c b y
  square : (f 0)^2 = -4
  inv : f 1 = (f 0)⁻¹
  bounded : ∀ i, Bound b c.n 0 (f i)
  reps : ∀ i, 2 ≤ i → Rep c b y (σ i) (f i)

namespace Assignment

variable (h : Assignment c b y σ f)
include h

theorem monomial (m : ℕ) : Bound b c.n 0 (mono f m) := by
  unfold mono
  suffices ∀ k, Bound b c.n 0 (∏ i ∈ Finset.range k, f i ^ digit m i) from this m
  intro k
  induction k with
  | zero => rw [Finset.range_zero,Finset.prod_empty]; exact .one
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact ih.mul₀ (by simpa only [zero_mul] using (h.bounded k).pow (digit m k))

theorem sub (m : ℕ) (hm : m < 256^39) :
    Rep c b y (subMono c σ m 37) (mono (fun i => f (i+1+1)) (m/256/256)) := by
  have hl : m / 256 / 256 < 256^37 := by omega
  rw [mono_eq_prod_lt _ hl]
  suffices ∀ k, Rep c b y (subMono c σ m k)
      (∏ i ∈ Finset.range k, f (i+1+1) ^ digit (m/256/256) i) from this 37
  intro k
  induction k with
  | zero => rw [Finset.range_zero,Finset.prod_empty]; exact Rep.one _ _ _
  | succ k ih =>
    rw [Finset.prod_range_succ,← digit_succ,← digit_succ]
    change Rep _ _ _ (bif Nat.beq (digit m (k+2)) 0 then subMono c σ m k else
      timesCut c (subMono c σ m k) (power c (σ (k+2)) (digit m (k+2)))) _
    cases he : Nat.beq (digit m (k+2)) 0 with
    | true =>
      rw [Bool.cond_true,Nat.eq_of_beq_eq_true he,pow_zero,mul_one]
      exact ih
    | false =>
      rw [Bool.cond_false]
      exact ih.mul ((h.reps _ (by omega)).pow h.values _) h.values

theorem term_rep {k : ℕ} (t : ℤ × ℕ) (hm : t.2 < 256^39) (hg : 0 ≤ gap k t.2) :
    Rep c b y (term c σ k t)
      (4096 * (mon F (gap k t.2) * ((t.1:F⸨X⸩) * mono f t.2))) := by
  unfold term
  dsimp only
  cases he : Nat.ble c.d (gap k t.2).toNat with
  | true =>
    rw [Bool.cond_true]
    rw [Nat.ble_eq] at he
    have hz := (Bound.monomial (F := F) (n := c.n) (b := b) hg).mul₀
      ((Bound.int t.1).mul₀ (h.monomial t.2))
    have h₁ : Bound b c.n c.d (4096 * (mon F (gap k t.2) * ((t.1:F⸨X⸩)*mono f t.2))) := by
      rw [mul_comm]
      exact (hz.mul₀ (by simpa using Bound.int (F := F) (n := c.n) (b := b) 4096)).weaken (by omega)
    intro _
    refine ⟨h₁.weaken (by omega),?_⟩
    rw [show val (atZ y) (raw []) = 0 from eval_nil _,sub_zero]
    exact h₁
  | false =>
    rw [Bool.cond_false]
    intro hp
    rw [Bool.and_eq_true] at hp
    have hx := ((Rep.int c b y (scaled t.2*t.1)).mul
      ((Rep.vZ h.values).pow h.values (gap k t.2).toNat) h.values).mul (h.sub t.2 hm) h.values hp.2
    have hz : mon F 1^(gap k t.2).toNat = mon F (gap k t.2) := by
      rw [← mon_pow,one_mul,Int.toNat_of_nonneg hg]
    rw [hz,Int.cast_mul,scaled_eq h.square hp.1] at hx
    rw [split f,split (fun i => f (i+1)),h.inv,← digit_succ]
    rw [hp.1,Bool.true_and]
    convert hx using 1
    ring

theorem compiled {p : CPoly} {k : ℕ} (hf : fits k p = true) :
    Rep c b y (compile c σ k p) (4096 * norm k f p) := by
  induction p with
  | nil => rw [norm,mul_zero]; exact Rep.zero _ _ _
  | cons t p ih =>
    simp only [fits,Bool.and_eq_true, Nat.blt_eq,decide_eq_true_eq] at hf
    rw [norm,mul_add]
    exact (h.term_rep t hf.1.1 hf.1.2).add (ih hf.2)

end Assignment

end

end QS.ParticularAlg.Fast.Rows.Code
