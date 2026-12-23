module

public import QS.Lib.ClockRationalProjectionWindow
import Mathlib.Tactic.Ring

/-! Scale a term by y^a U^b n^c before multiplying the three
known nonzero factors into its numerator. Only n^4 is needed. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open Polynomial Cert ActiveClock Packed

noncomputable section

structure Context where
  x : ℕ → ℂ
  y : Rat
  n : Rat
  U : Packed
  F : Packed
  ny : y ≠ 0
  nn : n ≠ 0
  nu : val (point x y) U ≠ 0
  uok : U.ok = true
  fourth : Gives (point x y) F (n^4)

structure Piece where
  a : ℤ
  b : ℤ
  c : ℤ
  p : Packed

def product (k : ℕ) (p q : Packed) := clip k (times p q)
def power (k : ℕ) (p : Packed) : ℕ → Packed
  | 0 => const 1
  | 1 => clip k p
  | i+2 => product k (power k p (i+1)) p

def Piece.mul (k : ℕ) (l r : Piece) : Piece :=
  ⟨l.a+r.a,l.b+r.b,l.c+r.c,product k l.p r.p⟩

def Piece.num (a : ℤ) : Piece := ⟨0,0,0,const a⟩

def Piece.raise (k : ℕ) (l : Piece) : ℕ → Piece
  | 0 => Piece.num 1
  | 1 => l
  | i+2 => (l.raise k (i+1)).mul k l

def mon (k : ℕ) (data : ℕ → Piece) (m : ℕ) : ℕ → Piece
  | 0 => Piece.num 1
  | i+1 =>
    if Nat.beq (ex m i) 0 then mon k data m i
    else (mon k data m i).mul k ((data i).raise k (ex m i))

def clearTerm (k : ℕ) (U F : Packed) (l : Piece) : Packed :=
  let t := product k (power k (v 0) l.a.toNat) l.p
  let r := product k t (power k U l.b.toNat)
  let s := product k r (power k F (l.c.toNat / 4))
  ⟨s.terms, s.ok && decide (0 ≤ l.a ∧ 0 ≤ l.b ∧ 0 ≤ l.c ∧ l.c % 4 = 0)⟩

def scaled (k : ℕ) (U F : Packed) (data : ℕ → Piece) (bias : Piece)
    (t : ℤ × ℕ) : Packed :=
  clearTerm k U F ((bias.mul k (Piece.num t.1)).mul k (mon k data t.2 38))

def pull (k : ℕ) (U F : Packed) (data : ℕ → Piece) (bias : Piece)
    (p : CPoly) : Packed :=
  collect (p.map (scaled k U F data bias))

variable {k : ℕ} {w : Context} {x : ℕ → ℂ} {y : Rat}
  {p q : Packed} {a b : Rat} {l r : Piece}

theorem Approx.product (hp : Approx x y k p a) (hq : Approx x y k q b) :
    Approx x y k (product k p q) (a*b) := (hp.mul hq).trim

theorem Approx.power (hp : Approx x y k p a) (i : ℕ) :
    Approx x y k (power k p i) (a^i) := by
  induction i with
  | zero =>
    rw [Projection.power,pow_zero]
    exact exact_window (by simpa only [Int.cast_one] using num (point x y) 1)
  | succ i ih =>
    cases i with
    | zero => rw [Projection.power,pow_one]; exact hp.trim
    | succ i => rw [Projection.power,pow_succ]; exact ih.product hp

def Piece.factor (l : Piece) (w : Context) :=
  w.y ^ l.a * val (point w.x w.y) w.U ^ l.b * w.n ^ l.c

def Fits (w : Context) (k : ℕ) (l : Piece) (a : Rat) :=
  Approx w.x w.y k l.p (a/l.factor w)

theorem Piece.factor_ne (l : Piece) (w : Context) : l.factor w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ w.ny) (zpow_ne_zero _ w.nu)) (zpow_ne_zero _ w.nn)

theorem Fits.of_gives (h : Gives (point w.x w.y) l.p b) (he : a = b*l.factor w) :
    Fits w k l a := by
  rw [Fits,he,mul_div_cancel_right₀ _ (l.factor_ne w)]
  exact exact_window h

theorem Fits.mul (h : Fits w k l a) (g : Fits w k r b) :
    Fits w k (l.mul k r) (a*b) := by
  have he : (l.mul k r).factor w = l.factor w*r.factor w := by
    simp only [Piece.factor,Piece.mul,zpow_add₀ w.ny,zpow_add₀ w.nu,zpow_add₀ w.nn]
    ring
  rw [Fits,he,← div_mul_div_comm]
  exact Approx.product h g

theorem fits_num (w : Context) (k : ℕ) (c : ℤ) : Fits w k (Piece.num c) c :=
  Fits.of_gives (num _ c) (by simp [Piece.factor,Piece.num])

theorem Fits.raise (h : Fits w k l a) (i : ℕ) : Fits w k (l.raise k i) (a^i) := by
  induction i with
  | zero =>
    rw [Piece.raise,pow_zero]
    simpa only [Int.cast_one] using fits_num w k 1
  | succ i ih =>
    cases i with
    | zero => rw [Piece.raise,pow_one]; exact h
    | succ i => rw [Piece.raise,pow_succ]; exact ih.mul h

theorem Fits.clear (h : Fits w k l a) : Approx w.x w.y k (clearTerm k w.U w.F l) a := by
  intro ho
  have hc := of_decide_eq_true (Bool.and_eq_true_iff.mp ho).2
  obtain ⟨ha,hb,hc,hd⟩ := hc
  have h₀ : Approx w.x w.y k (v 0) w.y := exact_window (var _ 0)
  have hu : Approx w.x w.y k w.U (val (point w.x w.y) w.U) := exact_window (fun _ => rfl)
  have hf : Approx w.x w.y k w.F (w.n^4) := exact_window w.fourth
  have H := (((h₀.power l.a.toNat).product h).product
    (hu.power l.b.toNat)).product (hf.power (l.c.toNat/4))
  have he : w.y ^ l.a.toNat * (a / l.factor w) *
      val (point w.x w.y) w.U ^ l.b.toNat * (w.n ^ 4) ^ (l.c.toNat / 4) = a := by
    rw [← pow_mul,show 4*(l.c.toNat/4) = l.c.toNat by omega,← zpow_natCast,
      ← zpow_natCast,← zpow_natCast,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc]
    calc
      _ = a/l.factor w*l.factor w := by unfold Piece.factor; ring
      _ = a := div_mul_cancel₀ _ (l.factor_ne w)
  rw [he] at H
  exact H (Bool.and_eq_true_iff.mp ho).1

theorem fits_mon {data : ℕ → Piece} {z : ℕ → Rat} (h : ∀ i, Fits w k (data i) (z i))
    (m i : ℕ) : Fits w k (mon k data m i)
      (∏ j ∈ Finset.range i, z j ^ ex m j) := by
  induction i with
  | zero =>
    rw [mon,Finset.prod_range_zero]
    simpa only [Int.cast_one] using fits_num w k 1
  | succ i ih =>
    rw [mon,Finset.prod_range_succ]
    split
    next hi => rw [Nat.eq_of_beq_eq_true hi,pow_zero,mul_one]; exact ih
    · exact ih.mul ((h i).raise _)

/-- Scale the entries before collecting, so no numerical evaluation is used. -/
theorem approx_collect {ps : CPoly} {P : ℤ × ℕ → Packed} {f : ℤ × ℕ → Rat}
    (h : ∀ t, Approx x y k (P t) (f t)) :
    Approx x y k (collect (ps.map P)) (ps.map f).sum := by
  induction ps with
  | nil => exact exact_window (by intro _; rfl)
  | cons t l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons]
    intro ho
    have hc : ((P t).ok && (collect (l.map P)).ok) = true := ho
    have H := ((h t).add ih) hc
    obtain ⟨u,hu⟩ := H
    refine ⟨u,?_⟩
    rw [collect_val ho,List.map_cons,List.sum_cons,← collect_val
      ((Bool.and_eq_true_iff.mp hc).2)]
    simpa only [val,Packed.plus,eval_addP] using hu

theorem pull_zero {data : ℕ → Piece} {z : ℕ → Rat} {s : CPoly}
    (h : ∀ i, Fits w k (data i) (z i)) (hb : Fits w k l a)
    (hz : row z s = 0) : Approx w.x w.y k (pull k w.U w.F data l s) 0 := by
  have H (t : ℤ × ℕ) :
      Approx w.x w.y k (scaled k w.U w.F data l t) (a * ((t.1 : Rat) * term z t.2)) := by
    rw [← mul_assoc]
    exact ((hb.mul (fits_num w k _)).mul (fits_mon h _ 38)).clear
  have he : (s.map (fun t => a * ((t.1 : Rat) * term z t.2))).sum = a * row z s := by
    clear hz
    unfold row
    induction s with
    | nil => simp
    | cons t l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  rw [← he.trans (show a * row z s = 0 by rw [hz,mul_zero])]
  exact approx_collect H

end
end QS.ClockCurve.Rational.Projection
