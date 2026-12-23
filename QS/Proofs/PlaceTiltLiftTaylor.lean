module

public import QS.Proofs.PlaceTiltLiftChart
import Mathlib.Tactic.Ring

/-! Ordinary Taylor columns, truncated by valuation. The simultaneous
tilt calculation goes beyond the three steps in the bounded chart.
We carry an arbitrary number of lower columns, with a separate final
scale selected by `choose`. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

abbrev Seq := ℕ → Formula

def tail {α : Type} (X : ℕ → α) := fun i => X (i+1)

def scalar (a : Formula) : Seq
  | 0 => a
  | _+1 => .c 0
def Z : Seq
  | 1 => .c 1
  | _ => .c 0
def plus (X Y : Seq) : Seq := fun i => J.sum (X i) (Y i)
def times (X Y : Seq) : Seq
  | 0 => J.prod (X 0) (Y 0)
  | i+1 => J.sum (J.prod (X 0) (Y (i+1))) (times (tail X) Y i)
def eul (X : Seq) : Seq := fun i => J.prod (.c i) (X i)

noncomputable section

def atC (u : ℕ → ℂ) (X : Seq) (i : ℕ) := (X i).val u

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y : F} {h : Curve F k} {a : ℕ → ℂ}
  {X Y : Seq} {m : ℕ} {r : ℚ} {d : ℂ}

def cut (z : F) (a : ℕ → ℂ) (X : Seq) : ℕ → F
  | 0 => algebraMap ℂ F (atC a X 0)
  | m+1 => cut z a X m + algebraMap ℂ F (atC a X (m+1)) * z^(m+1)

theorem cut_congr {b : ℕ → ℂ} (he : ∀ i ≤ m, atC a X i = atC b Y i) :
    cut z a X m = cut z b Y m := by
  induction m with
  | zero => rw [cut,cut,he 0 le_rfl]
  | succ m ih => rw [cut,cut,he _ le_rfl,ih (fun i hi => he i (by omega))]

theorem cut_tail (z : F) (a : ℕ → ℂ) (X : Seq) (m : ℕ) :
    cut z a X (m+1) = algebraMap ℂ F (atC a X 0) + z * cut z a (tail X) m := by
  induction m with
  | zero => simp [cut,tail,atC,mul_comm]
  | succ m ih =>
    rw [cut,ih,cut.eq_2 z a (tail X) m,pow_succ _ (m+1)]
    rw [show atC a (tail X) (m+1) = atC a X (m+1+1) from rfl]; ring

theorem cut_scalar (z : F) (a : ℕ → ℂ) (b : Formula) (m : ℕ) :
    cut z a (scalar b) m = algebraMap ℂ F (b.val a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [cut,ih]; simp [atC,scalar,val]

theorem cut_Z (z : F) (a : ℕ → ℂ) (m : ℕ) : cut z a Z (m+1) = z := by
  induction m with
  | zero => simp [cut,Z,atC,val]
  | succ m ih => rw [cut,ih]; simp [Z,atC,val]

theorem cut_plus (z : F) (a : ℕ → ℂ) (X Y : Seq) (m : ℕ) :
    cut z a (plus X Y) m = cut z a X m + cut z a Y m := by
  induction m with
  | zero => simp [cut,atC,plus,J.val_sum]
  | succ m ih =>
    rw [cut,ih,cut.eq_2 z a X m,cut.eq_2 z a Y m]
    simp only [atC,plus,J.val_sum,map_add]; ring

theorem cut_times (z : F) (a : ℕ → ℂ) (X Y : Seq) (m : ℕ) :
    cut z a (times X Y) (m+1) = algebraMap ℂ F (atC a X 0)*cut z a Y (m+1) +
      z * cut z a (times (tail X) Y) m := by
  induction m with
  | zero =>
    simp [cut,atC,times,J.val_prod,J.val_sum]; ring
  | succ m ih =>
    rw [cut,ih,cut.eq_2 z a Y (m+1),cut.eq_2 z a (times (tail X) Y) m,pow_succ _ (m+1)]
    simp only [atC,times.eq_2 X Y (m+1),J.val_prod,J.val_sum,map_add,map_mul]
    ring

theorem cut_eul (hz : E h z z = z) (a : ℕ → ℂ) (X : Seq) (m : ℕ) :
    E h z (cut z a X m) = cut z a (eul X) m := by
  have hp (i : ℕ) : E h z (z^i) = i*z^i := by
    induction i with
    | zero => simpa using E_const h z 1
    | succ i ih => rw [pow_succ,E_mul,ih,hz]; push_cast; ring
  induction m with
  | zero => simp [cut,atC,eul,J.val_prod,val,E_const]
  | succ m ih =>
    rw [cut,E_add,ih,E_mul,E_const,hp,cut.eq_2 z a (eul X) m]
    simp only [atC,eul,J.val_prod,val,map_mul]
    push_cast; ring

theorem lower (hv : IsPlace v) (sz : v z < 1) (nz : z ≠ 0)
    (hx : v (cut z a X m) < v (z^m)) : cut z a X m = 0 := by
  induction m with
  | zero =>
    rw [cut,pow_zero,map_one] at hx
    by_cases h0 : atC a X 0 = 0
    · simp [cut,h0]
    rw [hv.const_eq h0] at hx
    exact (lt_irrefl _ hx).elim
  | succ m ih =>
    rw [cut] at hx ⊢
    have hs : v (z^(m+1)) < v (z^m) := by
      rw [pow_succ,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ nz))) sz
    have hu := v.map_sub_lt (hx.trans hs) (smaller (hv.const_le (atC a X (m+1))) hs)
    rw [add_sub_cancel_right] at hu
    rw [ih hu,zero_add] at hx ⊢
    by_cases h0 : atC a X (m+1) = 0
    · simp [h0]
    rw [map_mul,hv.const_eq h0,one_mul] at hx
    exact (lt_irrefl _ hx).elim

theorem cut_lim (hv : IsPlace v) (sz : v z < 1) (a : ℕ → ℂ) (X : Seq) (m : ℕ) :
    HasLimit v (cut z a X m) (atC a X 0) := by
  induction m with
  | zero => simp [cut,HasLimit]
  | succ m ih =>
    rw [cut,HasLimit,add_sub_right_comm]
    exact v.map_add_lt ih (mul_small (hv.const_le _) (by
      rw [pow_succ,map_mul]; exact (mul_le_of_le_one_left zero_le (reg_pow sz.le _)).trans_lt sz))

theorem error_mul (hv : IsPlace v) (sz : v z < 1) (nz : z ≠ 0)
    (a : ℕ → ℂ) (X Y : Seq) (m : ℕ) :
    v (cut z a X m * cut z a Y m - cut z a (times X Y) m) < v (z^m) := by
  induction m generalizing X with
  | zero => simp [cut,times,atC,J.val_prod]
  | succ m ih =>
    have hz : v (z^(m+1)) < v (z^m) := by
      rw [pow_succ,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ nz))) sz
    have he := v.map_add_lt (ih (tail X))
      (smaller ((cut_lim hv sz a (tail X) m).reg hv)
        (smaller (hv.const_le (atC a Y (m+1))) hz))
    rw [cut_times,cut_tail z a X,cut.eq_2 z a Y m]
    rw [show z^(m+1) = z*z^m from pow_succ' z m] at *
    have hh := mul_lt_mul_of_pos_left he (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nz))
    rw [← map_mul,← map_mul] at hh
    convert hh using 2
    ring

end
end QS.PressurePlace.LiftJet.Line.Taylor
