module

public import QS.Lib.ClockCurveExclusionJetRow
public import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top monomials at a curvature pole

Rescale the inputs by arbitrary integral powers of k. Optionally apply
the steep weights of ActiveClockField to those normalized inputs.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Cap

open ActiveClock MomentField Cert Slice

noncomputable section

def total (g : ℕ → ℤ) (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total g m n + (digit m n:ℤ)*g n

def bound (g : ℕ → ℤ) (d : ℤ) (a : ℤ × ℕ) :=
  Nat.blt a.2 (256^39) && decide (total g a.2 39 ≤ d)

def cut (g : ℕ → ℤ) (d : ℤ) (p : CPoly) :=
  p.filter fun a => decide (total g a.2 39 = d)

def scaled (u : Curve) (g : ℕ → ℤ) (y : ℕ → Ser) (i : ℕ) :=
  scale u (g i) (y i)

variable {u : Curve} {g : ℕ → ℤ} {w : EndPlace u} {x y : ℕ → Ser} {t : ℚ}
  {d : ℤ} {p : CPoly} {n : ℕ}

theorem scale_mono (u : Curve) (g : ℕ → ℤ) (y : ℕ → Ser) {m : ℕ} (h : m < 256^39) :
    scale u (total g m 39) (mono y m) = mono (scaled u g y) m := by
  rw [mono_short y h,mono_short _ h]
  generalize (39:ℕ) = n
  induction n with
  | zero => simp [total,scale]
  | succ i ih =>
    rw [total,Finset.prod_range_succ,Finset.prod_range_succ,Slice.product,scale_pow,ih]
    rfl

theorem lower (hk : w.o u.k < 0) {r : ℤ} (hr : r < d) {a : Ser} {s : ℚ}
    (ha : OrdGe w.o (scale u r a) s) : Higher w.o (scale u d a) s := by
  have h : ∀ j : ℕ, Higher w.o (scale u (r+1+j) a) s := by
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero,add_zero,next,mul_comm]
      simpa only [zero_add,cut] using Higher.mul_ge (w.small_inv hk) w.law ha
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc,next]
      simpa only [add_zero] using ih.mul_ge w.law (w.mem.mp (w.inv_mem hk.le))
  have hle : r+1 ≤ d := by omega
  simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr hle),add_sub_cancel] using h (d-(r+1)).toNat

theorem scaled_initial (hk : w.o u.k < 0) (ht : t ≤ 0)
    (h : ∀ i, Initial w.o (scaled u g y i) (x i) (wt i * t))
    (hb : p.all (bound g d) = true) (hn : bounded n p = true) :
    Initial w.o (scale u d (eval y p)) (eval x (cut g d p)) (n*t) := by
  induction p with
  | nil =>
    rw [eval_nil,scale,zero_mul,show cut g d [] = [] from rfl,eval_nil]
    exact .refl (OrdGe.zero _)
  | cons a p ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hb
    obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    have hd' := of_decide_eq_true hd
    change (Nat.ble (wtSum a.2 23) n && bounded n p) = true at hn
    obtain ⟨hw,hn⟩ := Bool.and_eq_true_iff.mp hn
    have hw' : (wtSum a.2 23:ℚ) ≤ n := by exact_mod_cast Nat.ble_eq.mp hw
    have hlo := mul_le_mul_of_nonpos_right hw' ht
    have hi := (Initial.refl (w.mem.mp (intCast_mem w.reg a.1))).mul w.law (initial_mono w.law h a.2)
    rw [zero_add,← scale_mono u g y hm',scale,← mul_assoc,← scale] at hi
    rw [eval_cons,scale,add_mul,← scale,← scale,cut,List.filter_cons]
    split
    · rename_i he
      have hh := of_decide_eq_true he
      rw [hh] at hi
      rw [eval_cons]
      exact Initial.add ⟨hi.bound.mono hlo,hi.err.mono hlo⟩ w.law (ih hb hn)
    · rename_i he
      have hlt : total g a.2 39 < d := hd'.lt_of_ne (fun h' => he (decide_eq_true h'))
      have ht' := lower hk hlt (hi.bound.mono hlo)
      simpa only [zero_add,cut] using (Initial.zero ht').add w.law (ih hb hn)

theorem steep (hk : w.o u.k < 0) (ht : t < 0)
    (h : ∀ i, Initial w.o (scaled u g y i) (x i) (wt i * t))
    (hb : p.all (bound g d) = true) (hn : bounded n p = true)
    (he : leading n (cut g d p) = leading n p)
    (hp : eval y p = 0) : Higher w.o (eval x (leading n p)) (n*t) := by
  have hm := scaled_initial hk ht.le (fun i => Initial.refl (h i).bound) hb hn
  have h₁ := hm.finish w.law (by rw [hp,scale,zero_mul])
  have hc : bounded n (cut g d p) = true := by
    clear he hp hm h₁ hb
    induction p with
    | nil => rfl
    | cons a p ih =>
      change (Nat.ble (wtSum a.2 23) n && bounded n p) = true at hn
      obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp hn
      rw [cut,List.filter_cons]
      split
      · exact Bool.and_eq_true_iff.mpr ⟨ha,ih hp⟩
      exact ih hp
  have h₂ := (initial_eval w.law (fun a => w.mem.mp (intCast_mem w.reg a)) ht h hc).err
  rw [he] at h₂
  simpa only [sub_sub_cancel] using h₁.sub w.law h₂

end

end QS.ClockCurve.Curve.Cap
