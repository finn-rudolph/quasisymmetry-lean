module

public import QS.Lib.ClockEndBalanceRatesOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the normalized inputs as series in the highest layer of a row.
One can then assign positive orders to a few differences without
computing expansions of the other bounded inputs. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Remainder

open ActiveClock Cert Cap Slice MomentField

noncomputable section

def guard (g : ℕ → ℤ) (d : ℤ) (a : ℤ × ℕ) :=
  Nat.blt a.2 (256^39) && decide (total g a.2 39 = d ∨ total g a.2 39 ≤ d-2)

def high (m : ℕ) (b : ℕ → ℤ) (a : ℤ × ℕ) :=
  Nat.blt a.2 (256^m) && decide (2 ≤ total b a.2 m)

variable {u : Curve} {w : EndPlace u} {X y : ℕ → Ser} {g b : ℕ → ℤ}
  {d : ℤ} {m : ℕ} {p : CPoly} {t : ℚ}

theorem mono_range (X : ℕ → Ser) {j m : ℕ} (hm : j < 256^m) :
    mono X j = ∏ i ∈ Finset.range m, X i ^ digit j i := by
  rw [mono_eq_prod X (le_max_right m j)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_left _ _))
  intro i _ hi
  have hi' : m ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  have hh : j < 256^i := hm.trans_le (Nat.pow_le_pow_right (by decide) hi')
  simp only [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]

theorem mono_high {j : ℕ} (hm : j < 256^m) (h : ∀ i < m, OrdGe w.o (X i) (b i*t)) :
    OrdGe w.o (mono X j) (total b j m*t) := by
  rw [mono_range X hm]
  clear hm
  induction m with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty,total,Int.cast_zero,zero_mul]
    exact OrdGe.of_eq w.law.one
  | succ i ih =>
    rw [Finset.prod_range_succ]
    convert w.law.ge_mul (ih fun j hj => h j (by omega)) (w.law.ge_pow (h i (by omega))
      (digit j i)) using 1
    rw [total]
    push_cast
    ring

theorem eval_high (ht : 0 ≤ t) (h : ∀ i < m, OrdGe w.o (X i) (b i*t))
    (hp : p.all (high m b) = true) : OrdGe w.o (eval X p) (2*t) := by
  induction p with
  | nil => rw [eval_nil]; exact OrdGe.zero _
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨hm,hb⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : a.2 < 256^m := by simpa only [Nat.blt_eq] using hm
    have hb' : (2:ℚ) ≤ total b a.2 m := by exact_mod_cast of_decide_eq_true hb
    have hv := w.law.ge_mul (w.mem.mp (intCast_mem w.reg a.1)) (mono_high hm' h)
    rw [zero_add] at hv
    rw [eval_cons]
    exact w.law.ge_add (hv.mono (mul_le_mul_of_nonneg_right hb' ht)) (ih hp)

theorem down {s : ℤ} {x : Ser} (hk : w.o u.k < 0) (hh : s ≤ d-2)
    (hx : scale u s x ∈ w.reg) :
    OrdGe w.o (scale u d x) (-2*w.o u.k) := by
  have he : ∀ n : ℕ, OrdGe w.o (scale u (s+2+n) x) (-2*w.o u.k) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero,show s+2 = s+1+1 by ring,next,next]
      have hv : OrdGe w.o u.k⁻¹ (-w.o u.k) := OrdGe.of_eq (w.law.inv u.nk)
      convert w.law.ge_mul (w.law.ge_mul (w.mem.mp hx) hv) hv using 1
      ring
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,next]
      simpa only [add_zero] using w.law.ge_mul ih (w.mem.mp (w.inv_mem hk.le))
  simpa only [Int.toNat_of_nonneg (show 0 ≤ d-(s+2) by omega),add_sub_cancel]
    using he (d-(s+2)).toNat

structure Inputs (w : EndPlace u) (g : ℕ → ℤ) (X y : ℕ → Ser) : Prop where
  hk : w.o u.k < 0
  slot : ∀ i < 39, X i = scaled u g y i
  reg : ∀ i < 39, X i ∈ w.reg

namespace Inputs

variable (h : Inputs w g X y)
include h

theorem top (hl : p.all (guard g d) = true) :
    OrdGe w.o (eval X (cut g d p) - scale u d (eval y p)) (-2*w.o u.k) := by
  induction p with
  | nil =>
    rw [show cut g d [] = [] from rfl,eval_nil,eval_nil,scale,zero_mul,sub_zero]
    exact OrdGe.zero _
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    have hv : scale u (total g a.2 39) ((a.1:Ser)*mono y a.2) = (a.1:Ser)*mono X a.2 := by
      rw [scale,mul_assoc,← scale,scale_mono u g y hm',Slice.mono_short _ hm',Slice.mono_short X hm']
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [h.slot i (Finset.mem_range.mp hi)]
    rw [eval_cons,scale,add_mul,← scale,← scale,cut,List.filter_cons]
    by_cases he : total g a.2 39 = d
    · rw [if_pos (decide_eq_true he),eval_cons,← he, hv,add_sub_add_left_eq_sub]
      rw [he]
      exact ih hp
    rw [if_neg (by simpa using he)]
    have hx : scale u (total g a.2 39) ((a.1:Ser)*mono y a.2) ∈ w.reg := by
      rw [hv,Slice.mono_short X hm']
      exact w.reg.mul_mem (intCast_mem _ _) (w.reg.prod_mem (fun i hi =>
        w.reg.pow_mem (h.reg i (Finset.mem_range.mp hi)) _))
    rw [add_comm,← sub_sub]
    exact w.law.ge_sub (ih hp) (down h.hk ((of_decide_eq_true hd).resolve_left he) hx)

end Inputs

def residue (g : ℕ → ℤ) (d : ℤ) (p : CPoly) (rs : List Packed.Rule) (f : Form) :=
  let q := Packed.raw (cut g d p)
  (Packed.times (Packed.const 288) (q.plus (Slice.Lift.asPacked f).neg)).rewriteAll rs

def check (g : ℕ → ℤ) (d : ℤ) (p : CPoly) (rs : List Packed.Rule) (f : Form)
    (m : ℕ) (b : ℕ → ℤ) :=
  let q := residue g d p rs f
  p.all (guard g d) && q.ok && q.terms.all (high m b)

theorem Inputs.checked {rs : List Packed.Rule} {f : Form} (h : Inputs w g X y)
    (ht : 0 ≤ t) (hk : t ≤ -w.o u.k) (hb : ∀ i < m, OrdGe w.o (X i) (b i*t))
    (hr : ∀ r ∈ rs, Packed.Rule.Holds r X)
    (hc : check g d p rs f m b = true) (he : eval y p = 0) :
    OrdGe w.o (f.val X) (2*t) := by
  obtain ⟨hc,hq⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hl,ho⟩ := Bool.and_eq_true_iff.mp hc
  have hh := h.top hl
  rw [he,scale,zero_mul,sub_zero] at hh
  have hv := eval_high ht hb hq
  have h₁ : Packed.Gives X (Packed.raw (cut g d p)) (eval X (cut g d p)) := fun _ => rfl
  have h₂ : Packed.Gives X (Slice.Lift.asPacked f) (f.val X) := Form.eval_code X f
  have h₃ := (((Packed.num X 288).mul (h₁.add h₂.neg)).rewriteAll hr) ho
  change OrdGe _ (Packed.val X (residue g d p rs f)) _ at hv
  unfold residue at hv
  rw [h₃,← sub_eq_add_neg,← map_intCast c] at hv
  have hn : c ((288:ℤ):ℂ) ≠ 0 := (map_ne_zero c).mpr (by norm_num)
  have hs := w.law.ge_sub (hh.mono (show 2*t ≤ -2*w.o u.k by linarith)) (w.cancel hn (w.ord_c hn) hv)
  rwa [sub_sub_cancel] at hs

end

end QS.ClockCurve.Curve.Remainder
