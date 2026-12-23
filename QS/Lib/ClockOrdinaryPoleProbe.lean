module

public import QS.Lib.ClockOrdinaryPoleArithmetic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A common jet calculation for two tests. At a first fractional
order use two entries, with the integer polynomial discarded in the
second entry. At integral orders use ordinary convolution. The operator
δ = D/P is diagonal in either test. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series

abbrev Seq := ℕ → Form

namespace Seq

def cn (a : Form) : Seq := fun i => if i = 0 then a else .num 0

def add (p s : Seq) : Seq := fun i => .plus (p i) (s i)

def sum (p : Seq) : ℕ → Form
  | 0 => .num 0
  | i+1 => .plus (sum p i) (p i)

def mul (p s : Seq) : Seq := fun i => sum (fun j => .times (p j) (s (i-j))) (i+1)

def pow (p : Seq) : ℕ → Seq
  | 0 => cn (.num 1)
  | j+1 => mul (pow p j) p

def diff (a : Form) (p : Seq) : Seq := fun i => .times (.times (.num (-(i:ℤ))) a) (p i)

def shift (keep : Bool) (n : ℕ) (p : Seq) : Seq := fun i =>
  if n = 0 then p i else if keep && decide (n ≤ i) then p (i-n) else .num 0

theorem sum_val (z : ℕ → ℂ) (p : Seq) (i : ℕ) :
    (sum p i).val z = ∑ j ∈ Finset.range i, (p j).val z := by
  induction i with
  | zero => simp [sum,Form.val]
  | succ i ih => rw [sum,Form.val,ih,Finset.sum_range_succ]

end Seq

inductive Probe (u : Curve) (v : Place)
  | gap (f : Gap u v)
  | int (h : OrdinaryPole u v) (m : ℕ)

namespace Probe

variable {u : Curve} {v : Place}

def depth : Probe u v → ℕ
  | .gap _ => 1
  | .int _ m => m

def keep : Probe u v → Bool
  | .gap _ => false
  | .int _ _ => true

def factor : Probe u v → ℂ
  | .gap f => f.order
  | .int _ _ => 1

def Has (t : Probe u v) (z : ℕ → ℂ) (x : Ser) (p : Seq) := match t with
  | .gap f => f.Has x ((p 0).val z) ((p 1).val z)
  | .int h m => ∃ r, Fits h m x r ∧ ∀ i ≤ m, r.coeff i = (p i).val z

variable {t : Probe u v} {z : ℕ → ℂ} {x y : Ser} {p s : Seq}

theorem Has.eq (hx : t.Has z x p) (e : ∀ i ≤ t.depth, (p i).val z = (s i).val z) :
    t.Has z x s := by
  cases t with
  | gap f =>
    rw [Has,← e 0 (by simp [depth]),← e 1 (by simp [depth])]
    exact hx
  | int h m =>
    obtain ⟨r,hr,hc⟩ := hx
    exact ⟨r,hr,fun i hi => (hc i hi).trans (e i hi)⟩

theorem Has.zero (hx : t.Has z 0 p) (i : ℕ) (hi : i ≤ t.depth) : (p i).val z = 0 := by
  cases t with
  | gap f =>
    change f.Has _ _ _ at hx
    change i ≤ 1 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hx.coeffs.1
    exact hx.coeffs.2
  | int h m =>
    obtain ⟨r,hr,hc⟩ := hx
    rw [← hc i hi]
    exact Polynomial.X_pow_dvd_iff.mp hr.vanishes i (Nat.lt_succ_of_le hi)

theorem cn (t : Probe u v) (z : ℕ → ℂ) {a : ℂ} {b : Form} (ha : b.val z = a) :
    t.Has z (c a) (Seq.cn b) := by
  subst a
  cases t with
  | gap f =>
    simpa [Has,Seq.cn,Form.val] using f.const (b.val z)
  | int h m =>
    exact ⟨_,Fits.num h m _,by
      intro i hi
      rw [Polynomial.coeff_C,Seq.cn]
      split <;> simp_all [Form.val]⟩

theorem num (t : Probe u v) (z : ℕ → ℂ) (a : ℤ) :
    t.Has z (a:Ser) (Seq.cn (.num a)) := by
  rw [← map_intCast c]
  exact t.cn z (b := .num a) rfl

theorem one (t : Probe u v) (z : ℕ → ℂ) :
    t.Has z 1 (Seq.cn (.num 1)) := by simpa using t.num z 1

theorem Has.add (hx : t.Has z x p) (hy : t.Has z y s) : t.Has z (x+y) (Seq.add p s) := by
  cases t with
  | gap f =>
    simp only [Has,Seq.add,Form.val] at *
    exact hx.add hy
  | int h m =>
    obtain ⟨r,hr,hc⟩ := hx
    obtain ⟨l,hl,he⟩ := hy
    refine ⟨_,hr.add hl,?_⟩
    intro i hi
    rw [Polynomial.coeff_add,hc i hi,he i hi,Seq.add,Form.val]

theorem Has.mul (hx : t.Has z x p) (hy : t.Has z y s) : t.Has z (x*y) (Seq.mul p s) := by
  cases t with
  | gap f =>
    simp only [Has,Seq.mul,Seq.sum,Form.val,Int.cast_zero,zero_add,Nat.sub_zero,Nat.sub_self] at *
    exact hx.mul hy
  | int h m =>
    obtain ⟨r,hr,hc⟩ := hx
    obtain ⟨l,hl,he⟩ := hy
    refine ⟨_,hr.mul hl,?_⟩
    intro i hi
    rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Seq.mul,Seq.sum_val]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have := Finset.mem_range.mp hj
    rw [Form.val,hc j (by omega),he (i-j) (by omega)]

theorem Has.pow (hx : t.Has z x p) (n : ℕ) : t.Has z (x^n) (Seq.pow p n) := by
  induction n with
  | zero => rw [pow_zero,Seq.pow]; exact t.one z
  | succ n ih => rw [pow_succ,Seq.pow]; exact ih.mul hx

theorem Has.shift (hx : t.Has z x p) (n : ℕ) :
    t.Has z (q u^n*x) (Seq.shift t.keep n p) := by
  cases t with
  | gap f =>
    cases n with
    | zero => rw [pow_zero,one_mul]; exact hx
    | succ i =>
      change f.Has _ _ _ at hx
      have hh : f.Has (q u^(i+1)) 0 0 := by
        induction i with
        | zero => rw [zero_add,pow_one]; exact f.phase
        | succ i ih => rw [pow_succ]; simpa using ih.mul f.phase
      simpa [Has,Seq.shift,keep,Form.val] using hh.mul hx
  | int h m =>
    obtain ⟨r,hr,hc⟩ := hx
    refine ⟨_,((Fits.phase h m).pow n).mul hr,?_⟩
    intro i hi
    rw [Polynomial.coeff_X_pow_mul',Seq.shift,keep]
    by_cases hn : n = 0
    · subst n
      simp [hc i hi]
    by_cases hj : n ≤ i
    · simp [hn,hj,hc (i-n) (by omega)]
    simp [hn,hj,Form.val]

theorem flow_coeff (r : Polynomial ℂ) (i : ℕ) : (flow r).coeff i = -(i:ℂ)*r.coeff i := by
  rw [flow,neg_mul,Polynomial.coeff_neg]
  cases i with
  | zero => simp
  | succ i => rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Nat.cast_succ]; ring

theorem Has.diff (hx : t.Has z x p) (hm : x ∈ u.E) {a : Form} (ha : a.val z = t.factor) :
    t.Has z (derivative ℂ x/u.P) (Seq.diff a p) := by
  cases t with
  | gap f =>
    change f.Has _ _ _ at hx
    simpa [Has,Seq.diff,Form.val,ha,factor,Gap.speed] using hx.D hm
  | int h m =>
    obtain ⟨r,hr,hc⟩ := hx
    refine ⟨_,hr.D hm,?_⟩
    intro i hi
    rw [flow_coeff,hc i hi,Seq.diff,Form.val,Form.val,Form.val,ha,factor,
      Int.cast_neg,Int.cast_natCast,mul_one]

end Probe
end Series

end

end QS.ClockCurve.Curve.OrdinaryPole
