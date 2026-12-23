module

public import QS.Lib.MixedArcOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Two terms of a Laurent expansion, at a reference element `t` of order 1/2.
The coefficients can themselves be regular functions, so no choice of a
residue map, uniformizer, or time coordinate is required. -/

@[expose] public section

namespace QS.MixedArc.Place

variable {K : Type*} [Field K] [Algebra ℝ K] {v : Place K}
  {a b c d e f t : K} {n m : ℤ}

theorem Exact.half_zpow (h : v.Exact a (1/2)) (n : ℤ) : v.Exact (a ^ n) (n/2) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    convert h.pow k using 1
    push_cast
    ring
  | negSucc k =>
    rw [zpow_negSucc]
    convert (h.pow (k+1)).inv using 1
    push_cast
    ring

structure First (v : Place K) (t : K) (n : ℤ) (a b : K) : Prop where
  ht : v.Exact t (1/2)
  hb : v.Bound b 0
  err : v.Small (a*t^n - b) 0

structure Second (v : Place K) (t : K) (n : ℤ) (a b c : K) : Prop where
  ht : v.Exact t (1/2)
  hb : v.Bound b 0
  hc : v.Bound c 0
  err : v.Small (a*t^n - (b + c*t)) (1/2)

theorem Exact.first (ht : v.Exact t (1/2)) (ha : v.Bound a 0) : v.First t 0 a a :=
  ⟨ht, ha, by simpa only [zpow_zero, mul_one, sub_self] using v.tiny 0⟩

theorem Exact.second (ht : v.Exact t (1/2)) (ha : v.Bound a 0) : v.Second t 0 a a 0 :=
  ⟨ht, ha, v.zero _, by
    simpa only [zpow_zero, mul_one, zero_mul, add_zero, sub_self] using v.tiny (1/2)⟩

theorem Exact.scaled (ht : v.Exact t (1/2)) (n : ℤ) (ha : v.Bound a (-(n:ℚ)/2)) :
    v.First t n a (a*t^n) :=
  ⟨ht, (ha.mul (ht.half_zpow n).bound).mono (by linarith),
    by rw [sub_self]; exact v.tiny _⟩

theorem First.norm (h : v.First t n a b) : v.Bound (a*t^n) 0 := by
  simpa only [sub_add_cancel] using h.err.bound.add h.hb

theorem First.bound (h : v.First t n a b) : v.Bound a (-(n:ℚ)/2) := by
  have h' := h.norm
  rw [mul_comm] at h'
  exact (h'.cancel (h.ht.half_zpow n)).mono (by linarith)

theorem First.add (h : v.First t n a b) (h' : v.First t n d e) :
    v.First t n (a+d) (b+e) := by
  refine ⟨h.ht, h.hb.add h'.hb, ?_⟩
  rw [show (a+d)*t^n-(b+e) = (a*t^n-b)+(d*t^n-e) by ring]
  exact h.err.add h'.err

theorem First.mul (h : v.First t n a b) (h' : v.First t m d e) :
    v.First t (n+m) (a*d) (b*e) := by
  refine ⟨h.ht, (h.hb.mul h'.hb).mono (by norm_num), ?_⟩
  rw [zpow_add₀ h.ht.ne, show a*d*(t^n*t^m)-b*e =
    (a*t^n-b)*(d*t^m)+b*(d*t^m-e) by ring]
  exact ((h.err.mul h'.norm).add (h.hb.mulS h'.err)).mono (by norm_num)

theorem First.pow (h : v.First t n a b) (k : ℕ) :
    v.First t (n*k) (a^k) (b^k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, mul_zero]
    exact h.ht.first v.one.bound
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul h

/-- Strictly lower nominal weight. -/
theorem First.drop (h : v.First t n a b) (m : ℤ) (hlt : n < m) : v.First t m a 0 := by
  refine ⟨h.ht, v.zero _, ?_⟩
  rw [sub_zero]
  have : (n:ℚ) < m := by exact_mod_cast hlt
  exact (h.bound.mul (h.ht.half_zpow m).bound).small (by linarith)

theorem First.shift (h : v.First t n a b) : v.Second t (n+1) a 0 b := by
  refine ⟨h.ht, v.zero _, h.hb, ?_⟩
  rw [zpow_add₀ h.ht.ne, zpow_one, zero_add, ← mul_assoc, ← sub_mul]
  exact (h.err.mul h.ht.bound).mono (by linarith)

theorem First.coeff (h : v.First t n a b) (ha : a = 0) : v.Small b 0 := by
  have e := h.err.neg
  simpa only [ha, zero_mul, zero_sub, neg_neg] using e

theorem First.congr (h : v.First t n a b) (h' : b = c) : v.First t n a c := h' ▸ h

theorem Second.first (h : v.Second t n a b c) : v.First t n a b := by
  refine ⟨h.ht, h.hb, ?_⟩
  rw [show a*t^n-b = (a*t^n-(b+c*t)) + c*t by ring]
  exact (h.err.mono (by norm_num)).add ((h.hc.mul h.ht.bound).small (by norm_num))

theorem Second.add (h : v.Second t n a b c) (h' : v.Second t n d e f) :
    v.Second t n (a+d) (b+e) (c+f) := by
  refine ⟨h.ht, h.hb.add h'.hb, h.hc.add h'.hc, ?_⟩
  rw [show (a+d)*t^n-((b+e)+(c+f)*t) =
    (a*t^n-(b+c*t))+(d*t^n-(e+f*t)) by ring]
  exact h.err.add h'.err

theorem Second.mul (h : v.Second t n a b c) (h' : v.Second t m d e f) :
    v.Second t (n+m) (a*d) (b*e) (b*f+c*e) := by
  refine ⟨h.ht, (h.hb.mul h'.hb).mono (by norm_num),
    ((h.hb.mul h'.hc).add (h.hc.mul h'.hb)).mono (by norm_num), ?_⟩
  rw [zpow_add₀ h.ht.ne, show a*d*(t^n*t^m)-(b*e+(b*f+c*e)*t) =
    (a*t^n-(b+c*t))*(d*t^m) + b*(d*t^m-(e+f*t)) + c*t*(d*t^m-e) by ring]
  refine ((h.err.mul h'.first.norm).mono (by norm_num) |>.add
    ((h.hb.mulS h'.err).mono (by norm_num))).add ?_
  exact ((h.hc.mul h.ht.bound).mulS h'.first.err).mono (by norm_num)

theorem Second.congr (h : v.Second t n a b c) (h' : b = d) (h'' : c = e) :
    v.Second t n a d e := by rw [← h', ← h'']; exact h

theorem Second.pow (h : v.Second t n a b c) (k : ℕ) :
    v.Second t (n*k) (a^k) (b^k) ((k:K)*b^(k-1)*c) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul]
    exact h.ht.second v.one.bound
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, mul_add, mul_one]
    apply (ih.mul h).congr rfl
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

theorem Second.coeff (h : v.Second t n a 0 c) (ha : a = 0) : v.Small c 0 := by
  have e := h.err.neg
  rw [ha, zero_mul, zero_add, zero_sub, neg_neg, mul_comm] at e
  exact (e.cancel h.ht).mono (by norm_num)

end QS.MixedArc.Place
