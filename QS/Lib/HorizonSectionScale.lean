module

public import QS.Lib.HorizonVelocityPivots
public import QS.Lib.IndependentClockDimensionShellM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Rescale the four lowered polar rows on the tilt chart.
Use z = 25c so all five initial coordinates are integral on H1.
The L, B, DL slots carry additional factors 24, 24², 24² respectively.
This absorbs the constants introduced when lowering the norm guard. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open ActiveClock Cert Shell

noncomputable section

def tax (m : ℕ) := digit m 44 + 2 * digit m 45 + 2 * digit m 46

def cost (i : ℕ) : ℕ :=
  (if i = 44 then 1 else 0) + (if i = 45 then 2 else 0) + (if i = 46 then 2 else 0)

variable {K : Type*} [Field K] {x : ℕ → K}

def z (x : ℕ → K) := 25 * c x

def base (x : ℕ → K) (i : ℕ) :=
  if i = 0 ∨ i = 1 ∨ i = 43 then 1 else 24^cost i * (z x)^order i * x i

private theorem sum_cost (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, cost i * digit m i) = tax m := by
  simp (disch := omega) only [cost,add_mul,ite_mul,zero_mul,one_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left,tax]

private theorem base_mono (x : ℕ → K) (m : ℕ) :
    24^tax m * z x^wt m * mono x m =
      (x 0^digit m 0 * x 1^digit m 1 * x 43^digit m 43) * mono (base x) m := by
  have hh (i : ℕ) : 24^cost i * z x^order i * x i =
      ((if i = 0 then x 0 else 1)*(if i = 1 then x 1 else 1)*
        (if i = 43 then x 43 else 1))*base x i := by
    unfold base
    split_ifs <;> first | omega | subst i; simp [order,Pole.up,Polar.grade,cost] | simp
  have hp (i j : ℕ) : (if i = j then x j else 1)^digit m i =
      if i = j then x j^digit m i else 1 := by split <;> simp
  let n := max 49 m
  have hn : 49 ≤ n := le_max_left _ _
  have hm : m ≤ n := le_max_right _ _
  rw [mono_eq_prod _ hm,mono_eq_prod _ hm,← sum_cost m hn,← sum_order m hn]
  simp only [← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_mul_distrib,← mul_pow,hh]
  simp (disch := omega) only [mul_pow,Finset.prod_mul_distrib,hp,Finset.prod_ite_eq',
    Finset.mem_range,ite_eq_left]

/-- For a spare z and an excess k² next to Y use W = k⁴cZ.
A pair of spare factors instead gives H = k²z². -/
private theorem balance {k i : K} (h : k*i = 1) (Z t : K)
    {e p r j b w : ℕ} (he : 2*b+w ≤ e) (hj : w ≤ j)
    (hp : p ≤ 2*j+2*b+2*w+r) :
    t^e * (k^p * i^r * Z^j) =
      (k^2*Z)^(j-w) * (k^2*t^2)^b * (k^4*t*Z)^w * t^(e-(2*b+w)) *
        i^(2*j+2*b+2*w+r-p) := by
  have hk : k^p * i^r = k^(2*j+2*b+2*w) * i^(2*j+2*b+2*w+r-p) := by
    apply mul_left_cancel₀ (pow_ne_zero p (right_ne_zero_of_mul (h.symm ▸ one_ne_zero)))
    rw [← mul_assoc,← mul_pow,mul_comm i k,h,one_pow,one_mul,
      mul_left_comm (i^p),← pow_add,Nat.add_sub_of_le hp,
      pow_add i,← mul_assoc,← mul_pow,h,one_pow,one_mul]
  rw [hk,show 2*j+2*b+2*w = 2*(j-w)+2*b+4*w by omega,
    show t^e = (t^2)^b*t^w*t^(e-(2*b+w)) by
      rw [← pow_mul,← pow_add,← pow_add,Nat.add_sub_of_le he],
    show Z^j = Z^(j-w)*Z^w by rw [← pow_add,Nat.sub_add_cancel hj],
    pow_add k,pow_add k,pow_mul k,pow_mul k,pow_mul k,mul_pow,mul_pow,mul_pow,mul_pow]
  ring

/-- The three auxiliary coordinates Y, c, W are in slots 6, 7, 8.
Slot 9 carries inverse curvature. Write the remaining paired factor
H as 24Y(U²+V²) to keep its normal order two. -/
structure Frame (x X : ℕ → K) : Prop where
  same : ∀ i ∈ Polar.quadState, X i = base x i
  Y : X 6 = x 0^2*x 43
  C : X 7 = c x
  W : X 8 = x 0^4*c x*x 43
  I : X 9 = x 1
  pair : 24*X 6*((X 5)^2+(X 12)^2) = x 0^2*z x^2

namespace Scale

open Packed

def power (p : Packed) : ℕ → Packed
  | 0 => const 1
  | 1 => p
  | n+2 => times p (power p (n+1))

theorem power_val {X : ℕ → K} {p : Packed} {a : K} (h : Gives X p a) (n : ℕ) :
    Gives X (power p n) (a^n) := by
  induction n with
  | zero => simpa only [power,pow_zero,Int.cast_one] using num X 1
  | succ n ih =>
    cases n with
    | zero => simpa only [power,Nat.zero_add,pow_one] using h
    | succ n => rw [power,pow_succ']; exact h.mul ih

def H : Packed := times (times (const 24) (Packed.v 6)) (plus (Packed.sq (Packed.v 5)) (Packed.sq (Packed.v 12)))
def Z : Packed := times (const 25) (Packed.v 7)
def W : Packed := times (const 25) (Packed.v 8)

def piece (a : ℤ) (m l e p : ℕ) : Packed :=
  let j := digit m 43
  let r := digit m 1
  let b := if 2*j+r < p then e/2 else 0
  let w := if 2*j+2*b+r < p then 1 else 0
  let f := times (times (times (times (power (Packed.v 6) (j-w)) (power H b)) (power W w))
    (power Z (e-(2*b+w)))) (power (Packed.v 9) (2*j+2*b+2*w+r-p))
  let q := times (raw [(a * 24^(l-tax m),m)]) f
  ⟨q.terms, q.ok && Nat.ble (tax m) l && Nat.ble (2*b+w) e &&
    Nat.ble w j && Nat.ble p (2*j+2*b+2*w+r)⟩

def scale (p : Packed) (d l k : ℕ) : Packed :=
  collect (p.terms.map fun s => piece s.1 s.2 l (d-wt s.2) (k+digit s.2 0))

variable {X : ℕ → K} (h : Frame x X) (hk : x 0 * x 1 = 1)
include h

private theorem hval : Gives X H (x 0^2*z x^2) := by
  rw [← h.pair]
  simpa only [Int.cast_ofNat] using! ((num X 24).mul (var X 6)).mul
    ((var X 5).square.add (var X 12).square)

private theorem zval : Gives X Z (z x) := by
  simpa only [Int.cast_ofNat,h.C] using! ((num X 25).mul (var X 7))

private theorem wval : Gives X W (x 0^4*z x*x 43) := by
  rw [show x 0^4*z x*x 43 = 25*X 8 by rw [h.W,z]; ring]
  simpa only [Int.cast_ofNat] using! ((num X 25).mul (var X 8))

include hk

private theorem factors {e p r j b w : ℕ} (he : 2*b+w ≤ e) (hj : w ≤ j)
    (hp : p ≤ 2*j+2*b+2*w+r) :
    Gives X (times (times (times (times (power (Packed.v 6) (j-w)) (power H b)) (power W w))
      (power Z (e-(2*b+w)))) (power (Packed.v 9) (2*j+2*b+2*w+r-p)))
      (z x^e*(x 0^p*x 1^r*x 43^j)) := by
  rw [balance hk _ _ he hj hp]
  have hy : Gives X (Packed.v 6) (x 0^2*x 43) := h.Y ▸ var X 6
  have hi : Gives X (Packed.v 9) (x 1) := h.I ▸ var X 9
  exact ((((power_val hy _).mul (power_val (hval h) _)).mul
    (power_val (wval h) _)).mul (power_val (zval h) _)).mul (power_val hi _)

-- Expand the three budget tests and verify one weighted monomial.
set_option maxHeartbeats 1200000 in
private theorem piece_val (a : ℤ) (m l d k : ℕ)
    (hm : mono X m = mono (base x) m) (hd : wt m ≤ d) :
    Gives X (piece a m l (d-wt m) (k+digit m 0))
      (24^l*z x^d*x 0^k*((a:K)*mono x m)) := by
  intro ho
  unfold piece at ho ⊢
  dsimp only at ho ⊢
  simp only [Bool.and_eq_true,Nat.ble_eq] at ho
  have hf := factors h hk ho.1.1.2 ho.1.2 ho.2
  have ha : Gives X (raw [(a*24^(l-tax m),m)]) (((a*24^(l-tax m) : ℤ):K)*mono X m) := by
    intro _
    rw [val,raw,eval_cons,eval_nil,add_zero]
  refine ((ha.mul hf) ho.1.1.1.1).trans ?_
  rw [hm]
  push_cast
  have hs := base_mono x m
  rw [pow_add (x 0)] -- split the added curvature power
  have ht : (24:K)^l = 24^(l-tax m)*24^tax m := by
    rw [← pow_add,Nat.sub_add_cancel ho.1.1.1.2]
  have hw : z x^d = z x^(d-wt m)*z x^wt m := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  rw [ht,hw]
  linear_combination - (a:K)*24^(l-tax m)*z x^(d-wt m)*x 0^k*hs

theorem scale_val {p : Packed} {d : ℕ} {is : List ℕ} (l k : ℕ)
    (hp : Shell.test p d is = true) (hi : ∀ i ∈ is, i ∈ Polar.quadState) :
    Gives X (scale p d l k) (24^l*z x^d*x 0^k*val x p) := by
  intro ho
  obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp hp
  rw [scale,collect_val ho,List.map_map]
  unfold val eval
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  apply piece_val h hk _ _ _ _ _ _ _ (List.all_eq_true.mp ho _ (List.mem_map.mpr ⟨_,ht,rfl⟩))
  · unfold mono
    apply Finset.prod_congr rfl
    intro i _
    by_cases hz : digit t.2 i = 0
    · simp [hz]
    rw [h.same i (hi i (RowLift.suppOk_spec hs i (Polar.term_support ht hz)))]
  exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd t ht)).1

end Scale
end
end QS.IndependentClock.Horizon.Fiber
