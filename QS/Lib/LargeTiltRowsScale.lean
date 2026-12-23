module

public import QS.Lib.LargeTiltRowsCode
public import QS.Lib.IndependentClockDimensionShellGrade
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Scale one lowered polar polynomial on the X chart. Adapted from
HorizonSectionScale, here keeping ℓ itself, including all the profile
slots, and allowing either k or K as the original curvature coordinate.
Slot 8 is the *bare* c K²/G. It will cancel before taking the chart ring. -/

@[expose] public section

namespace QS.LargeTilt.Rows

open Cert ActiveClock ActiveClock.Packed IndependentClock.Shell

noncomputable section

def fixed := [2,3,19,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38]
def rawSlots := [0,1,4,5,12,40,41,42,43] ++ fixed

variable {F : Type} [Field F] {x y : ℕ → F} {n : ℕ}

/-- The dilation in slots 5,12,40,41,42 is by c to the ordinary
polar order of that slot. -/
structure Scale (n : ℕ) (x y : ℕ → F) : Prop where
  inv : x 0 * x 1 = 1
  X : y 7 * x 4 = 1
  Y : y 6 = x 0^n * (24*x 43)
  W : y 8 = x 0^n * y 7 * y 6
  ell : y 9 = x 1^n
  H : y 6 * (y 5^2+y 12^2) = x 0^n * y 7^2
  id : ∀ i ∈ rawSlots, y i =
    if i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 43 then 1 else y 7^order i * x i

private theorem scale_mono (h : Scale n x y) {m : ℕ} (hm : ∀ i, digit m i ≠ 0 → i ∈ rawSlots) :
    y 7 ^ wt m * mono x m =
    (x 0^digit m 0 * x 1^digit m 1 * x 43^digit m 43) * mono y m := by
  let k := max 49 m
  have hn : 49 ≤ k := le_max_left _ _
  have hk : m ≤ k := le_max_right _ _
  have hs (i : ℕ) :
      (y 7^order i * x i)^digit m i =
        ((if i = 0 then x 0 else 1)*(if i = 1 then x 1 else 1)*
          (if i = 43 then x 43 else 1)*y i)^digit m i := by
    by_cases hz : digit m i = 0
    · simp [hz]
    rw [h.id i (hm i hz)]
    by_cases hx : i = 4
    · subst i
      simp [order,IndependentClock.Pole.up,Polar.grade,h.X]
    split_ifs <;> first | omega | subst i; simp [order,IndependentClock.Pole.up,Polar.grade] | simp
  have hp (i j : ℕ) : (if i = j then x j else 1)^digit m i =
      if i = j then x j^digit m i else 1 := by split <;> simp
  rw [mono_eq_prod _ hk,mono_eq_prod _ hk,← sum_order m hn]
  simp only [← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_mul_distrib,← mul_pow,hs]
  simp (disch := omega) only [mul_pow,Finset.prod_mul_distrib,hp,Finset.prod_ite_eq',
    Finset.mem_range,ite_eq_left]

private theorem balance {k i : F} (h : k*i = 1) (Z t : F)
    {e p r j b w : ℕ} (he : 2*b+w ≤ e) (hj : w ≤ j)
    (hp : p ≤ j+b+w+r) :
    t^e * (k^p * i^r * Z^j) =
      (k*Z)^(j-w) * (k*t^2)^b * (k*t*(k*Z))^w * t^(e-(2*b+w)) *
        i^(j+b+w+r-p) := by
  have hk : k^p * i^r = k^(j+b+w) * i^(j+b+w+r-p) := by
    apply mul_left_cancel₀ (pow_ne_zero p (right_ne_zero_of_mul_eq_one h))
    rw [← mul_assoc,← mul_pow,mul_comm i k,h,one_pow,one_mul,
      mul_left_comm (i^p),← pow_add,Nat.add_sub_of_le hp,
      pow_add i,← mul_assoc,← mul_pow,h,one_pow,one_mul]
  rw [hk,show j+b+w = j-w+b+2*w by omega,
    show t^e = (t^2)^b*t^w*t^(e-(2*b+w)) by
      rw [← pow_mul,← pow_add,← pow_add,Nat.add_sub_of_le he],
    show Z^j = Z^(j-w)*Z^w by rw [← pow_add,Nat.sub_add_cancel hj],
    pow_add k,pow_add k,pow_mul k,mul_pow,mul_pow,mul_pow,mul_pow]
  ring

def pair := times (v 6) (plus (Packed.sq (v 5)) (Packed.sq (v 12)))

/-- Match each positive K with Z=1/(24G), then with two c's.
Only the pressure pole needs one more K paired with c and Y. -/
def piece (n d B : ℕ) (a : ℤ) (m : ℕ) : Packed :=
  let p := digit m 0 / n
  let r := digit m 1 / n
  let j := digit m 43
  let e := d - wt m
  let b := min (p-(j+r)) (e/2)
  let w := p-(j+b+r)
  let f := times (times (times (times (pw (v 6) (j-w)) (pw pair b)) (pw (v 8) w))
    (pw (v 7) (e-(2*b+w)))) (pw (v 9) (j+b+w+r-p))
  let q := times (raw [(a * 24^(B-j),m)]) f
  ⟨q.terms, q.ok && Nat.beq (n*p) (digit m 0) && Nat.beq (n*r) (digit m 1) &&
    Nat.ble j B && Nat.ble (wt m) d && Nat.ble (2*b+w) e &&
    Nat.ble w j && Nat.ble p (j+b+w+r)⟩

def rescale (n d B : ℕ) (q : Packed) : Packed :=
  let r := collect (q.terms.map fun t => piece n d B t.1 t.2)
  ⟨r.terms, r.ok && Polar.uses q rawSlots⟩

namespace Scale

variable (h : Scale n x y)
include h

private theorem factor {e p r j b w : ℕ} (he : 2*b+w ≤ e) (hj : w ≤ j)
    (hp : p ≤ j+b+w+r) :
    Gives y (times (times (times (times (pw (v 6) (j-w)) (pw pair b)) (pw (v 8) w))
      (pw (v 7) (e-(2*b+w)))) (pw (v 9) (j+b+w+r-p)))
      (y 7^e*((x 0^n)^p*(x 1^n)^r*(24*x 43)^j)) := by
  have inv : x 0^n * x 1^n = 1 := by rw [← mul_pow,h.inv,one_pow]
  rw [balance inv _ _ he hj hp,← h.Y,← h.H,← h.W,← h.ell]
  have H := (var y 6).mul ((var y 5).square.add (var y 12).square)
  exact ((((power _ (var y 6)).mul (power _ H)).mul (power _ (var y 8))).mul
    (power _ (var y 7))).mul (power _ (var y 9))

-- Check the exponent budget and normalize a general scaled monomial.
set_option maxHeartbeats 800000 in
private theorem piece_val (a : ℤ) (m d B : ℕ) (hm : ∀ i, digit m i ≠ 0 → i ∈ rawSlots) :
    Gives y (piece n d B a m) (24^B*y 7^d*((a:F)*mono x m)) := by
  intro ho
  unfold piece at ho ⊢
  dsimp only at ho ⊢
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨ho,hp⟩,hr⟩,hj⟩,hd⟩,hc⟩,hw⟩,hk⟩ := ho
  have hf := h.factor hc hw hk
  have ha : Gives y (raw [(a*24^(B-digit m 43),m)])
      (((a*24^(B-digit m 43) : ℤ):F)*mono y m) := by
    intro _
    rw [val,raw,eval_cons,eval_nil,add_zero]
  refine ((ha.mul hf) ho).trans ?_
  push_cast
  rw [← pow_mul,← pow_mul,hp,hr,mul_pow]
  have ht : (24:F)^B = 24^(B-digit m 43)*24^(digit m 43) := by
    rw [← pow_add,Nat.sub_add_cancel hj]
  have he : y 7^d = y 7^(d-wt m)*y 7^wt m := by rw [← pow_add,Nat.sub_add_cancel hd]
  rw [ht,he]
  linear_combination -(a:F)*24^(B-digit m 43)*24^digit m 43*y 7^(d-wt m)*scale_mono h hm

theorem rescale_val (q : Packed) (d B : ℕ) :
    Gives y (rescale n d B q) (24^B*y 7^d*val x q) := by
  intro ho
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ho
  change val y (collect (q.terms.map fun t => piece n d B t.1 t.2)) = _
  rw [collect_val h₁,List.map_map]
  unfold val eval
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact h.piece_val _ _ _ _ (fun i hi => RowLift.suppOk_spec h₂ i (Polar.term_support ht hi))
    (List.all_eq_true.mp h₁ _ (List.mem_map.mpr ⟨_,ht,rfl⟩))

end Scale
end
end QS.LargeTilt.Rows
