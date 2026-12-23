module

public import QS.Lib.ClockSpinInput
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Suppose Y/k has a pole. Scale x and the p jets by b = 1 or x,
and set B = Y/(kb²). Then k⁻¹ and B⁻¹ are small, and B/k has
a finite value q. The weights below count powers of k, b, B. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock Slice Cert

noncomputable section

variable {u : Curve} {w : EndPlace u}

namespace AtValue

theorem zero {x : Ser} (hx : w.small x) : AtValue w x 0 := by
  rwa [AtValue,map_zero,sub_zero]

theorem one (w : EndPlace u) : AtValue w 1 1 := by
  simpa only [map_one] using fixed w 1

theorem minus {x y : Ser} {a b : ℂ} (h : AtValue w x a) (g : AtValue w y b) :
    AtValue w (x-y) (a-b) := by
  unfold AtValue at *
  convert h.sub g using 1
  rw [map_sub]
  ring

theorem posPow {x : Ser} (hx : w.small x) {s : ℤ} (hs : 0 ≤ s) :
    AtValue w (x^s) (if s = 0 then 1 else 0) := by
  lift s to ℕ using hs
  cases s with
  | zero => simp only [Nat.cast_zero,zpow_zero,ite_true]; exact one w
  | succ j =>
    rw [zpow_natCast,ite_eq_right (by omega : (↑(j+1) : ℤ) ≠ 0)]
    simpa only [zero_pow (Nat.succ_ne_zero _)] using (zero hx).pow (j+1)

end AtValue

namespace Ridge

def kw (i : ℕ) : ℤ := if i = 0 then 1 else if i = 1 then -1 else
  if 12 ≤ i ∧ i < 19 then 1 else 0

def bw (i : ℕ) : ℤ := if 4 ≤ i ∧ i < 12 then 1 else
  if 12 ≤ i ∧ i < 19 then 2 else 0

def yw (i : ℕ) : ℤ := if 12 ≤ i ∧ i < 19 then 1 else 0

def deg (p : ℕ → ℤ) (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => deg p m j + digit m j * p j

def test (d n : ℤ) (a : ℤ × ℕ) :=
  let i := d-deg kw a.2 39
  let j := 2*n+2-deg bw a.2 39
  let l := n-deg yw a.2 39
  Nat.blt a.2 (256^39) && decide (0 ≤ i ∧ 0 ≤ j ∧ -1 ≤ l ∧ 0 ≤ i+l)

def front (s : Bool) (d n r : ℤ) (p : CPoly) : CPoly := p.filter fun a =>
  decide (d-deg kw a.2 39 = r ∧ n-deg yw a.2 39 = -r ∧
    (s = false ∨ 2*n+2-deg bw a.2 39 = 0))

def normalize (k b B x : Ser) (i j l : ℤ) := x*(k⁻¹)^i*(b⁻¹)^j*(B⁻¹)^l

structure Input (w : EndPlace u) (s : Bool) (b B : Ser) (q : ℂ) (y : ℕ → ℂ) : Prop where
  hk : w.small u.k⁻¹
  nb : b ≠ 0
  hb : if s then w.small b⁻¹ else b = 1
  nB : B ≠ 0
  hB : w.small B⁻¹
  hq : AtValue w (B/u.k) q
  slots : ∀ i < 39, AtValue w
    (normalize u.k b B (masked u.d u.s i) (kw i) (bw i) (yw i)) (y i)

namespace Input

variable {s : Bool} {b B : Ser} {q : ℂ} {y : ℕ → ℂ} (h : Input w s b B q y)
include h

theorem mon {m : ℕ} (hm : m < 256^39) :
    AtValue w (normalize u.k b B (mono (masked u.d u.s) m)
      (deg kw m 39) (deg bw m 39) (deg yw m 39)) (mono y m) := by
  rw [mono_short _ hm]
  have hy : mono y m = ∏ i ∈ Finset.range 39, y i ^ digit m i := by
    rw [mono_eq_prod y (le_max_right 39 m)]
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_left _ _))
    intro i _ hi
    have hi' : 39 ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    have hh : m < 256^i := hm.trans_le (Nat.pow_le_pow_right (by decide) hi')
    simp only [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]
  rw [hy]
  suffices hh : ∀ j ≤ 39, AtValue w (normalize u.k b B
      (∏ i ∈ Finset.range j, masked u.d u.s i ^ digit m i)
      (deg kw m j) (deg bw m j) (deg yw m j)) (∏ i ∈ Finset.range j, y i ^ digit m i)
    from hh 39 le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp only [deg,normalize,zpow_zero,mul_one,Finset.range_zero,Finset.prod_empty]
    exact AtValue.one w
  | succ j ih =>
    intro hj
    rw [Finset.prod_range_succ,Finset.prod_range_succ,deg,deg,deg]
    convert (ih (Nat.le_of_succ_le hj)).mul ((h.slots j hj).pow (digit m j)) using 1
    simp only [normalize,zpow_add₀ (inv_ne_zero u.nk),zpow_add₀ (inv_ne_zero h.nb),
      zpow_add₀ (inv_ne_zero h.nB),mul_comm (↑(digit m j) : ℤ),zpow_mul,zpow_natCast,
      mul_pow]
    ring

theorem bval {j : ℤ} (hj : 0 ≤ j) :
    AtValue w ((b⁻¹)^j) (if s = false ∨ j = 0 then 1 else 0) := by
  have hb := h.hb
  cases s
  · simp only [Bool.false_eq_true,ite_false] at hb
    simp only [hb,inv_one,one_zpow,true_or,ite_true]
    exact AtValue.one w
  · simp only [ite_true] at hb
    simpa using AtValue.posPow hb hj

theorem rest {i j l : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : -1 ≤ l) (ht : 0 ≤ i+l) :
    AtValue w ((u.k⁻¹)^i*(b⁻¹)^j*(B⁻¹)^l)
      ((if i = 0 ∧ l = -0 ∧ (s = false ∨ j = 0) then 1 else 0) +
       q*(if i = 1 ∧ l = -1 ∧ (s = false ∨ j = 0) then 1 else 0)) := by
  by_cases h₁ : l = -1
  · subst l
    have h₂ : 1 ≤ i := by omega
    have hv := ((AtValue.posPow h.hk (by omega : 0 ≤ i-1)).mul (h.bval hj)).mul h.hq
    convert hv using 1
    · rw [zpow_sub₀ (inv_ne_zero u.nk),zpow_one,zpow_neg,zpow_one,inv_inv]
      have hk := u.nk
      field_simp
    · simp only [sub_eq_zero,show i ≠ 0 by omega,false_and,true_and,ite_false,zero_add]
      split_ifs <;> first | ring1 | (exfalso; tauto)
  have h₀ : 0 ≤ l := by omega
  convert ((AtValue.posPow h.hk hi).mul (h.bval hj)).mul (AtValue.posPow h.hB h₀) using 1
  simp only [neg_zero,h₁,false_and,and_false,ite_false,mul_zero,add_zero]
  split_ifs <;> first | ring1 | (exfalso; tauto)

end Input

end Ridge

end

end QS.ClockCurve.Curve
