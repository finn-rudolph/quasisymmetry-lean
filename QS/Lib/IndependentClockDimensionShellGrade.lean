module

public import QS.Lib.IndependentClockDimensionGuard
public import QS.Lib.ActiveClockFieldLayerExpansion
import Mathlib.Tactic.Ring

/-! The ordinary compact grading after cancellation of the norm
guard. Top terms containing Z also contain at least one of x,p,Y.
This keeps the principal calculation valid on the vertical family. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift

noncomputable section

def order (i : ℕ) := Pole.up i + (if i = 4 then 1 else 0)

def wt (m : ℕ) := weight m + Pole.positive m + digit m 4

def good (d : ℕ) (m : ℕ) : Bool :=
  Nat.ble (wt m) d && (Nat.blt (wt m) d || Nat.beq (digit m 43) 0 ||
    Nat.blt 0 (digit m 4+digit m 5+digit m 12))

def leading (p : Packed) (d : ℕ) : Packed :=
  raw (p.terms.filter fun s => Nat.beq (wt s.2) d && Nat.beq (digit s.2 43) 0)

def test (p : Packed) (d : ℕ) (is : List ℕ) :=
  uses p is && p.terms.all fun s => good d s.2

theorem sum_order (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, order i * digit m i) = wt m := by
  simp only [order,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_range,Pole.sum_up _ hn,wt]
  simp [show 4 < n by omega]

variable {K : Type*} [Field K] {R : Subring K} {x : ℕ → K} {p : Packed}
  {e : R} {y : ℕ → R} {d : ℕ} {is : List ℕ}

def point (e : K) (x : ℕ → K) (i : ℕ) := e^order i*x i

def Lift (e : R) (x : ℕ → K) (y : ℕ → R) (is : List ℕ) :=
  ∀ i ∈ is, (y i).val = point e.val x i

theorem lift_of (h : Contains R (point e.val x) is) : ∃ y, Lift e x y is := by
  classical
  refine ⟨fun i => if hi : i ∈ is then ⟨_,h i hi⟩ else 0,?_⟩
  intro i hi
  simp [hi]

theorem mono_lift (h : Lift e x y is) (hs : uses p is = true) {s : ℤ × ℕ}
    (hm : s ∈ p.terms) :
    e.val^(wt s.2)*mono x s.2 = (mono y s.2).val := by
  rw [mono_eq_prod _ (le_max_right 49 s.2), mono_eq_prod _ (le_max_right 49 s.2),
    ← sum_order s.2 (le_max_left 49 s.2)]
  change _ = R.subtype _
  simp only [map_prod,map_pow,← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_mul_distrib,
    ← mul_pow]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : digit s.2 i = 0
  · rw [hi,pow_zero,pow_zero]
  exact congrArg (· ^ digit s.2 i) (h i (suppOk_spec hs i (term_support hm hi))).symm

def scaledVal {S : Type*} [CommRing S] (e : S) (y : ℕ → S) (d : ℕ) (p : Packed) :=
  (p.terms.map fun s => (s.1:S)*e^(d-wt s.2)*mono y s.2).sum

theorem scaled_val (h : Lift e x y is) (hp : test p d is = true) :
    e.val^d*val x p = (scaledVal e y d p).val := by
  obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp hp
  have aux (s) (hm : s ∈ p.terms) :
      e.val^d*((s.1:K)*mono x s.2) = ((s.1:R)*e^(d-wt s.2)*mono y s.2).val := by
    have hh := mono_lift h hs hm
    have hl := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd s hm)).1
    simp only [Subring.coe_mul,Subring.coe_pow,Subring.coe_intCast,← hh]
    rw [mul_left_comm,← Nat.sub_add_cancel hl,pow_add]
    rw [Nat.add_sub_cancel]
    ring
  unfold scaledVal val
  generalize p.terms = l at aux ⊢
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [eval_cons,mul_add,List.map_cons,List.sum_cons,Subring.coe_add,
      aux s List.mem_cons_self,ih (fun t ht => aux t (List.mem_cons_of_mem _ ht))]

variable {S : Type*} [CommRing S]

structure Kill (π : R →+* S) (e : R) (y : ℕ → R) : Prop where
  e : π e = 0
  x : π (y 43)*π (y 4) = 0
  p : π (y 43)*π (y 5) = 0
  v : π (y 43)*π (y 12) = 0

theorem Kill.mono_zero {π : R →+* S} (h : Kill π e y) {m : ℕ}
    (hz : digit m 43 ≠ 0) (hn : 0 < digit m 4+digit m 5+digit m 12) :
    π (mono y m) = 0 := by
  have aux (j : ℕ) (hj : j ≠ 43) (hd : digit m j ≠ 0) (he : π (y 43)*π (y j) = 0) :
      π (mono y m) = 0 := by
    have hd' : digit (m-256^43) j ≠ 0 := by rw [digit_sub_unit hz,ite_eq_right hj]; exact hd
    rw [mono_sub_unit y hz,mono_sub_unit y hd',map_mul,map_mul,mul_assoc,mul_comm _ (π (y 43)),
      he,mul_zero]
  by_cases hx : digit m 4 = 0
  · by_cases hp : digit m 5 = 0
    · exact aux 12 (by decide) (by omega) h.v
    exact aux 5 (by decide) hp h.p
  exact aux 4 (by decide) hx h.x

theorem collapse {π : R →+* S} (h : Kill π e y) (hp : test p d is = true) :
    π (scaledVal e y d p) = val (π ∘ y) (leading p d) := by
  have hh : ∀ s ∈ p.terms, good d s.2 = true := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2
  unfold scaledVal val leading raw
  generalize p.terms = l at hh ⊢
  induction l with
  | nil => simp
  | cons s l ih =>
    have ht := hh s List.mem_cons_self
    simp only [good,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at ht
    specialize ih fun t ht => hh t (List.mem_cons_of_mem _ ht)
    rw [List.map_cons,List.sum_cons,map_add,ih,List.filter_cons]
    by_cases hd : wt s.2 = d
    · by_cases hz : digit s.2 43 = 0
      · simp only [hd,hz,Nat.beq_refl,Bool.true_and,ite_true,eval_cons,Nat.sub_self,
          pow_zero,mul_one,map_mul,map_intCast]
        simp only [mono,map_prod,map_pow,Function.comp_apply]
      rw [ite_eq_right (by simp [hz]),map_mul,h.mono_zero hz (by omega),mul_zero,zero_add]
    rw [ite_eq_right (by simp [hd]),map_mul,map_mul,map_pow,h.e,
      zero_pow (by omega : d-wt s.2 ≠ 0),mul_zero,zero_mul,zero_add]

end
end QS.IndependentClock.Shell
