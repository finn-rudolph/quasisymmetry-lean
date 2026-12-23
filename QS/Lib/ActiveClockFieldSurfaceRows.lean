module

public import QS.Lib.ActiveClockFieldTorsionPoint
public import QS.Lib.ActiveClockFieldIndicial
public import QS.Lib.ActiveClockFieldLayerExpansion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Isolate the sole term of C containing the second harmonic.
After removal of the initial polynomial the rest is divisible by H.
Both remainders have bounded degree in V. -/

@[expose] public section

namespace QS.ActiveClock.Torsion.Surface

open Packed Cert RowLift

noncomputable section

def baseSlots := [0,1,2,3,19,20,25,26,27,28,29,30,35,36,37,40,41,42,43]
def slots := baseSlots ++ [44,45,46]

def q₀ := plus (plus (times (const 4) (sq (v 45)))
  (prod [const 20,v 45,v 46])) (times (const (-24)) (sq (v 46)))
def c₀ := prod [const 768,v 45,
  plus (plus (plus (plus (plus (times (const 18) (Frame.cube (v 45)))
    (prod [const (-56),sq (v 45),v 46]))
    (prod [const 26,v 45,sq (v 46)])) (times (const (-5)) (v 45)))
    (times (const (-6)) (Frame.cube (v 46)))) (times (const (-13)) (v 46))]
def osc := prod [const 768,sq (v 44),Frame.cube (v 44),v 22]
def qrem := plus Frame.acc (neg q₀)
def crem := plus (plus Frame.col osc) (neg c₀)
def divH (p : Packed) := raw (partitionTerms ⟨1,[44],const 1⟩ p.terms).2

def narrow (p : Packed) (m : ℕ) : Bool := Polar.uses p slots &&
  p.terms.all (fun a => Nat.ble (digit a.2 46) m)
def residual (p : Packed) (m : ℕ) :=
  check p (times (v 44) (divH p)) && narrow (divH p) m

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {e : K} {R : Subring K}
  {p : Packed} {m : ℕ}

def zoom (e : K) (x : ℕ → K) (i : ℕ) := if i = 46 then e*x 46 else x i

theorem zoom_mono (x : ℕ → K) (e : K) (a : ℕ) :
    mono (zoom e x) a = e ^ digit a 46 * mono x a := by
  have hh (i : ℕ) : zoom e x i = (if i = 46 then e else 1) * x i := by
    unfold zoom; split <;> simp_all
  have hh' (i : ℕ) : (if i = 46 then e else 1) ^ digit a i =
      if i = 46 then e ^ digit a i else 1 := by split <;> simp
  rw [mono_eq_prod _ (le_max_right 47 a), mono_eq_prod _ (le_max_right 47 a)]
  simp only [hh, mul_pow, Finset.prod_mul_distrib, hh', Finset.prod_ite_eq',
    Finset.mem_range]
  rw [ite_eq_left (by omega)]

theorem zoom_mem (he : e ∈ R) (hz : Polar.Contains R (zoom e x) slots)
    (hp : narrow p m = true) : e^m * val x p ∈ R := by
  obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp hp
  have ht (b : ℤ × ℕ) (hb' : b ∈ p.terms) : e^m*((b.1 : K)*mono x b.2) ∈ R := by
    have hl : digit b.2 46 ≤ m := Nat.ble_eq.mp (List.all_eq_true.mp hb _ hb')
    have hm := R.mul_mem (pow_mem he (m - digit b.2 46)) (Polar.term_mem hz hs hb')
    rw [zoom_mono] at hm
    convert hm using 1
    have hh : e^(m-digit b.2 46)*e^digit b.2 46 = e^m := by rw [← pow_add, Nat.sub_add_cancel hl]
    linear_combination -((b.1 : K)*mono x b.2)*hh
  unfold val
  clear hs hb
  generalize p.terms = l at *
  induction l with
  | nil => rw [eval_nil,mul_zero]; exact R.zero_mem
  | cons b l ih =>
    rw [eval_cons,mul_add]
    exact R.add_mem (ht _ List.mem_cons_self) (ih fun a ha => ht a (List.mem_cons_of_mem _ ha))

theorem expansion (he : e ∈ R) (hz : Polar.Contains R (zoom e x) slots)
    (hp : residual p m = true) {a : K} (ha : Gives x p a) :
    ∃ r ∈ R, e^m * a = x 44 * r := by
  obtain ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp hp
  have hq : Gives x (divH p) (val x (divH p)) := fun _ => rfl
  refine ⟨_, zoom_mem he hz hn, ?_⟩
  rw [ha.checked ((var x 44).mul hq) hc]; ring

theorem q0_val (x : ℕ → K) : Gives x q₀ (quad (x 45) (x 46) 1) := by
  have h := (((num x 4).mul (var x 45).square).add
    ((num x 20).mul ((var x 45).mul (var x 46)))).add ((num x (-24)).mul (var x 46).square)
  unfold q₀
  convert h using 1
  · rfl
  unfold quad; push_cast; ring

theorem c0_val (x : ℕ → K) : Gives x c₀ (shape (x 45) (x 46) 1) := by
  have h₁ := ((num x 18).mul (Frame.cube_val x 45)).add
    ((num x (-56)).mul ((var x 45).square.mul (var x 46)))
  have h₂ := (h₁.add ((num x 26).mul ((var x 45).mul (var x 46).square))).add
    ((num x (-5)).mul (var x 45))
  have h₃ := (h₂.add ((num x (-6)).mul (Frame.cube_val x 46))).add
    ((num x (-13)).mul (var x 46))
  unfold c₀
  convert (num x 768).mul ((var x 45).mul h₃) using 1
  · rfl
  unfold shape; push_cast; ring

theorem osc_val (x : ℕ → K) : Gives x osc (768*x 44 ^ 5*x 22) := by
  unfold osc
  convert (num x 768).mul ((var x 44).square.mul ((Frame.cube_val x 44).mul (var x 22))) using 1
  · rfl
  push_cast; ring

end

end QS.ActiveClock.Torsion.Surface
