module

public import QS.Proofs.AlgFastRowsDegree
import Mathlib.Tactic.Ring

/-! Weighted errors. In the ordinary comparison a bound d means
vanishing in orders < d. For the two highest parts, order i has
budget i−d for the polynomial in R,H. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F]

inductive Budget (F : Type) where
  | plain
  | top (R H : F)

def Level (b : Budget F) (i : ℤ) (x : F) :=
  match b with
  | .plain => i < 0 → x = 0
  | .top R H => Deg R H i x

def Stable (b : Budget F) (L : Derivation ℂ F F) : Prop :=
  match b with
  | .plain => True
  | .top R H => Slopes L R H

variable {b : Budget F} {i j n d e : ℤ} {x y : F} {L : Derivation ℂ F F}

namespace Level

theorem zero (b : Budget F) (i : ℤ) : Level b i 0 := by
  cases b
  · exact fun _ => rfl
  · exact Deg.zero _

theorem scalar (b : Budget F) (c : ℂ) : Level b 0 (algebraMap ℂ F c) := by
  cases b
  · exact fun h => (lt_irrefl _ h).elim
  · exact Deg.scalar le_rfl c

theorem int (b : Budget F) (j : ℤ) : Level b 0 (j:F) := by
  simpa only [map_intCast] using scalar b (j:ℂ)

theorem mono (h : Level b i x) (le : i ≤ j) : Level b j x := by
  cases b
  · exact fun hj => h (le.trans_lt hj)
  · exact Deg.mono h le

theorem eq_zero (h : Level b i x) (hi : i < 0) : x = 0 := by
  cases b
  · exact h hi
  · exact Deg.eq_zero h hi

theorem add (h : Level b i x) (k : Level b i y) : Level b i (x+y) := by
  cases b
  · exact fun hi => by rw [h hi, k hi, add_zero]
  · exact Deg.add h k

theorem neg (h : Level b i x) : Level b i (-x) := by
  cases b
  · exact fun hi => by rw [h hi, neg_zero]
  · exact Deg.neg h

theorem sub (h : Level b i x) (k : Level b i y) : Level b i (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Level b i x) (k : Level b j y) : Level b (i+j) (x*y) := by
  cases b
  · intro hs
    rcases lt_or_ge i 0 with hi|hi
    · rw [h hi, zero_mul]
    · rw [k (by omega), mul_zero]
  · exact Deg.mul h k

theorem times_int (h : Level b i x) (j : ℤ) : Level b i ((j:F)*x) := by
  simpa only [zero_add] using (int b j).mul h

theorem sum {ι : Type} {s : Finset ι} {f : ι → F} (h : ∀ j ∈ s, Level b i (f j)) :
    Level b i (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem diff (h : Level b i x) (s : Stable b L) : Level b i (L x) := by
  cases b
  · exact fun hi => by rw [h hi, map_zero]
  · exact Slopes.stable s h

theorem unshift (he : Level b i (shift L j x)) (s : Stable b L) (h : Ends L x)
    (hj : j ≠ 0) : Level b i x := by
  cases b
  · intro hi
    obtain ⟨m,hm⟩ := h
    exact nil_cancel L hj (he hi) hm
  · exact Slopes.unshift s h hj he

theorem shift_mem (h : Level b i x) (s : Stable b L) (j : ℤ) : Level b i (shift L j x) :=
  (h.times_int j).add (h.diff s)

end Level

structure Bound (b : Budget F) (n d : ℤ) (f : F⸨X⸩) : Prop where
  reg : Regular f
  coeff : ∀ i, i ≤ n → Level b (i-d) (f.coeff i)

variable {f g : F⸨X⸩}

namespace Bound

theorem zero : Bound b n d 0 :=
  ⟨fun i _ => coeff_zero,fun i _ => by rw [coeff_zero]; exact Level.zero _ _⟩

theorem single (hi : 0 ≤ i) (h : Level b (i-d) x) :
    Bound b n d (HahnSeries.single i x) := by
  constructor
  · intro j hj
    rw [coeff_single_of_ne (by omega : j ≠ i)]
  · intro j _
    by_cases he : j = i
    · subst j
      rwa [coeff_single_same]
    rw [coeff_single_of_ne he]
    exact .zero _ _

theorem monomial (hi : 0 ≤ i) : Bound b n i (mon F i) :=
  single hi (by rw [sub_self]; simpa using Level.int b 1)

theorem scalar (c : ℂ) : Bound b n 0 (algebraMap ℂ F⸨X⸩ c) := by
  rw [constant_map]
  exact single le_rfl (by rw [sub_self]; exact .scalar _ _)

theorem int (j : ℤ) : Bound b n 0 (j:F⸨X⸩) := by
  simpa only [map_intCast] using scalar (F := F) (b := b) (n := n) (j:ℂ)

theorem one : Bound b n 0 1 := by simpa using int (F := F) (b := b) (n := n) 1

theorem weaken (h : Bound b n d f) (he : e ≤ d) : Bound b n e f :=
  ⟨h.reg, fun i hi => (h.coeff i hi).mono (by omega)⟩

theorem cut (h : Bound b n d f) (hi : i ≤ n) : Bound b i d f :=
  ⟨h.reg,fun j hj => h.coeff j (hj.trans hi)⟩

theorem add (h : Bound b n d f) (k : Bound b n d g) : Bound b n d (f+g) := by
  refine ⟨h.reg.add k.reg,fun i hi => ?_⟩
  rw [coeff_add]
  exact (h.coeff i hi).add (k.coeff i hi)

theorem neg (h : Bound b n d f) : Bound b n d (-f) := by
  constructor
  · intro i hi
    rw [coeff_neg, h.reg _ hi, neg_zero]
  · intro i hi
    rw [coeff_neg]
    exact (h.coeff i hi).neg

theorem sub (h : Bound b n d f) (k : Bound b n d g) : Bound b n d (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Bound b n d f) (k : Bound b n e g) : Bound b n (d+e) (f*g) := by
  refine ⟨h.reg.mul k.reg,fun i hi => ?_⟩
  rw [coeff_mul]
  apply Level.sum
  rintro ⟨p,q⟩ hp
  rw [Finset.mem_antidiagonal] at hp
  have he : p + q = i := hp.2.2
  have hp' : 0 ≤ p := le_of_not_gt fun e => hp.1 (h.reg _ e)
  have hq' : 0 ≤ q := le_of_not_gt fun e => hp.2.1 (k.reg _ e)
  exact ((h.coeff p (by omega)).mul (k.coeff q (by omega))).mono (by omega)

theorem mul₀ (h : Bound b n d f) (k : Bound b n 0 g) : Bound b n d (f*g) := by
  simpa only [add_zero] using h.mul k

theorem pow (h : Bound b n d f) (k : ℕ) : Bound b n (d*k) (f^k) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero]; exact one
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

theorem diff (h : Bound b n d f) (s : Stable b L) : Bound b n d (delta L f) := by
  constructor
  · intro i hi
    rw [coeff_delta, h.reg i hi, map_zero, mul_zero, add_zero]
  · intro i hi
    exact (h.coeff i hi).shift_mem s _

end Bound

end

end QS.ParticularAlg.Fast.Rows
