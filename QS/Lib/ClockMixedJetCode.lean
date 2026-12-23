module

public import QS.Lib.ClockMixedPoleOrder
import Mathlib.Tactic.Ring

/-!
# Reading the packed rows in dimensionless coordinates

Remove powers of n, t and i from each slot. In a row of weight d
take out n²/t^d, common to every term. The remaining factors use
only n⁴, t² and its inverse, and i² = -1. Check every surviving term.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open ActiveClock Slice Cert RowLift
open Polynomial (C X)

noncomputable section

def indices (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => indices m i ++ List.replicate (digit m i) i

/-- Slot 39 supplies every missing unit of weight. -/
def keys (d : ℕ) (m : ℕ) :=
  indices m 39 ++ List.replicate ((d:ℤ)-degree m 39).toNat 39

structure Weight where
  n : ℤ
  t : ℤ
  j : ℤ

def wave (m j : ℤ) : Weight := ⟨m-1,-m,j⟩

def wt (i : ℕ) : Weight :=
  if i < 2 then ⟨0,0,0⟩ else if i = 2 then ⟨1,0,0⟩ else
  if i = 3 then ⟨-1,0,0⟩ else if i = 4 then ⟨1,0,1⟩ else
  if i < 12 then ⟨↑(i-5)+1,0,↑(i-5)+1⟩ else
  if i < 19 then ⟨↑(i-12),1,↑(i-12)⟩ else
  if i = 19 then wave 1 1 else if i = 20 then wave 1 0 else
  if i = 21 then wave 2 1 else if i = 22 then wave 2 0 else
  if i = 24 then wave 3 1 else
  if i = 35 ∨ i = 36 then ⟨-1,0,0⟩ else
  if i = 39 then ⟨1,-1,0⟩ else ⟨0,0,0⟩

def total (d : ℕ) : List ℕ → Weight
  | [] => ⟨-2,d,0⟩
  | i :: l => let a := wt i; let b := total d l
              ⟨a.n+b.n,a.t+b.t,a.j+b.j⟩

def Weight.f (w : Weight) := w.n.toNat / 4
def Weight.g (w : Weight) := w.t.toNat / 2
def Weight.ig (w : Weight) := (-w.t).toNat / 2
def Weight.sign (w : Weight) := w.j.toNat / 2

def Weight.good (w : Weight) : Bool :=
  decide (w.n = 4*(w.f:ℤ) ∧ w.t = 2*(w.g:ℤ)-2*(w.ig:ℤ) ∧ w.j = 2*(w.sign:ℤ))

def blank (l : List ℕ) := l.contains 26 || l.contains 29

def test (d : ℕ) (a : ℤ × ℕ) : Bool :=
  let l := keys d a.2
  l.all (fun i => Nat.ble i 39) && (blank l || (total d l).good)

theorem testQ : jet_Q2_0.all (test 2) = true := by decide +kernel
theorem testC : jet_C_0.all (test 3) = true := by decide +kernel
theorem testM : jet_M_0.all (test 2) = true := by decide +kernel

abbrev Term := ℤ × List ℕ

/-- Slots 40, 41, 42 stand for F, g, 1/g. -/
def encode (d : ℕ) (a : ℤ × ℕ) : List Term :=
  let l := keys d a.2
  let w := total d l
  if blank l then [] else
    [(a.1 * (-1)^w.sign, List.replicate w.f 40 ++ List.replicate w.g 41 ++
      List.replicate w.ig 42 ++ l)]

def codes (d : ℕ) (l : CPoly) := l.flatMap (encode d)

def readRow (v : ℕ → Polynomial ℂ) (l : List Term) :=
  (l.map fun a => (a.1 : Polynomial ℂ) * (a.2.map v).prod).sum

def factor (s : Scaled) (w : Weight) :=
  s.n^w.n * s.t^w.t * Complex.I^w.j

structure Spin (s : Scaled) : Prop where
  nn : s.n ≠ 0
  nt : s.t ≠ 0
  spin : s.t^2 = s.g

variable {s : Scaled} {v u : ℕ → Polynomial ℂ}

theorem Spin.factor_good (hs : Spin s) {w : Weight} (h : w.good = true) :
    factor s w = (s.n^4)^w.f * s.g^w.g * (s.g⁻¹)^w.ig * (-1)^w.sign := by
  obtain ⟨hn,ht,hj⟩ := of_decide_eq_true h
  rw [factor,hn,ht,hj,zpow_sub₀ hs.nt,zpow_mul,zpow_mul,zpow_mul,zpow_mul]
  simp only [zpow_natCast,zpow_ofNat,hs.spin,Complex.I_sq,inv_pow]
  ring

theorem Spin.factors (hs : Spin s) (d : ℕ) (l : List ℕ) :
    C (s.t^d/s.n^2) * (l.map (fun i => C (factor s (wt i)) * v i)).prod =
      C (factor s (total d l)) * (l.map v).prod := by
  induction l with
  | nil =>
    simp [total,factor,div_eq_mul_inv,mul_comm]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,mul_left_comm,ih]
    simp only [total,factor,zpow_add₀ hs.nn,zpow_add₀ hs.nt,zpow_add₀ Complex.I_ne_zero,map_mul]
    ring

theorem indices_prod (u : ℕ → Polynomial ℂ) (m i : ℕ) :
    ((indices m i).map u).prod = ∏ j ∈ Finset.range i, u j ^ digit m j := by
  induction i with
  | zero => simp [indices]
  | succ i ih =>
    rw [indices,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
      Finset.prod_range_succ,ih]

theorem Spin.read_term (hs : Spin s)
    (hu : ∀ i ≤ 39, u i = C (factor s (wt i)) * v i)
    (hv : v 26 = 0 ∧ v 29 = 0 ∧ v 40 = C (s.n^4) ∧ v 41 = C s.g ∧ v 42 = C s.g⁻¹)
    {d : ℕ} {a : ℤ × ℕ} (ht : test d a = true) :
    C (s.t^d/s.n^2) * ((a.1 : Polynomial ℂ) * ((keys d a.2).map u).prod) =
      readRow v (encode d a) := by
  simp only [test,encode] at ht ⊢
  generalize keys d a.2 = l at ht ⊢
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp ht
  have he : l.map u = l.map (fun i => C (factor s (wt i)) * v i) :=
    List.map_congr_left fun i hi => hu i (Nat.ble_eq.mp (List.all_eq_true.mp hl i hi))
  rw [mul_left_comm, he,hs.factors]
  by_cases hb : blank l = true
  · have hz : (0 : Polynomial ℂ) ∈ l.map v := by
      simp only [blank,Bool.or_eq_true,List.contains_iff_mem] at hb
      rcases hb with ha | ha
      · exact List.mem_map.mpr ⟨26,ha,hv.1⟩
      exact List.mem_map.mpr ⟨29,ha,hv.2.1⟩
    rw [ite_eq_left hb,List.prod_eq_zero hz]
    simp [readRow]
  · have hg := (Bool.or_eq_true_iff.mp hh).resolve_left hb
    rw [ite_eq_right hb,hs.factor_good hg]
    simp only [readRow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
      hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      map_mul,map_pow,map_neg,map_one]
    ring

theorem Spin.read (hs : Spin s)
    (hu : ∀ i ≤ 39, u i = C (factor s (wt i)) * v i)
    (hv : v 26 = 0 ∧ v 29 = 0 ∧ v 40 = C (s.n^4) ∧ v 41 = C s.g ∧ v 42 = C s.g⁻¹)
    {d : ℕ} {l : CPoly} (ht : l.all (test d) = true) :
    C (s.t^d/s.n^2) * row d (u 39) u l = readRow v (codes d l) := by
  induction l with
  | nil => simp [row,readRow,codes]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp ht
    have h := hs.read_term hu hv ha
    rw [keys,List.map_append,List.prod_append,indices_prod,List.map_replicate,
      List.prod_replicate,← mul_assoc (a.1 : Polynomial ℂ)] at h
    specialize ih hl
    unfold row readRow codes at *
    rw [List.map_cons,List.sum_cons,mul_add,h,ih,List.flatMap_cons,List.map_append,List.sum_append]

end
end QS.ClockCurve.Curve.Mixed.Jet
