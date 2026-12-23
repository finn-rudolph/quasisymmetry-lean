module

public import QS.Lib.IndependentClockDimensionLayers
import Mathlib.Tactic.Ring

/-! Separate the reciprocal pole e from the common normal scale r.
Only the tilt may be unbounded among the former fixed coordinates.
Renormalize it by e/r. Give the same factor to the remaining slots
of the first correction, leaving every higher error in the subring. -/

@[expose] public section

namespace QS.IndependentClock.Pole.Double

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift

noncomputable section

def tag (i : ℕ) := if i = 4 then 1 else 0

def other (i : ℕ) := (if i = 2 then 1 else 0)+(if i = 27 then 1 else 0)+
  (if i = 35 then 1 else 0)+(if i = 37 then 1 else 0)

def count (m : ℕ) := digit m 2+digit m 27+digit m 35+digit m 37

def wt (m : ℕ) := weight m + positive m

def test (d : ℕ) (p : Packed) : Bool :=
  p.terms.all fun t =>
    let m := t.2
    let u := d+2*digit m 43
    Nat.ble (wt m+digit m 4) u &&
      (Nat.ble (wt m+2) u || Nat.beq (wt m+digit m 4+count m) u)

theorem checkL : test 2 L = true := by decide +kernel
theorem checkB : test 3 B = true := by decide +kernel
theorem checkDL : test 3 DL = true := by decide +kernel
theorem checkM : test 6 M = true := by decide +kernel

variable {K : Type*} [Field K] {R : Subring K} {x : ℕ → K} {w : ℕ → R}
  {e r E : R} {p : Packed} {n : ℕ} {is : List ℕ}

def Relation (e r : R) (x : ℕ → K) (i : ℕ) (z : R) :=
  e.val ^ (up i+tag i)*x i = e.val ^ down i*r.val ^ tag i*z.val

def Point (e r : R) (x : ℕ → K) (w : ℕ → R) (is : List ℕ) :=
  ∀ i ∈ is, Relation e r x i (w i)

def adjust (E : R) (w : ℕ → R) (i : ℕ) := E ^ other i * w i

theorem tag_sum (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, tag i * digit m i) = digit m 4 := by
  simp [tag,ite_mul,show 4 < n by omega]

theorem count_sum (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, other i * digit m i) = count m := by
  simp only [other, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, one_mul,count]
  simp (disch := omega) only [ite_eq_left]

theorem adjust_mono (m : ℕ) :
    mono (adjust E w) m = E^count m*mono w m := by
  rw [mono_eq_prod _ (le_max_right 49 m), mono_eq_prod _ (le_max_right 49 m),
    ← count_sum m (le_max_left 49 m)]
  simp only [adjust,← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_mul_distrib,mul_pow]

theorem scaled (m : ℕ) (h : ∀ i, digit m i ≠ 0 → Relation e r x i (w i)) :
    e.val ^ (wt m+digit m 4)*mono x m =
      e.val ^ (2*digit m 43)*r.val^digit m 4*(mono w m).val := by
  unfold wt
  rw [mono_eq_prod _ (le_max_right 49 m), mono_eq_prod _ (le_max_right 49 m),
    ← sum_up m (le_max_left 49 m), ← sum_down m (le_max_left 49 m),
    ← tag_sum m (le_max_left 49 m)]
  change _ = _ * R.subtype _
  simp only [← Finset.sum_add_distrib,← add_mul,map_prod,map_pow,
    ← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_mul_distrib,← mul_pow]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hh : digit m i = 0
  · rw [hh,pow_zero,pow_zero]
  exact congrArg (· ^ digit m i) (h i hh)

theorem term {m d : ℕ} (he : e.val ≠ 0) (hf : e = r*E)
    (h : ∀ i, digit m i ≠ 0 → Relation e r x i (w i))
    (hl : wt m+digit m 4 ≤ d+2*digit m 43)
    (hk : wt m+2 ≤ d+2*digit m 43 ∨ wt m+digit m 4+count m = d+2*digit m 43) :
    (wt m = d+2*digit m 43 → e.val^d*mono x m = (mono (adjust E w) m).val) ∧
    (wt m+1 = d+2*digit m 43 → e.val^d*mono x m = (r*mono (adjust E w) m).val) ∧
    (wt m+2 ≤ d+2*digit m 43 → ∃ u : R, e.val^d*mono x m = (r^2*u).val) := by
  let j := d+2*digit m 43-wt m
  have hu : e.val^d*mono x m = (r^j*E^(j-digit m 4)*mono w m).val := by
    apply mul_left_cancel₀ (pow_ne_zero (2*digit m 43) he)
    rw [← mul_assoc,← pow_add,show 2*digit m 43+d = j-digit m 4+(wt m+digit m 4) by
      unfold j; omega,pow_add,mul_assoc,scaled m h]
    simp only [Subring.coe_mul,Subring.coe_pow]
    rw [hf,Subring.coe_mul,mul_pow,show r.val^j = r.val^(j-digit m 4)*r.val^digit m 4 by
      rw [← pow_add]; congr 1; unfold j; omega]
    ring
  refine ⟨fun ha => ?_,fun hb => ?_,fun hc => ?_⟩
  · rw [hu,adjust_mono,show j-digit m 4 = count m by unfold j; omega,
      show j = 0 by unfold j; omega,pow_zero,one_mul]
  · rw [hu,adjust_mono,show j-digit m 4 = count m by unfold j; omega,
      show j = 1 by unfold j; omega,pow_one,mul_assoc]
  use r^(j-2)*E^(j-digit m 4)*mono w m
  rw [hu,← mul_assoc,← mul_assoc,← pow_add,show 2+(j-2) = j by unfold j; omega]

theorem layers (he : e.val ≠ 0) (hf : e = r*E) (hw : Point e r x w is)
    (hs : uses p is = true) (hd : test (n+1) p = true) :
    ∃ u : R, e.val^(n+1)*val x p =
     (val (adjust E w) (layer p (n+1))+r*val (adjust E w) (layer p n)+r^2*u).val := by
  have h (s) (hm : s ∈ p.terms) := And.intro
    (show wt s.2+digit s.2 4 ≤ n+1+2*digit s.2 43 from
      Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd s hm)).1)
    (
    term (d := n+1) (m := s.2) he hf (fun i hi => hw i (suppOk_spec hs i (term_support hm hi)))
      (Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd s hm)).1)
      ((Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd s hm)).2).imp
        Nat.ble_eq.mp Nat.beq_eq.mp))
  unfold layer val raw
  unfold wt at h
  clear hs hd
  generalize p.terms = l at *
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons s l ih =>
    obtain ⟨u,hu⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨hl,ht,hb,hr⟩ := h s List.mem_cons_self
    simp only [eval_cons,List.filter_cons]
    by_cases h₁ : weight s.2+positive s.2 = n+1+2*digit s.2 43
    · have h₀ : weight s.2+positive s.2 ≠ n+2*digit s.2 43 := by omega
      rw [ite_eq_left (show Nat.beq _ _ = true from Nat.beq_eq.mpr h₁),
        ite_eq_right (fun h => h₀ (Nat.eq_of_beq_eq_true h)),eval_cons]
      refine ⟨u,?_⟩
      rw [mul_add,hu,mul_left_comm,ht h₁]
      simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast]
      ring
    rw [ite_eq_right (fun h => h₁ (Nat.eq_of_beq_eq_true h))]
    by_cases h₀ : weight s.2+positive s.2 = n+2*digit s.2 43
    · rw [ite_eq_left (show Nat.beq _ _ = true from Nat.beq_eq.mpr h₀),eval_cons]
      refine ⟨u,?_⟩
      rw [mul_add,hu,mul_left_comm,hb (by omega)]
      simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast]
      ring
    rw [ite_eq_right (fun h => h₀ (Nat.eq_of_beq_eq_true h))]
    obtain ⟨v,hv⟩ := hr (by omega)
    refine ⟨(s.1:R)*v+u,?_⟩
    rw [mul_add,hu,mul_left_comm,hv]
    simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast,Subring.coe_pow]
    ring

end
end QS.IndependentClock.Pole.Double
