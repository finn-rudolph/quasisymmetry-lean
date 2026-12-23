module

public import QS.Proofs.FifthDisk
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two monomial arclength derivative rules on an open conic arc.
All profile and oscillator constants in the chart are held fixed. -/

@[expose] public section

namespace QS.Fifth.Affine

open Polynomial Arithmetic Sparse Pressure RankDisk DiskRows Conic

noncomputable section

def dTerm (t : Atom) : List Term :=
  if t.e = 0 then [⟨⟨t.i,t.p-2,1⟩,t.p,.omega,t.fac⟩]
  else [⟨⟨t.i,t.p-2,0⟩,-t.p,.omega,t.fac⟩,
        ⟨⟨t.i,t.p,0⟩,2*(t.p+1),.freq,t.fac⟩,
        ⟨⟨t.i,t.p+2,0⟩,-(t.p+2),.omega,t.fac⟩]

def dTerms (ts : List Atom) : List Term := ts.flatMap dTerm

def reduced (ts : List Atom) : Bool := ts.all (fun t => decide (t.e ≤ 1))

variable {d : PressureData} {S : Set ℝ} {A ω l : ℝ} {y : ℕ → ℝ}

theorem atom_diff (hr : d.RegularOn S) (ho : Orbit d S A ω)
    (hA : y 0 = A) (hw : y 2 = ω) (hl : l ∈ S) (i : ℕ) (t : Atom) (ht : t.e ≤ 1) :
    HasDerivAt (fun z => (t.value y (d.k z) (-η d ω z)).coeff i)
      ((total y (d.k l) (-η d ω l) (dTerm t)).coeff i) l := by
  have hk := (hr.positive l hl).ne'
  have hk' := ((hasDerivAt_zpow t.p (d.k l) (.inl hk)).comp l
      (k_hasDeriv hr ho hl)).const_mul (t.fac.atPoint y)
  have hs : d.k l ^ t.p = d.k l ^ (t.p-2) * d.kSq l := by
    conv_lhs => rw [show t.p = t.p-2+2 by ring, zpow_add₀ hk, zpow_ofNat]
    rfl
  have hs' : d.k l ^ (t.p-1) = d.k l ^ (t.p-2) * d.k l := by
    rw [show t.p-1 = t.p-2+1 by ring, zpow_add₀ hk, zpow_one]
  by_cases he : t.e = 0
  · simp only [Atom.value, he, pow_zero, mul_one, dTerm, ↓reduceIte, total, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Term.pol, Term.scalar, coeff_monomial, Finsupp.single_apply,
      Tag.val, hw, pow_one]
    by_cases hi : t.i = i
    · simp only [hi, ↓reduceIte]
      convert hk' using 1 <;> try rfl
      rw [hs']
      field_simp
    · simpa only [Ne.symm hi, hi, ↓reduceIte] using hasDerivAt_const l (0:ℝ)
  · have he' : t.e = 1 := by omega
    simp only [Atom.value, he', pow_one, dTerm, Nat.one_ne_zero, ↓reduceIte, total, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, coeff_add, Term.pol, Term.scalar,
      coeff_monomial, Finsupp.single_apply, Tag.val, hw, hA, pow_zero, mul_one]
    by_cases hi : t.i = i
    · simp only [hi, ↓reduceIte]
      convert hk'.mul (clock_b ho hl) using 1 <;> try rfl
      simp only [Function.comp_apply, zpow_add₀ hk, zpow_ofNat, hs', hs]
      push_cast
      have hb := ho.sq hl
      unfold PressureData.kSq at *
      field_simp
      linear_combination -(t.fac.atPoint y * (t.p : ℝ) * ω) * hb
    · simpa only [Ne.symm hi, hi, ↓reduceIte, add_zero] using hasDerivAt_const l (0:ℝ)

theorem factor_diff (hr : d.RegularOn S) (ho : Orbit d S A ω)
    (hA : y 0 = A) (hw : y 2 = ω) (hl : l ∈ S) (i : ℕ)
    (ts : List Atom) (ht : reduced ts = true) :
    HasDerivAt (fun z => (factor y (d.k z) (-η d ω z) ts).coeff i)
      ((total y (d.k l) (-η d ω l) (dTerms ts)).coeff i) l := by
  simp only [reduced, List.all_eq_true, decide_eq_true_eq] at ht
  induction ts with
  | nil =>
    simp only [factor, total, dTerms, List.flatMap_nil, List.map_nil, List.sum_nil, coeff_zero]
    exact hasDerivAt_const l (0 : ℝ)
  | cons t ts ih =>
    have hh := (atom_diff hr ho hA hw hl i t (ht t List.mem_cons_self)).add
      (ih (fun u hu => ht u (List.mem_cons_of_mem _ hu)))
    simpa only [factor, dTerms, List.flatMap_cons, total_append, List.map_cons,
      List.sum_cons, coeff_add, Pi.add_def] using! hh

def Cell (d : PressureData) (S : Set ℝ) (ω : ℝ) (y : ℕ → ℝ) (ts : List Atom)
    (m : ℕ) (P : Poly) : Prop :=
  ∀ l ∈ S, factor y (d.k l) (-η d ω l) ts = part l m P

theorem part_D (hr : d.RegularOn S) (ho : Orbit d S A ω)
    (hA : y 0 = A) (hw : y 2 = ω) (hl : l ∈ S) {ts : List Atom}
    {m : ℕ} {P : Poly} (h : Cell d S ω y ts m P) (ht : reduced ts = true) :
    part l m (Pressure.D P) = total y (d.k l) (-η d ω l) (dTerms ts) := by
  ext i
  have hd : HasDerivAt (fun z => (part z m P).coeff i)
      ((total y (d.k l) (-η d ω l) (dTerms ts)).coeff i) l :=
    (factor_diff hr ho hA hw hl i ts ht).congr_of_eventuallyEq
      ((hr.isOpen.eventually_mem hl).mono (fun z hz => by simp only [h z hz]))
  rw [← hd.deriv]
  by_cases hi : i ≤ m <;> simp only [part_coeff, hi, ↓reduceIte, cf_D, deriv_const]

end

end QS.Fifth.Affine
