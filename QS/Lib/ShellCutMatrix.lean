module

public import QS.Lib.ShellCutRows
public import QS.Lib.ShellCutJets
public import QS.Lib.ShellCutLift

/-! The 2571 multiples of the restricted jets, augmented by the
eight remainder terms. The matrix and all its inputs are computed
in Lean. There is no external coefficient table.

Apply `fullRank_sound` to the images of the 2160 columns in the
additive quotient by W + 31 M. Here W is the rational space we
want to span and M the lattice spanned by the columns. -/

@[expose] public section

namespace QS.IndependentClock.Shell.CutTest

open Cert

noncomputable section

def remaining := [
  code 0 0 0 15 0, code 0 0 0 13 1, code 0 15 0 0 0, code 0 14 1 0 0,
  code 15 0 0 0 0, code 14 1 0 0 0, code 14 0 0 1 0, code 13 2 0 0 0]

def multiples (n : ℕ) : List ℕ :=
  (codes (11-n)).reverse.map fun m => row m (sectionJet n).terms

def matrix : List ℕ :=
  remaining.map (fun m => unitRow (idx m)) ++ (List.range 10).flatMap multiples

def inputOK (n : ℕ) : Bool :=
  let f := sectionJet n
  f.ok && Nat.ble f.terms.length 1200 && f.terms.all (fun t => good (4+n) t.2)

def check : Bool := (List.range 10).all inputOK && fullRank 2160 matrix

theorem remaining_good : ∀ m ∈ remaining, good 15 m = true := by decide +kernel

variable {V R : Type*} [AddCommGroup V] [CommRing R]

private theorem valid_inputs (y : ℕ → R) (π : R →+ V)
    (hx : ∀ j < 2160, (31 : ℕ) • vector y π j = 0)
    (ht : ∀ m ∈ remaining, π (mono y m) = 0)
    (hh : ∀ n < 10, inputOK n = true)
    (hf : ∀ n < 10, (sectionJet n).ok = true → ∀ m, π (mono y m * eval y (sectionJet n).terms) = 0) :
    ∀ r ∈ matrix, Valid (vector y π) 2160 r := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨hi, he⟩ := idx_spec (remaining_good m hm)
    refine ⟨fun j => by have := unit_bound (idx m) j; omega, ?_⟩
    rw [dot_unit _ _ hi, vector, he, ht _ hm]
  obtain ⟨n, hn, hr⟩ := List.mem_flatMap.mp h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  have hn' := List.mem_range.mp hn
  have hg := good_of_mem (by omega) (List.mem_reverse.mp hm)
  have hh' := hh n hn'
  simp only [inputOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hh'
  obtain ⟨hb, hd⟩ := row_spec y π hx (by omega) hg hh'.2 hh'.1.2
  exact ⟨fun j => by specialize hb j; have := hh'.1.2; omega, hd.trans (hf n hn' hh'.1.1 m)⟩

/-- Only the rational relations of the input rows are required. -/
theorem spans [Algebra ℚ R] (y : ℕ → R) (W : Submodule ℚ R)
    (ht : ∀ m ∈ remaining, mono y m ∈ W)
    (hf : ∀ n < 10, (sectionJet n).ok = true → ∀ m, mono y m * eval y (sectionJet n).terms ∈ W)
    (hcheck : check = true) {m : ℕ} (hm : good 15 m = true) : mono y m ∈ W := by
  let M := Submodule.span ℤ (Set.range (fun i : Fin 2160 => mono y (atCol i.val)))
  have hfg : M.FG := Submodule.fg_span (Set.finite_range _)
  let N := W.restrictScalars ℤ ⊔ Ideal.span {(31 : ℤ)} • M
  let π := N.mkQ.toAddMonoidHom
  have hmem (i : ℕ) (hi : i < 2160) : mono y (atCol i) ∈ M :=
    Submodule.subset_span (Set.mem_range_self (f := fun i : Fin 2160 => mono y (atCol i.val)) ⟨i,hi⟩)
  have hx : ∀ j < 2160, (31 : ℕ) • vector y π j = 0 := by
    intro j hj
    rw [vector, ← map_nsmul]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    apply (show Ideal.span {(31 : ℤ)} • M ≤ N from le_sup_right)
    simpa using Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton (31 : ℤ))) (hmem j hj)
  have hw (z : R) (hz : z ∈ W) : π z = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr ((show W.restrictScalars ℤ ≤ N from le_sup_left) hz)
  obtain ⟨hin, hr⟩ := Bool.and_eq_true_iff.mp hcheck
  have hv := valid_inputs y π hx (fun m h => hw _ (ht m h))
    (fun n hn => List.all_eq_true.mp hin n (List.mem_range.mpr hn))
    (fun n hn ho m => hw _ (hf n hn ho m))
  have hmN : M ≤ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero N).mp (fullRank_sound 2160 matrix hr hx hv i.val i.isLt)
  obtain ⟨hi, he⟩ := idx_spec hm
  rw [← he]
  exact lift_span W M hfg hmN (hmem _ hi)

end
end QS.IndependentClock.Shell.CutTest
