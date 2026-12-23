module

public import QS.Lib.ParticularAlgODE
public import QS.Lib.PressureInputPilot
public import QS.Lib.RowLiftStepsQ2
public import QS.Data.RowLiftJetC
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Extract the third derivatives in D(3 Q₂) and 24 C. All other terms
are polynomial in the lower variables. The support checks work on whole
certificates, without expanding terms in the proof. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open Cert RowLift PressureInput PressureRowModel

noncomputable section

variable {J : Set ℝ} {ι : Type*} {u : ι → ℝ → ℝ} {x : ℕ → ℝ → ℝ}

private theorem poly_prod {r : ℕ → ℝ → ℝ} (hr : ∀ i, PolyOn u J (r i)) (m : ℕ) :
    PolyOn u J (fun l => ∏ i ∈ Finset.range m, r i l) := by
  induction m with
  | zero => simpa using (PolyOn.const (u := u) (J := J) 1)
  | succ m ih =>
    refine (ih.mul (hr m)).congr fun _ _ => ?_
    rw [Finset.prod_range_succ]

private theorem poly_eval {p : CPoly}
    (h : ∀ t ∈ p, ∀ i, digit t.2 i ≠ 0 → PolyOn u J (x i)) :
    PolyOn u J (fun l => val x l p) := by
  induction p with
  | nil => simpa only [val_nil] using (PolyOn.const (u := u) (J := J) 0)
  | cons a p ih =>
    have hm : PolyOn u J (fun l => mono (fun i => x i l) a.2) := by
      apply poly_prod (r := fun i l => x i l ^ digit a.2 i)
      intro i
      by_cases hi : digit a.2 i = 0
      · simpa only [hi, pow_zero] using (PolyOn.const (u := u) (J := J) 1)
      · exact (h a List.mem_cons_self i hi).pow _
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact (((PolyOn.const (a.1 : ℝ)).mul hm).add ht).congr fun _ _ => (eval_cons _ _ _).symm

theorem poly_support {p : CPoly} {allowed : List ℕ}
    (hs : suppOk allowed 39 (orAll p) = true)
    (hx : ∀ i ∈ allowed, PolyOn u J (x i)) :
    PolyOn u J (fun l => val x l p) := by
  apply poly_eval
  intro t ht i hi
  exact hx i (suppOk_spec hs i (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (digit_le_orAll ht i))))

/-- First and second jets only. Slots 8 and 15 will be recovered from
the two independent linear equations. -/
def lowSlots : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32,
   33, 34, 35, 36, 37, 38]

/-- Product of two single coordinate variables. -/
def pair (i j : ℕ) := mulP (var i) (var j)

def radialTop : CPoly := shiftP 8 0 (addP (pair 5 8) (pair 12 15))
def angularTop : CPoly := shiftP 24 0 (addP (pair 12 8) (negP (pair 5 15)))
def radialRest : CPoly := addP jet_Q2_1 (negP radialTop)
def angularRest : CPoly := addP jet_C_0 (negP angularTop)

theorem radial_low : suppOk lowSlots 39 (orAll radialRest) = true := by decide +kernel
theorem angular_low : suppOk lowSlots 39 (orAll angularRest) = true := by decide +kernel

private theorem val_pair (x : ℕ → ℝ → ℝ) (l : ℝ) (i j : ℕ)
    (h : noCarry (orAll (var i)) (orAll (var j)) = true) :
    val x l (pair i j) = x i l * x j l := by
  rw [← val_var x l i, ← val_var x l j]
  exact eval_mulP _ _ _ h

theorem val_radial (x : ℕ → ℝ → ℝ) (l : ℝ) :
    val x l radialRest = val x l jet_Q2_1 - 8 * (x 5 l * x 8 l + x 12 l * x 15 l) := by
  rw [radialRest, val_addP, val_negP, radialTop, val_shiftP, val_addP,
    val_pair x l 5 8 (by decide +kernel), val_pair x l 12 15 (by decide +kernel)]
  push_cast
  ring

theorem val_angular (x : ℕ → ℝ → ℝ) (l : ℝ) :
    val x l angularRest = val x l jet_C_0 - 24 * (x 12 l * x 8 l - x 5 l * x 15 l) := by
  rw [angularRest, val_addP, val_negP, angularTop, val_shiftP, val_addP, val_negP,
    val_pair x l 12 8 (by decide +kernel), val_pair x l 5 15 (by decide +kernel)]
  push_cast
  ring

end

end QS.ParticularAlg.Rows
