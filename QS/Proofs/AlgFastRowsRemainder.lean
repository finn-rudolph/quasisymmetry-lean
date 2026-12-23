module

public import QS.Proofs.AlgFastRowsTests
public import QS.Lib.ParticularPlaceCWeight
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Apply the weight bound for the fast branch. At the fast place
x and Y have order at least zero, p has order at least −1 and
each differentiation costs one. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Bridge

open HahnSeries LaurentSeries Cert RowLift PressureRowModel

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ} {J : Set ℝ}
  {w : Frame d s F}

def charge (i : ℕ) := if i = 4 then (0 : ℤ) else PressurePlace.Face.weight 1 1 0 i

def checkWeight := PressurePlace.Face.good charge PressurePlace.Face.flat 4 0

def supportedSlots := [0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,
  19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38]

def allowed := supportedSlots ++ [44,45,46,47]

theorem pilot_slots : suppOk supportedSlots 39 (orAll jet_N_0) = true := by decide +kernel

/-- Only under the conditions on X₂ and U₂ do we ask that L kill
the first two coefficients. -/
def horizontal (w : Frame d s F) := w.U.coeff 2 = 0 ∧ w.L (w.X.coeff 2) = 0

structure Flat (w : Frame d s F) (f : F⸨X⸩) : Prop where
  regular : Regular f
  fixed : horizontal w → ∀ i, i ≤ 1 → w.L (f.coeff i) = 0

namespace Flat

variable {f g : F⸨X⸩}

theorem single {i : ℤ} {x : F} (hi : 0 ≤ i) (hx : w.L x = 0) : Flat w (HahnSeries.single i x) := by
  constructor
  · intro j hj
    rw [coeff_single_of_ne (by omega : j ≠ i)]
  · intro _ j _
    by_cases h : j = i
    · rw [h,coeff_single_same,hx]
    · rw [coeff_single_of_ne h,map_zero]

theorem monomial {i : ℤ} (hi : 0 ≤ i) : Flat w (mon F i) :=
  single hi w.L.map_one_eq_zero

theorem scalar (c : ℂ) : Flat w (algebraMap ℂ F⸨X⸩ c) := by
  rw [constant_map]
  exact single le_rfl (w.L.map_algebraMap _)

theorem int (k : ℤ) : Flat w (k:F⸨X⸩) := by
  simpa only [map_intCast] using scalar (w := w) (k:ℂ)

theorem add (h : Flat w f) (k : Flat w g) : Flat w (f+g) := by
  refine ⟨h.regular.add k.regular,fun a i hi => ?_⟩
  rw [coeff_add,map_add,h.fixed a i hi,k.fixed a i hi,add_zero]

theorem mul (h : Flat w f) (k : Flat w g) : Flat w (f*g) := by
  refine ⟨h.regular.mul k.regular,fun a i hi => ?_⟩
  rw [coeff_mul,map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨r,t⟩ hp
  rw [Finset.mem_antidiagonal] at hp
  have he : r+t = i := hp.2.2
  have hr : 0 ≤ r := le_of_not_gt fun e => hp.1 (h.regular _ e)
  have ht : 0 ≤ t := le_of_not_gt fun e => hp.2.1 (k.regular _ e)
  rw [w.L.leibniz,h.fixed a r (by omega),k.fixed a t (by omega),smul_zero,smul_zero,add_zero]

theorem pow (h : Flat w f) (n : ℕ) : Flat w (f^n) := by
  induction n with
  | zero => rw [pow_zero,← mon_zero]; exact monomial le_rfl
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem next (hv : Flat w w.V) (h : Flat w f) (n : ℕ) :
    Flat w (step w.L w.V n f) := by
  apply hv.mul
  constructor
  · intro i hi
    rw [step_coeff,h.regular _ hi,shift,map_zero,mul_zero,add_zero,neg_zero]
  · intro a i hi
    rw [step_coeff,map_neg,shift_diff,h.fixed a i hi,shift,map_zero,mul_zero,add_zero,neg_zero]

end Flat

end

end QS.ParticularAlg.Fast.Rows.Bridge
