module

public import QS.Data.RowLiftJetQ2
public import QS.Lib.CertDeriv
public import QS.Lib.PressureRowModel
public import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two polynomial differentials of Q₂

With Y fixed and Riccati substituted, take the partial derivative in x.
Slot 8 (unused by Q₂) holds c = Dx − x². The third partial is −192(p − x).
For the second partial at x = 0 vary Y, with slot 9 holding ∂c/∂Y.
This second differentiation twice gives −16, even for constant curvature.
These are polynomial derivatives, distinct from the arclength derivative.
-/

@[expose] public section

namespace QS.ActiveClock

open Cert RowLift PressureRowModel

noncomputable section

def dxComps : List (ℕ × CPoly) :=
  [(4, [(1, 0)]), (5, [(1, 0)]), (6, [(2, 256 ^ 4)]),
    (7, [(6, 256 ^ 4 + 256 ^ 4), (2, 256 ^ 8)])]

def dyComps : List (ℕ × CPoly) :=
  [(6, [(1, 256 ^ 9)]), (8, [(1, 256 ^ 9)]), (12, [(1, 0)])]

def qx : CPoly := derivD 0 0 dxComps jet_Q2_0
def qxx : CPoly := derivD 0 0 dxComps qx
def qxxy : CPoly := derivD 0 0 dyComps qxx

theorem dx_checks : checkDeriv 0 0 dxComps jet_Q2_0 qx = true ∧
    checkDeriv 0 0 dxComps qx qxx = true ∧
    checkDeriv 0 0 dxComps qxx [(192, 256 ^ 4), (-192, 256 ^ 5)] = true := by
  decide +kernel

theorem dy_checks : checkDeriv 0 0 dyComps qxx qxxy = true ∧
    checkDeriv 0 0 dyComps qxxy [(-16, 0)] = true := by
  decide +kernel

variable {R : Type*} [CommRing R]

theorem eval_match {p : CPoly} {x y : ℕ → R}
    (h : ∀ i, digit (orAll p) i ≠ 0 → x i = y i) : eval x p = eval y p := by
  unfold Cert.eval
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : digit t.2 i = 0
  · rw [hi, pow_zero, pow_zero]
  rw [h i (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (digit_le_orAll ht i)))]

theorem diff_zero {p q : CPoly} {cs : List (ℕ × CPoly)}
    (h : checkDeriv 0 0 cs p q = true)
    {x : ℕ → Polynomial R}
    (hf : ∀ c ∈ cs, eval x c.2 = Polynomial.derivative (x c.1))
    (hz : ∀ i, i ∉ cs.map Prod.fst → Polynomial.derivative (x i) = 0)
    (he : eval x p = 0) : eval x q = 0 := by
  rw [checkDeriv_sound 0 0 cs p q h x (Polynomial.derivative'.restrictScalars ℤ) ?_ hz,
    he, map_zero, mul_zero, mul_zero, zero_mul, sub_zero]
  intro c hc
  rw [show dropVar 0 c.1 = 0 by simp [dropVar, digit_zero_left], mono_zero, one_mul]
  exact hf c hc

open Polynomial

def xLift (v : ℕ → R) (i : ℕ) : R[X] :=
  match i with
  | 4 => X
  | 5 => C (v 5) + X
  | 6 => C (v 6) + X ^ 2
  | 7 => C (v 7) + 2 * X * (X ^ 2 + C (v 8))
  | _ => C (v i)

def yLift (v : ℕ → R) (i : ℕ) : R[X] :=
  match i with
  | 6 => C (v 6) + C (v 9) * X
  | 8 => C (v 8) + C (v 9) * X
  | 12 => X
  | _ => C (v i)

theorem x_diff {p q : CPoly} (v : ℕ → R) (h : checkDeriv 0 0 dxComps p q = true)
    (he : Cert.eval (xLift v) p = 0) : Cert.eval (xLift v) q = 0 := by
  refine diff_zero h ?_ ?_ he
  · intro c hc
    simp only [dxComps, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [Cert.eval_cons, Cert.eval_nil, mono_zero, mono_add_unit _ _ _
        (by decide : digit (256 ^ 4) 4 < 255), mono_unit] <;>
      norm_num [xLift, derivative_mul, C_ofNat]
    ring
  · intro i hi
    simp [dxComps] at hi
    unfold xLift
    split <;> first | omega | exact derivative_C

theorem y_diff {p q : CPoly} (v : ℕ → R) (h : checkDeriv 0 0 dyComps p q = true)
    (he : Cert.eval (yLift v) p = 0) : Cert.eval (yLift v) q = 0 := by
  refine diff_zero h ?_ ?_ he
  · intro c hc
    simp only [dyComps, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp only [Cert.eval_cons, Cert.eval_nil, mono_zero, mono_unit] <;>
      norm_num [yLift, derivative_mul]
  · intro i hi
    simp [dyComps] at hi
    unfold yLift
    split <;> first | omega | exact derivative_C

variable {F : Type*} [Field F] [CharZero F]

theorem x_result (v : ℕ → F) (hv : v 4 = 0) (h : Cert.eval (xLift v) jet_Q2_0 = 0) :
    v 5 = 0 ∧ Cert.eval v qxx = 0 := by
  have h₂ := x_diff v dx_checks.2.1 (x_diff v dx_checks.1 h)
  have h₃ := x_diff v dx_checks.2.2 h₂
  have h0 : (fun i => evalRingHom (0 : F) (xLift v i)) = v := by
    funext i
    change Polynomial.eval 0 (xLift v i) = v i
    unfold xLift
    split <;> simp [hv]
  have hA := congrArg (evalRingHom (0 : F)) h₃
  have hB := congrArg (evalRingHom (0 : F)) h₂
  rw [map_eval, h0, map_zero] at hA hB
  simp only [Cert.eval_cons, Cert.eval_nil, mono_unit, hv] at hA
  norm_num at hA
  exact ⟨hA, hB⟩

theorem y_result (v : ℕ → F) (h : Cert.eval (yLift v) qxx = 0) : False := by
  have h' := y_diff v dy_checks.2 (y_diff v dy_checks.1 h)
  norm_num [Cert.eval_cons, Cert.eval_nil, mono_zero] at h'

end

end QS.ActiveClock
