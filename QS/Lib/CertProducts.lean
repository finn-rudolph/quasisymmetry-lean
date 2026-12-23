module

public import QS.Lib.CertCheck
public import QS.Lib.PressureInputTable
import QS.Lib.CertSum

/-! A kernel check for a sum of products of certificate polynomials, reduced modulo the two unit
pairs `x 0 · x 1 = 1` and `x 2 · x 3 = 1` (`QS.PressureInput.redP`).

`checkProducts ts P = true` says that `∑_t ∏_{p ∈ t} p = P` after the reduction. Every product is
formed by the kernel with the carry check of `mulP`. Both the conversion steps in
`QS.Lib.CertStep` and the fifth-order contractions in `QS.Proofs.FifthArithmetic` use this check. -/

@[expose] public section

namespace QS.Products

open QS.Cert QS.PressureInput

noncomputable section

/-- The number of terms. -/
def lenP (p : CPoly) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ r => Nat.succ r) p

/-- `p * q` with the carry check, the shorter operand outer: `mulP` makes one shifted copy of its second
operand per term of its first and adds the copies in a balanced sum. -/
def mulO (p q : CPoly) : Option CPoly :=
  bif Nat.ble (lenP p) (lenP q) then (bif noCarry (orAll p) (orAll q) then some (mulP p q) else none)
  else (bif noCarry (orAll q) (orAll p) then some (mulP q p) else none)

/-- The product of a list of polynomials from the right, or `none` if a carry check fails. -/
def prodO (ps : List CPoly) : Option CPoly :=
  List.rec (motive := fun _ => Option CPoly) (some [(1, 0)])
    (fun p _ r => Option.rec (motive := fun _ => Option CPoly) none (fun q => mulO p q) r) ps

/-- All products, or `none`. -/
def prodsO (ts : List (List CPoly)) : Option (List CPoly) :=
  List.rec (motive := fun _ => Option (List CPoly)) (some [])
    (fun t _ r => Option.rec (motive := fun _ => Option (List CPoly)) none
      (fun q => Option.rec (motive := fun _ => Option (List CPoly)) none (fun qs => some (q :: qs)) r)
      (prodO t)) ts

/-- **The check.** The reduced sum of all products minus `P` is empty. -/
def checkProducts (ts : List (List CPoly)) (P : CPoly) : Bool :=
  Option.rec (motive := fun _ => Bool) false
    (fun qs => isNil (redP (addP (sumAll qs) (negP P)))) (prodsO ts)

end

section Sound

variable (y : ℕ → ℝ)

private theorem mulO_sound (p q s : CPoly) (h : mulO p q = some s) : eval y s = eval y p * eval y q := by
  unfold mulO at h
  cases hl : Nat.ble (lenP p) (lenP q) <;> rw [hl] at h
  · cases hc : noCarry (orAll q) (orAll p)
    · simp [hc] at h
    · simp only [hc, Bool.cond_true, Bool.cond_false, Option.some.injEq] at h
      subst h
      rw [eval_mulP y q p hc, mul_comm]
  · cases hc : noCarry (orAll p) (orAll q)
    · simp [hc] at h
    · simp only [hc, Bool.cond_true, Option.some.injEq] at h
      subst h
      exact eval_mulP y p q hc

private theorem prodO_sound : ∀ (ps : List CPoly) (q : CPoly), prodO ps = some q →
    eval y q = (ps.map (eval y)).prod := by
  intro ps
  induction ps with
  | nil =>
    intro q h
    have h' : some [((1 : ℤ), 0)] = some q := h
    cases h'
    simp [eval, mono]
  | cons p ps ih =>
    intro q h
    change Option.rec (motive := fun _ => Option CPoly) none (fun q => mulO p q) (prodO ps) = some q at h
    cases hr : prodO ps with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some r =>
      rw [hr] at h
      rw [mulO_sound y p r q h, ih r hr, List.map_cons, List.prod_cons]

private theorem prodsO_sound : ∀ (ts : List (List CPoly)) (qs : List CPoly), prodsO ts = some qs →
    sumEval y qs = (ts.map fun t => (t.map (eval y)).prod).sum := by
  intro ts
  induction ts with
  | nil =>
    intro qs h
    have h' : some [] = some qs := h
    cases h'
    simp
  | cons t ts ih =>
    intro qs h
    change Option.rec (motive := fun _ => Option (List CPoly)) none
      (fun q => Option.rec (motive := fun _ => Option (List CPoly)) none (fun qs => some (q :: qs))
        (prodsO ts)) (prodO t) = some qs at h
    cases hp : prodO t with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some q =>
      rw [hp] at h
      cases hs : prodsO ts with
      | none => rw [hs] at h; exact absurd h (by simp)
      | some rs =>
        rw [hs] at h
        have h' : some (q :: rs) = some qs := h
        cases h'
        rw [sumEval_cons, ih rs hs, prodO_sound y t q hp, List.map_cons, List.sum_cons]

/-- **Soundness.** At values with `y 0 · y 1 = 1` and `y 2 · y 3 = 1`, the products sum to `P`. -/
theorem checkProducts_sound (ts : List (List CPoly)) (P : CPoly) (h : checkProducts ts P = true)
    (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1) :
    (ts.map fun t => (t.map (eval y)).prod).sum = eval y P := by
  change Option.rec (motive := fun _ => Bool) false
    (fun qs => isNil (redP (addP (sumAll qs) (negP P)))) (prodsO ts) = true at h
  cases hs : prodsO ts with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some qs =>
    rw [hs] at h
    have hz := congrArg (eval y) (isNil_eq_true h)
    have hv := val_redP (x := fun k _ => y k) (l := 0) ⟨h01, h23⟩ (addP (sumAll qs) (negP P))
    change eval y (redP _) = eval y (addP (sumAll qs) (negP P)) at hv
    rw [hv, eval_nil, eval_addP, eval_sumAll, eval_negP, prodsO_sound y ts qs hs] at hz
    linarith

end Sound

end QS.Products
