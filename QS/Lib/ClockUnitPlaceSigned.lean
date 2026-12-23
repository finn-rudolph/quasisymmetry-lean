module

public import QS.Lib.ClockUnitPlaceWeight
public import QS.Lib.ClockCurveExclusionShiftRules
import QS.Lib.ClockCurveExclusionLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Substitute Y = j(q-p), q = p-jY, before taking leading terms.
The sign j is local. Both harmonics in degree two remain unrestricted. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Cert Packed Slice

def component (u : Curve) (j : ℂ) := u.p - c j*u.Y

theorem component_mem (u : Curve) (j : ℂ) : component u j ∈ u.E :=
  sub_mem u.state.2.2.2.2.1 (mul_mem (memC u _) u.state.2.2.2.2.2)

variable {j : ℂ}

theorem cj (hj : j^2 = -1) : c j^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]

theorem component_id (u : Curve) (hj : j^2 = -1) :
    u.Y = c j * (component u j - u.p) := by
  unfold component
  linear_combination u.Y * cj hj

theorem signed_iter (u : Curve) (hj : j^2 = -1) (i : ℕ) :
    (derivative ℂ)^[i] u.Y =
      c j * ((derivative ℂ)^[i] (component u j) - (derivative ℂ)^[i] u.p) := by
  induction i with
  | zero => exact component_id u hj
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,derivative_mul,derivative_C,zero_mul,zero_add,map_sub,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

/-- Use the same slot condition on both charts. The certificate checks
that only one of the two seven-slot ranges occurs after substitution. -/
def values (u : Curve) (j : ℂ) (y : Ser) (i : ℕ) :=
  if 12 ≤ i ∧ i < 19 then (derivative ℂ)^[i-12] y else
  if i < 39 then jetVars u.d u.s i else
  if i = 39 then c j else (derivative ℂ)^[i-40] y

def extended (u : Curve) (j : ℂ) (i : ℕ) :=
  if i < 39 then jetVars u.d u.s i else
  if i = 39 then c j else (derivative ℂ)^[i-40] (component u j)

def repl (i : ℕ) : ℕ × Packed :=
  (12+i,times (Packed.v 39) (Packed.plus (Packed.v (40+i)) (Packed.neg (Packed.v (5+i)))))

def substY (l : CPoly) :=
  ((raw l).substs ((List.range 7).map repl)).rewriteAll [Tilt.rj,Tilt.rj,Tilt.rj,Tilt.rj]

def useRow (sign : Bool) (l : CPoly) : Packed :=
  if sign then substY l else raw l

def goodRow (sign : Bool) (l : CPoly) : Bool :=
  Nat.blt (orAll l) (256^39) && (useRow sign l).ok &&
  (if sign then (List.range 7).all (fun i => Nat.beq (digit (orAll (useRow sign l).terms) (12+i)) 0)
    else true)

theorem repl_ok (u : Curve) (hj : j^2 = -1) :
    ∀ z ∈ (List.range 7).map repl, Gives (extended u j) z.2 (extended u j z.1) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have hi' := List.mem_range.mp hi
  have he : extended u j (12+i) =
      extended u j 39 * (extended u j (40+i) + -extended u j (5+i)) := by
    rw [extended,ite_eq_left (by omega : 12+i < 39),jet_Y _ _ i (by omega),
      ← Tilt.taylor_iter,show extended u j 39 = c j from rfl,extended,
      ite_eq_right (by omega : ¬40+i < 39),ite_eq_right (by omega : 40+i ≠ 39),
      show 40+i-40 = i by omega,extended,ite_eq_left (by omega : 5+i < 39),
      jet_p _ _ i (by omega),← Tilt.taylor_iter]
    exact (signed_iter u hj i).trans (by rw [sub_eq_add_neg]; rfl)
  change Gives _ _ (extended u j (12+i))
  rw [he]
  exact (var _ 39).mul ((var _ (40+i)).add (var _ (5+i)).neg)

theorem signed_eval (u : Curve) (hj : j^2 = -1) (l : CPoly) :
    Gives (extended u j) (substY l) (eval (extended u j) l) := by
  have hr : Tilt.rj.Holds (extended u j) := by
    apply Tilt.binary _ (const (-1)) 39 39
    change Gives _ _ (c j*c j)
    rw [← pow_two,cj hj]
    simpa using num (extended u j) (-1)
  exact (substs_val (raw l) (repl_ok u hj)).rewriteAll (by simp [hr])

theorem valid {sign : Bool} (hj : sign = true → j^2 = -1) {l : CPoly}
    (hc : goodRow sign l = true) (hz : eval (jetVars u.d u.s) l = 0) :
    eval (values u j (if sign then component u j else u.Y)) (useRow sign l).terms = 0 := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hl,ho⟩ := Bool.and_eq_true_iff.mp ha
  have hl' : orAll l < 256^39 := by simpa only [Nat.blt_eq] using hl
  have hlt : ∀ i, digit (orAll l) i ≠ 0 → i < 39 := by
    intro i hi
    by_contra! h
    have hh := hl'.trans_le (Nat.pow_le_pow_right (by decide) h)
    exact hi (by simp [digit,Nat.div_eq_of_lt hh])
  cases sign with
  | false =>
    refine (eval_match ?_).trans hz
    intro i hi
    rw [values,ite_eq_left (hlt i hi)]
    split
    · rename_i h
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.1
      rw [jet_Y _ _ n (by omega),← Tilt.taylor_iter,show 12+n-12 = n by omega]
      rfl
    · rfl
  | true =>
    have he : eval (extended u j) l = 0 := by
      refine (eval_match ?_).trans hz
      intro i hi
      rw [extended,ite_eq_left (hlt i hi)]
    refine (eval_match ?_).trans ((signed_eval u (hj rfl) l ho).trans he)
    intro i hi
    rw [values,ite_eq_right]
    · rfl
    · intro h
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.1
      exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp (show (List.range 7).all
        (fun i => Nat.beq (digit (orAll (useRow true l).terms) (12+i)) 0) = true from hb)
          n (List.mem_range.mpr (by omega))))

/-- Verify a specified leading or correction identity, directly from the
packed inputs. The multiplier and all simplification rules are supplied
at the call site. -/
def check (sign low keep : Bool) (P : ℕ → Pair) (R : Weights) (f : Grade → Bool)
    (d : Grade) (l : CPoly) (factor : Form) (rules : List Rule) (goal : Form) :=
  let L := (useRow sign l).terms
  let row := readRow keep P R d L
  goodRow sign l && L.all (test f R d) && row.ok &&
  Packed.check ((times (Slice.Lift.asPacked factor) (if low then row.lo else row.hi)).rewriteAll rules)
    (Slice.Lift.asPacked goal)

theorem Input.checked {sign low : Bool} {P : ℕ → Pair} {R : Weights} {w : Window}
    {X : ℕ → ℂ} {d : Grade} {l : CPoly} {factor goal : Form} {rules : List Rule}
    (h : Input w X P R (values u j (if sign then component u j else u.Y)))
    (hj : sign = true → j^2 = -1) (hr : ∀ r ∈ rules, Rule.Holds r X)
    (hc : check sign low w.keep P R w.allow d l factor rules goal = true)
    (he : eval (jetVars u.d u.s) l = 0) : goal.val X = 0 := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha,ho⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp ha
  have hv := h.row ht ho
  rw [valid hj hs he,zero_mul] at hv
  obtain ⟨hi,hl⟩ := w.unique hv
  let row := readRow w.keep P R d (useRow sign l).terms
  have hh : Gives X (if low then row.lo else row.hi) 0 := by
    intro _
    split
    · exact hl
    · exact hi
  have hm := (((Slice.Lift.embed X factor).mul hh).rewriteAll hr).checked
    (Slice.Lift.embed X goal) hb
  exact hm.symm.trans (mul_zero _)

end

end QS.ClockCurve.Curve.UnitPlace
