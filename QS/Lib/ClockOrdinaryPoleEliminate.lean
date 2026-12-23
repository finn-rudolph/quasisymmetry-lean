module

public import QS.Lib.ActiveClockFieldRewrite
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fraction-free elimination on existing packed rows. Every operation
sends equations to equations. Scalar pivots generate substitution
rules. Polynomial pivots are used only by cross multiplication. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole.Eliminate

open ActiveClock Cert Packed

noncomputable section

def Root (z : ℕ → ℂ) (p : Packed) := Gives z p 0
def Valid (z : ℕ → ℂ) (rs : List Rule) := ∀ r ∈ rs, Rule.Holds r z

variable {z : ℕ → ℂ} {p q : Packed} {r : Rule} {rs : List Rule}

theorem Root.add (hp : Root z p) (hq : Root z q) : Root z (p.plus q) := by
  unfold Root
  simpa only [zero_add] using Gives.add hp hq

theorem Root.sub (hp : Root z p) (hq : Root z q) : Root z (p.plus q.neg) := by
  unfold Root
  simpa only [neg_zero,zero_add] using Gives.add hp (Gives.neg hq)

theorem Root.mul (hp : Root z p) (q : Packed) : Root z (q.times p) := by
  have hh : Gives z q (q.val z) := fun _ => rfl
  unfold Root
  simpa only [mul_zero] using hh.mul hp

/-- Drop common content. The partition is checked, so this needs
no correctness theorem about the algorithm used to choose d. -/
def compress (p : Packed) : Packed :=
  let d : ℤ := (p.terms.foldl (fun g t => Nat.gcd g t.1.natAbs) (0:ℕ) : ℕ)
  let t := partitionTerms ⟨d,[],raw []⟩ p.terms
  if d = 0 ∨ t.1 ≠ [] then p else ⟨t.2,p.ok⟩

theorem Root.compress (hp : Root z p) : Root z (compress p) := by
  unfold Eliminate.compress
  dsimp only
  split
  · exact hp
  rename_i h
  obtain ⟨hd,hs⟩ := not_or.mp h
  intro ho
  have hh := partition_sound
    ⟨(p.terms.foldl (fun g t => Nat.gcd g t.1.natAbs) (0:ℕ) : ℕ),[],raw []⟩ z p.terms
  have hz : eval z p.terms = 0 := hp ho
  rw [not_not.mp hs,eval_nil,zero_add,hz] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact Int.cast_ne_zero.mpr hd)

def clean (p : Packed) := compress (p.plus p)

theorem Root.clean (hp : Root z p) : Root z (clean p) := (hp.add hp).compress

/-- Extract a constant pivot in front of one monomial. -/
def solve (ids : List ℕ) (p : Packed) : Rule :=
  let t := partitionTerms ⟨1,ids,raw []⟩ p.terms
  match t.2 with
  | [(c,0)] => ⟨c,ids,⟨negP t.1,p.ok⟩⟩
  | _ => ⟨1,ids,⟨[],false⟩⟩

theorem Root.solve (hp : Root z p) (ids : List ℕ) : (solve ids p).Holds z := by
  have hh := partition_sound ⟨1,ids,raw []⟩ z p.terms
  unfold Eliminate.solve
  dsimp only
  split
  next c he =>
    intro ho
    have hz : eval z p.terms = 0 := hp ho
    rw [he,eval_cons,eval_nil,hz] at hh
    simp only [mono_zero,Int.cast_one,one_mul,mul_one,add_zero] at hh
    change eval z (negP _) = (c:ℂ)*(ids.map z).prod
    rw [eval_negP]
    linear_combination -hh
  · intro ho
    exact (Bool.false_ne_true ho).elim

/-- Scale by the pivot before each replacement. A bound on the
number of passes only affects the completeness of the check. -/
def applyRule (r : Rule) (p : Packed) : ℕ → Packed
  | 0 => p
  | j+1 =>
    if p.terms.any (fun t => (strip r.ids t.2).isSome) then
      applyRule r (((const r.c).times p).rewriteBy r) j
    else p

theorem Root.applyRule (hp : Root z p) (hr : r.Holds z) (n : ℕ) :
    Root z (applyRule r p n) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [Eliminate.applyRule]
    split
    · exact ih (Gives.rewriteBy (hp.mul _) hr)
    exact hp

def applyRules (p : Packed) (rs : List Rule) : Packed :=
  rs.foldl (fun a r => applyRule r a 32) p

theorem Root.applyRules (hp : Root z p) (hr : Valid z rs) : Root z (applyRules p rs) := by
  induction rs generalizing p with
  | nil => exact hp
  | cons r rs ih =>
    exact ih (hp.applyRule (hr r List.mem_cons_self) 32)
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))

theorem Valid.append {ss : List Rule} (hr : Valid z rs) (hs : Valid z ss) :
    Valid z (rs ++ ss) := by
  intro e he
  exact (List.mem_append.mp he).elim (hr e) (hs e)

theorem Valid.single (hr : r.Holds z) : Valid z [r] := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact hr

/-- If p = a + m b and q = c + m d, return b c − d a.
Neither pivot needs to be invertible. -/
def cross (ids : List ℕ) (p q : Packed) : Packed :=
  let r : Rule := ⟨1,ids,raw []⟩
  let a := partitionTerms r p.terms
  let b := partitionTerms r q.terms
  let t := ((raw a.2).times (raw b.1)).plus ((raw b.2).times (raw a.1)).neg
  clean ⟨t.terms,p.ok && q.ok && t.ok⟩

theorem Root.cross (hp : Root z p) (hq : Root z q) (ids : List ℕ) :
    Root z (cross ids p q) := by
  apply Root.clean
  intro ho
  obtain ⟨hab,ht⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  let r : Rule := ⟨1,ids,raw []⟩
  let a := partitionTerms r p.terms
  let b := partitionTerms r q.terms
  have rawEq (l : CPoly) : Gives z (raw l) (eval z l) := fun _ => rfl
  have eq := (Gives.add ((rawEq a.2).mul (rawEq b.1))
    (Gives.neg ((rawEq b.2).mul (rawEq a.1)))) ht
  apply eq.trans
  have he : eval z a.1 + ((r.c:ℂ)*(r.ids.map z).prod)*eval z a.2 = 0 :=
    (partition_sound r z p.terms).trans (hp ha)
  have he' : eval z b.1 + ((r.c:ℂ)*(r.ids.map z).prod)*eval z b.2 = 0 :=
    (partition_sound r z q.terms).trans (hq hb)
  linear_combination eval z a.2 * he' - eval z b.2 * he

def reduceDegree (ids : List ℕ) (p : Packed) (q : Packed) : ℕ → Packed
  | 0 => q
  | n+1 => cross ids p (reduceDegree ids p q n)

theorem Root.reduceDegree (hp : Root z p) (hq : Root z q) (ids : List ℕ) (n : ℕ) :
    Root z (reduceDegree ids p q n) := by
  induction n with
  | zero => exact hq
  | succ n ih => exact hp.cross ih ids

/-- Pseudo-remainders at consecutive degrees in one variable. -/
def descend (i : ℕ) (p q : Packed) : ℕ → Packed
  | 0 => p
  | d+1 => descend i (reduceDegree (List.replicate (d+1) i) p q 2) p d

theorem Root.descend (hp : Root z p) (hq : Root z q) (i d : ℕ) :
    Root z (descend i p q d) := by
  induction d generalizing p q with
  | zero => exact hp
  | succ d ih => exact ih (hp.reduceDegree hq _ _) hp

def absurdity (p : Packed) : Bool :=
  p.ok && match p.terms with
    | [(c,0)] => !(c == 0)
    | _ => false

theorem Root.false_of (hp : Root z p) (hh : absurdity p = true) : False := by
  obtain ⟨ho,he⟩ := Bool.and_eq_true_iff.mp hh
  have hv : eval z p.terms = 0 := hp ho
  split at he
  next c hc =>
    rw [hc,eval_cons,eval_nil] at hv
    simp only [mono_zero,mul_one,add_zero,Int.cast_eq_zero] at hv
    subst c
    contradiction
  contradiction

end

end QS.ClockCurve.Curve.OrdinaryPole.Eliminate
