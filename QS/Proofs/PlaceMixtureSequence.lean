module

public import QS.Proofs.PlaceMixturePivot
import QS.Lib.CertSum

/-! A sequence of linear substitutions on vanishing polynomials.
The final comparison allows either sign of each primitive equation.
No selection of a leading coefficient can drop a branch. -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries

open Cert

noncomputable section

def Zero (u : ℕ → ℂ) : List CPoly → Prop
  | [] => True
  | p :: ps => eval u p = 0 ∧ Zero u ps

namespace Pivot

def next (b : Pivot) (q : CPoly) :=
  let d := b.top q
  if d = 0 then q else quotient (b.raw d q)

def valid (b : Pivot) (q : CPoly) :=
  let d := b.top q
  if d = 0 then true else q.all (fun e => b.ok d e.2) && exactScale (b.raw d q)

variable {u : ℕ → ℂ} {b : Pivot} {q : CPoly} {qs : List CPoly}

theorem next_zero (hn : u 3 ≠ 0) (hb : b.good u) (hv : b.valid q = true)
    (hq : eval u q = 0) : eval u (b.next q) = 0 := by
  by_cases hd : b.top q = 0
  · simpa only [next,hd,ite_true] using hq
  simp only [next,valid,hd,ite_false,Bool.and_eq_true] at hv ⊢
  exact divide hn hv.2 (raw_zero hb hv.1 hq)

theorem propagate (hn : u 3 ≠ 0) (hb : b.good u) (hv : qs.all b.valid = true)
    (hq : Zero u qs) : Zero u (qs.map b.next) := by
  induction qs with
  | nil => trivial
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    exact ⟨next_zero hn hb hv.1 hq.1, ih hv.2 hq.2⟩

end Pivot

def same : List CPoly → List CPoly → Bool
  | [],[] => true
  | p::ps,q::qs => (decide (p = q) || decide (p = negP q)) && same ps qs
  | _,_ => false

def run : List ℕ → List CPoly → List CPoly → Bool
  | [],ps,qs => same ps qs
  | i::is,p::ps,qs =>
    let b := Pivot.make i p
    isLinear i p && ps.all b.valid && run is (ps.map b.next) qs
  | _::_,[],_ => false

variable {u : ℕ → ℂ} {ps qs : List CPoly} {is : List ℕ}

theorem same_zero (h : same ps qs = true) (hp : Zero u ps) : Zero u qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [same,Zero]
  | cons p ps ih =>
    cases qs with
    | nil => simp [same] at h
    | cons q qs =>
      simp only [same,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      refine ⟨?_,ih h.2 hp.2⟩
      have hh := hp.1
      rcases h.1 with h|h
      · rwa [h] at hh
      rwa [h,eval_negP,neg_eq_zero] at hh

theorem sound (hn : u 3 ≠ 0) (ht : run is ps qs = true) (hp : Zero u ps) :
    Zero u qs := by
  induction is generalizing ps with
  | nil => exact same_zero ht hp
  | cons i is ih =>
    cases ps with
    | nil => simp [run] at ht
    | cons p ps =>
      simp only [run,Bool.and_eq_true] at ht
      exact ih ht.2 (Pivot.propagate hn (Pivot.make_good ht.1.1 hp.1) ht.1.2 hp.2)

end
end QS.PressurePlace.Pole.HalfSeries
