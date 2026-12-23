module

public import QS.Proofs.PlaceMixtureLineChart
public import QS.Proofs.PlaceMixtureHalfLower

/-! A higher order test for the linear pole. The Riccati equation solves for V, then Q solves for
X. At the negative square we leave the fifth spin coefficient free and use the C equation as a
compatibility condition. M at order two gives F. The remaining M equations through order eight
suffice in both cases. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Mix.Slope

open Cert Formula Face Rows Spin.Pull Pole.HalfSeries
open Taylor.Bounded (Series)

noncomputable section

def bound : Kind → Bool
  | .ric m | .q m | .c m | .m m => decide (m ≤ 8)
  | _ => true

def row (b : Slope) : Kind → Formula
  | .ric i => rebase b.tag (series.ric i)
  | .q i => rebase b.tag (series.row 4 rowQ i)
  | .c i => rebase b.tag (series.row 5 rowC i)
  | .m i => rebase b.tag (series.row 4 leanM i)
  | .first | .second => b.size

def clean (b : Slope) (k : Kind) :=
  (b.row k).poly.filter (fun t => decide (t.1 ≠ 0))

def moves (b : Slope) (p : CPoly) :=
  let d := Branch.clear p 10 1 (c 1) (c b.den)
  let a := Branch.clear (d.act p) 8 2 (c b.top) (c b.bot)
  [d,a,Partner.fourth (a.act (d.act p))]

def raw (b : Slope) (k : Kind) := applyAll (b.moves (b.clean k)) (b.clean k)

def validate (b : Slope) (k : Kind) :=
  bound k && (b.row k).safe && checked (b.moves (b.clean k)) (b.clean k) &&
    exactScale (b.raw k)

def lower (b : Slope) (k : Kind) := quotient (b.raw k)

variable {b : Slope} {e : ℕ → ℂ} {A : ℂ} {s : Series}

theorem Given.row_zero (h : b.Given e A s) {k : Kind} (hk : bound k = true) :
    (b.row k).val (b.env e A s) = 0 := by
  cases k with
  | first | second => exact h.size
  | ric i =>
    rw [row,rebase_ok,h.tag_ok]
    exact (h.rows i (by simpa [bound] using hk)).1
  | q i =>
    rw [row,rebase_ok,h.tag_ok]
    exact (h.rows i (by simpa [bound] using hk)).2.1
  | c i =>
    rw [row,rebase_ok,h.tag_ok]
    exact (h.rows i (by simpa [bound] using hk)).2.2.1
  | m i =>
    rw [row,rebase_ok,h.tag_ok]
    exact (h.rows i (by simpa [bound] using hk)).2.2.2

theorem Given.good (h : b.Given e A s) (P : CPoly) :
    ∀ c ∈ b.moves P, Move.Good (b.env e A s) c := by
  intro c hc
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · change ((b.den:ℂ)⁻¹)^1 * (b.den:ℂ) = ((1:ℤ):ℂ) ∧ (b.den:ℂ)⁻¹ * b.den = 1
    simp [b.denom]
  · change A^2 * (b.bot:ℂ) = b.top ∧ A*A⁻¹ = 1
    exact ⟨h.sq,mul_inv_cancel₀ h.na⟩
  change e 2^4 * ((1:ℤ):ℂ) = e 2^4 ∧ e 2*e 3 = 1
  simp [h.inv]

theorem Given.nn (h : b.Given e A s) : b.env e A s 3 ≠ 0 :=
  pow_ne_zero _ (left_ne_zero_of_mul_eq_one h.inv)

theorem Given.lower_zero (h : b.Given e A s) {k : Kind} (hv : b.validate k = true) :
    eval (b.env e A s) (b.lower k) = 0 := by
  simp only [validate,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hk,hs⟩,ht⟩,hc⟩ := hv
  apply divide h.nn hc
  apply reduce_zero (h.good _) ht
  rw [clean,Branch.drop_zero,eval_poly _ hs]
  exact h.row_zero hk

theorem Given.all_zero (h : b.Given e A s) {l : List Kind}
    (hv : l.all b.validate = true) : Zero (b.env e A s) (l.map b.lower) := by
  induction l with
  | nil => trivial
  | cons k l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    exact ⟨h.lower_zero hv.1,ih hv.2⟩

def column (b : Slope) (i : ℕ) : List (ℕ × Kind) :=
  [(4*i+14,.ric i),(4*i+13,.q i)] ++
    (if b = .left ∧ i = 5 then [] else [(4*i+15,Kind.c i)])

def schedule (b : Slope) :=
  (List.range 8).flatMap (fun i => b.column (i+1)) ++ [(4,Kind.m 2),(3,Kind.first)]

def finish : Slope → List Kind
  | .left => [.m 4,.c 5,.m 6,.m 8]
  | .right => [.m 4,.m 6,.m 8]

def allRows (b : Slope) := b.schedule.map Prod.snd ++ b.finish

def test (b : Slope) (target : List CPoly) :=
  b.allRows.all b.validate && run (b.schedule.map Prod.fst) (b.allRows.map b.lower) target

theorem Given.test_zero {target : List CPoly} (h : b.Given e A s)
    (ht : b.test target = true) : Zero (b.env e A s) target := by
  rw [test,Bool.and_eq_true] at ht
  exact sound h.nn ht.2 (h.all_zero ht.1)

/-- The right chart has a common linear factor after the last substitution.
Its vanishing would force n⁴ = 0 by the size equation. -/
def guarded (p : CPoly) := mulP guard.poly p

theorem Given.guard_ne (h : right.Given e A s) : guard.val (right.env e A s) ≠ 0 := by
  intro he
  have hh := h.size
  rw [Slope.size,val,val_sc,val,val_sc,val,he,zero_mul,mul_zero,add_zero] at hh
  replace hh := (mul_eq_zero.mp hh).resolve_left (by norm_num)
  exact h.nn hh

theorem Given.unguard (h : right.Given e A s) {p : CPoly}
    (hc : noCarry (orAll guard.poly) (orAll p) = true)
    (hp : eval (right.env e A s) (guarded p) = 0) : eval (right.env e A s) p = 0 := by
  rw [guarded,eval_mulP _ _ _ hc,eval_poly _ (by decide +kernel : guard.safe = true)] at hp
  exact (mul_eq_zero.mp hp).resolve_left h.guard_ne

end
end QS.PressurePlace.LiftJet.Line.Mix.Slope
