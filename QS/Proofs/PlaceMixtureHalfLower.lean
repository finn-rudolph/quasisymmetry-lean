module

public import QS.Proofs.PlaceMixturePartner

/-! Reduction of the scaled equations for the half-speed test. Use all Taylor
slots in z = 1/k including the odd slots. Convert numeric fractions,
j² = −1 and n⁴ = N by the Laurent substitution lemma used at spin poles. -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries

open Cert Formula Face LiftJet Line Taylor.Bounded Spin.Pull

noncomputable section

inductive Kind where
  | ric (m : ℕ)
  | q (m : ℕ)
  | c (m : ℕ)
  | m (n : ℕ)
  | first
  | second

namespace Partner

def zeroTest : Kind → Bool
  | .ric m | .q m | .c m | .m m => decide (m ≤ 10)
  | _ => true

def row (b : Partner) : Kind → Formula
  | .ric m => rebase b.tag (formal.ric m)
  | .q m => rebase b.tag (formal.row 2 rowQ m)
  | .c m => rebase b.tag (formal.row 2 rowC m)
  | .m n => rebase b.tag (formal.row 2 cleanM n)
  | .first => b.J₀
  | .second => b.J₁

def clean (b : Partner) (k : Kind) :=
  (b.row k).poly.filter (fun t => decide (t.1 ≠ 0))

/-- Align exponents modulo four, including a possible positive minimum. -/
def fourth (p : CPoly) :=
  let s := p.foldr (fun (t : ℤ × ℕ) w => max w (digit t.2 7 - digit t.2 6)) 0
  let m := (p.headD (0,0)).2
  let u := s + (digit m 7 + 4 - (digit m 6 + s)%4)%4
  let r : Move := ⟨6,7,4,u,0,x 3,c 1⟩
  {r with top := p.foldr (fun (t : ℤ × ℕ) w => max w (r.order t.2)) 0}

def moves (b : Partner) (p : CPoly) :=
  let s := Branch.clear p 10 1 (c 1) (c b.den)
  let j := Branch.clear (s.act p) 8 2 (c (-1)) (c 1)
  [s,j,fourth (j.act (s.act p))]

def raw (b : Partner) (k : Kind) := applyAll (b.moves (b.clean k)) (b.clean k)

def validate (b : Partner) (k : Kind) :=
  zeroTest k && (b.row k).safe && checked (b.moves (b.clean k)) (b.clean k) &&
    exactScale (b.raw k)

def lower (b : Partner) (k : Kind) := quotient (b.raw k)

variable {b : Partner} {e : ℕ → ℂ} {j t L : ℂ} {s : Series} {p : PressureProfiles}

theorem Given.row_zero (h : b.Given p e j t L s) {k : Kind} (hk : zeroTest k = true) :
    (b.row k).val (b.env e j t L s) = 0 := by
  cases k with
  | first => exact h.first
  | second => exact h.second
  | ric i =>
    rw [row,rebase_ok,tag_ok h.jet h.profile]
    exact (h.jet.rows i (by simpa [zeroTest] using hk)).1
  | q i =>
    rw [row,rebase_ok,tag_ok h.jet h.profile]
    exact (h.jet.rows i (by simpa [zeroTest] using hk)).2.1
  | c i =>
    rw [row,rebase_ok,tag_ok h.jet h.profile]
    exact (h.jet.rows i (by simpa [zeroTest] using hk)).2.2.1
  | m i =>
    rw [row,rebase_ok,tag_ok h.jet h.profile]
    exact (h.jet.rows i (by simpa [zeroTest] using hk)).2.2.2

theorem Given.good (h : b.Given p e j t L s) (P : CPoly) :
    ∀ c ∈ b.moves P, Move.Good (b.env e j t L s) c := by
  have hj : j ≠ 0 := by intro hh; have := h.jet.hj; rw [hh] at this; norm_num at this
  intro c hc
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · change ((b.den:ℂ)⁻¹)^1 * (b.den:ℂ) = ((1:ℤ):ℂ) ∧ (b.den:ℂ)⁻¹ * b.den = 1
    simp [b.denom]
  · change j^2 * ((1:ℤ):ℂ) = ((-1:ℤ):ℂ) ∧ j*j⁻¹ = 1
    simp [hj,h.jet.hj]
  change e 2^4 * ((1:ℤ):ℂ) = e 2^4 ∧ e 2*e 3 = 1
  simp [h.jet.inv]

theorem Given.nn (h : b.Given p e j t L s) : b.env e j t L s 3 ≠ 0 :=
  pow_ne_zero _ (left_ne_zero_of_mul_eq_one h.jet.inv)

theorem Given.lower_zero (h : b.Given p e j t L s) {k : Kind} (hv : b.validate k = true) :
    eval (b.env e j t L s) (b.lower k) = 0 := by
  simp only [validate,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hk,hs⟩,ht⟩,hc⟩ := hv
  apply divide h.nn hc
  apply reduce_zero (h.good _) ht
  rw [clean,Branch.drop_zero,eval_poly _ hs]
  exact h.row_zero hk

theorem Given.all_zero (h : b.Given p e j t L s) {l : List Kind}
    (hv : l.all b.validate = true) : Zero (b.env e j t L s) (l.map b.lower) := by
  induction l with
  | nil => trivial
  | cons k l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    exact ⟨h.lower_zero hv.1,ih hv.2⟩

end Partner
end
end QS.PressurePlace.Pole.HalfSeries
