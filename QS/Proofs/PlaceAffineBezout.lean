module

public import QS.Proofs.PlaceAffinePoly
public import QS.Data.PlaceAffine
import QS.Lib.CertSum

/-! Final scalar comparisons in the two affine tests. In place of successive resultants use one
integer Bézout identity in each branch. Linear algebra gives the multipliers in
`QS.Data.PlaceAffine`. The kernel checks the entire identity and the nonzero right side. The
connection to the pullback of each actual row is checked in `PlaceAffineChecks`. -/

@[expose] public section

namespace QS.PressurePlace.Affine

open Cert Data

noncomputable section

def reproduces (ps : List Poly) (rows : List CPoly) : Bool :=
  ps.all Poly.ok && decide (ps.map Poly.tab = rows)

def bezout (rows mults : List CPoly) (n : ℕ) :=
  decide (n ≠ 0) && checkSum (([(1, 0)], [(-(n : ℤ), 0)]) :: rows.zip mults)

theorem inconsistent {u : ℕ → ℂ} {ps : List Poly} {rows mults : List CPoly} {n : ℕ}
    (h : ∀ p ∈ ps, p.Represents u 0) (hr : reproduces ps rows = true)
    (hb : bezout rows mults n = true) : False := by
  simp only [reproduces, Bool.and_eq_true, decide_eq_true_eq] at hr
  simp only [bezout, Bool.and_eq_true, decide_eq_true_eq] at hb
  have he := checkSum_sound u _ hb.2
  have hz : ((rows.zip mults).map fun c => eval u c.1 * eval u c.2).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.mp hx
    have ha := (List.of_mem_zip hp).1
    rw [← hr.2] at ha
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp ha
    exact mul_eq_zero_of_left (h p hm (List.all_eq_true.mp hr.1 p hm)) _
  rw [List.map_cons, List.sum_cons, hz] at he
  simp [mono_zero, hb.1] at he

theorem negative_cert : bezout Negative.rows Negative.multipliers Negative.constant = true := by
  decide +kernel

theorem positive_cert : bezout Positive.rows Positive.multipliers Positive.constant = true := by
  decide +kernel

theorem single_cert : bezout Single.rows Single.multipliers Single.constant = true := by
  decide +kernel

end

end QS.PressurePlace.Affine
