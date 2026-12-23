module

public import QS.Lib.CertPoly

/-! A common guard for bounded and divergent spin. The Y jets have weight one. Each transported
pair of degree j has weight 2j. All remaining slots except k and its inverse have weight zero.
The net k exponent is even and each raw row of degree m has weight at most 2m − 2, before
imposing the vanishing conditions on the lower rows. -/

@[expose] public section

namespace QS.PressurePlace.DiskWeight

open Cert

def spin (q : ℕ) :=
  digit q 12 + digit q 13 + digit q 14 + digit q 15 + digit q 16 + digit q 17 +
  digit q 18 + digit q 43 + digit q 49 + digit q 51 + digit q 53

def first (q : ℕ) := digit q 19 + digit q 20
def second (q : ℕ) := digit q 21 + digit q 22
def thirdOne (q : ℕ) := digit q 23 + digit q 40
def thirdThree (q : ℕ) := digit q 24 + digit q 41
def fourth (q : ℕ) := digit q 61 + digit q 62 + digit q 63 + digit q 64

def total (q : ℕ) :=
  digit q 0 + spin q + 2 * first q + 4 * second q + 6 * (thirdOne q + thirdThree q) + 8 * fourth q

def check (m : ℕ) (p : CPoly) : Bool :=
  p.all fun t => Nat.ble (total t.2) (2 * (m - 1) + digit t.2 1) &&
    Nat.beq (digit t.2 0 % 2) (digit t.2 1 % 2)

theorem weight {m : ℕ} {p : CPoly} (h : check m p = true) {t : ℤ × ℕ} (ht : t ∈ p) :
    total t.2 ≤ 2 * (m - 1) + digit t.2 1 ∧ digit t.2 0 % 2 = digit t.2 1 % 2 := by
  obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t ht)
  exact ⟨Nat.le_of_ble_eq_true hl, Nat.eq_of_beq_eq_true he⟩

end QS.PressurePlace.DiskWeight
