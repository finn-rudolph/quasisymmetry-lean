module

public import QS.Lib.CertSum
import QS.Lib.CertUnit
import QS.Lib.CertDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! **Laurent elimination of the guards.** Direct certificates check
`Σ mᵢ Jᵢ = g₁ (x_k x_ki - 1) + g₂ (x_nu x_ni - 1)` with large guard multipliers `g₁, g₂` (for
row `N`: 10,308 and 3,311 terms, more than half of the product terms). Here the kernel instead
substitutes `x_ki = x_k⁻¹` and `x_ni = x_nu⁻¹` in every factor and clears the denominators by
a common power `x_k ^ S x_nu ^ T`. Under the guards nothing changes, and the transformed
identity holds exactly, so the guard pairs disappear.

- `elimCode ui uj S m` (with `ui = 256 ^ i`, `uj = 256 ^ j`): remove `c = min (b, S)` factors
  `x j` of the monomial `m` (`b` its digit `j`) and add `S - c` factors `x i`. If
  `x i x j = 1` and digit `i` plus `S` stays below 256, its monomial is `x i ^ S` times the
  monomial of `m` (`mono_elimCode`), whatever `b` is. Only if `b ≤ S` is `x j` gone; otherwise
  the final sum simply fails to cancel.
- `lauCode`: both substitutions; `lauQ` on every code; `lauSort` the same fused with an
  insertion sort (substitution keeps the order of the high digits, so a sorted jet stays
  nearly sorted and insertion from the right is nearly linear).
- `lauBound`: the overflow bound, read off the bitwise or of the codes (`orAll`).
- `checkLaurent ik iki inu ini S T cs`: for pairs `((a, b), q, p)`, the bounds, and `checkSum`
  of the pairs `(q with shifts (a, b), p with shifts (S - a, T - b), sorted)`.
- `checkLaurent_sound`: if it passes and `x ik x iki = 1`, `x inu x ini = 1`, then
  `Σ eval q * eval p = 0`.

Everything else (merge, products, carry checks) uses the same checker (`QS.Lib.CertCheck`,
`QS.Lib.CertSum`). -/

@[expose] public section

namespace QS.RowLiftAlt

open QS.Cert

noncomputable section

/-- The code `m` with `c = min (b, S)` factors of variable `j` removed and `S - c` factors of variable `i`
added, for `ui = 256 ^ i`, `uj = 256 ^ j` and `b` the digit `j` of `m`. -/
def elimCode (ui uj S m : ℕ) : ℕ :=
  Nat.add
    (Nat.sub m (Nat.mul (Nat.sub (Nat.mod (Nat.div m uj) 256) (Nat.sub (Nat.mod (Nat.div m uj) 256) S)) uj))
    (Nat.mul (Nat.sub S (Nat.sub (Nat.mod (Nat.div m uj) 256) (Nat.sub (Nat.mod (Nat.div m uj) 256) S))) ui)

/-- Both substitutions: `x iki = x ik⁻¹` with shift `a`, then `x ini = x inu⁻¹` with shift `b`. -/
def lauCode (ik iki inu ini a b m : ℕ) : ℕ :=
  elimCode (Nat.pow 256 inu) (Nat.pow 256 ini) b (elimCode (Nat.pow 256 ik) (Nat.pow 256 iki) a m)

/-- `lauCode` on every code of `p` (for a first factor, whose order does not matter). -/
def lauQ (ik iki inu ini a b : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ r => (t.1, lauCode ik iki inu ini a b t.2) :: r) p

/-- `lauCode` on every code of `p`, inserted from the right into a sorted list with merging. -/
def lauSort (ik iki inu ini a b : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ r => addAux (t.1, lauCode ik iki inu ini a b t.2) (fun ys => ys) r) p

/-- `true` iff digit `ik` of `o` plus `a` and digit `inu` of `o` plus `b` are below 256. -/
def lauBound (ik inu a b o : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mod (Nat.div o (Nat.pow 256 ik)) 256) a) 256 &&
    Nat.blt (Nat.add (Nat.mod (Nat.div o (Nat.pow 256 inu)) 256) b) 256

/-- The transformed pairs: the first factor with shifts `(a, b)`, the second, sorted, with `(S - a, T - b)`. -/
def lauPairs (ik iki inu ini S T : ℕ) (cs : List ((ℕ × ℕ) × CPoly × CPoly)) : List (CPoly × CPoly) :=
  List.rec (motive := fun _ => List (CPoly × CPoly)) []
    (fun c _ r => (lauQ ik iki inu ini c.1.1 c.1.2 c.2.1,
      lauSort ik iki inu ini (Nat.sub S c.1.1) (Nat.sub T c.1.2) c.2.2) :: r) cs

/-- The bounds of every pair. -/
def lauAllOk (ik inu S T : ℕ) (cs : List ((ℕ × ℕ) × CPoly × CPoly)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun c _ r => Nat.ble c.1.1 S && Nat.ble c.1.2 T && lauBound ik inu S T (orAll c.2.1) &&
      lauBound ik inu S T (orAll c.2.2) && r) cs

/-- **The Laurent check.** The bounds hold and the transformed products sum to zero. -/
def checkLaurent (ik iki inu ini S T : ℕ) (cs : List ((ℕ × ℕ) × CPoly × CPoly)) : Bool :=
  lauAllOk ik inu S T cs && checkSum (lauPairs ik iki inu ini S T cs)

end

/-! ### Soundness -/

variable {A : Type*} [CommRing A] (x : ℕ → A)

/-- Removing `c` factors of variable `j`, at most its digit. -/
theorem mono_sub_units {j : ℕ} : ∀ c m : ℕ, c ≤ digit m j →
    mono x m = mono x (m - c * 256 ^ j) * x j ^ c ∧
      ∀ l, l ≠ j → digit (m - c * 256 ^ j) l = digit m l := by
  intro c
  induction c with
  | zero => intro m _; simp
  | succ c ih =>
    intro m hm
    have h0 : digit m j ≠ 0 := by omega
    have hd : c ≤ digit (m - 256 ^ j) j := by rw [digit_sub_unit h0]; simp; omega
    obtain ⟨h1, h2⟩ := ih (m - 256 ^ j) hd
    have he : m - 256 ^ j - c * 256 ^ j = m - (c + 1) * 256 ^ j := by
      rw [Nat.sub_sub]; congr 1; ring
    refine ⟨?_, fun l hl => ?_⟩
    · rw [mono_sub_unit x h0, h1, he, pow_succ]; ring
    · rw [← he, h2 l hl, digit_sub_unit h0]
      simp [hl]

/-- Adding `e` factors of variable `i`. -/
theorem mono_add_units {i : ℕ} : ∀ e m : ℕ, digit m i + e < 256 →
    mono x (m + e * 256 ^ i) = mono x m * x i ^ e ∧
      ∀ l, l ≠ i → digit (m + e * 256 ^ i) l = digit m l := by
  intro e
  induction e with
  | zero => intro m _; simp
  | succ e ih =>
    intro m hm
    have hd : digit (m + 256 ^ i) i = digit m i + 1 := by
      rw [digit_add_unit]; omega
    obtain ⟨h1, h2⟩ := ih (m + 256 ^ i) (by omega)
    have he : m + 256 ^ i + e * 256 ^ i = m + (e + 1) * 256 ^ i := by ring
    have hnc : ∀ l, digit m l + digit (256 ^ i) l < 256 := fun l => by
      rw [digit_unit]
      split_ifs with hl
      · subst hl; omega
      · simpa using digit_lt m l
    refine ⟨?_, fun l hl => ?_⟩
    · rw [← he, h1, mono_add_unit x m i (by omega), pow_succ]
      ring
    · rw [← he, h2 l hl, digit_add m (256 ^ i) hnc l, digit_unit]
      simp [hl]

/-- One code: under `x i x j = 1` the substituted monomial is `x i ^ S` times the monomial, and the other
digits do not change. -/
theorem mono_elimCode {i j S m : ℕ} (hij : i ≠ j) (hx : x i * x j = 1) (ha : digit m i + S < 256) :
    mono x (elimCode (Nat.pow 256 i) (Nat.pow 256 j) S m) = x i ^ S * mono x m ∧
      ∀ l, l ≠ i → l ≠ j → digit (elimCode (Nat.pow 256 i) (Nat.pow 256 j) S m) l = digit m l := by
  have hc : elimCode (Nat.pow 256 i) (Nat.pow 256 j) S m =
      (m - (digit m j - (digit m j - S)) * 256 ^ j) + (S - (digit m j - (digit m j - S))) * 256 ^ i := rfl
  obtain ⟨h1, h2⟩ := mono_sub_units x (j := j) (digit m j - (digit m j - S)) m (by omega)
  obtain ⟨h3, h4⟩ := mono_add_units x (i := i) (S - (digit m j - (digit m j - S)))
    (m - (digit m j - (digit m j - S)) * 256 ^ j) (by rw [h2 i hij]; omega)
  refine ⟨?_, fun l hli hlj => ?_⟩
  · rw [hc, h3]
    have hS : x i ^ S = x i ^ (S - (digit m j - (digit m j - S))) * x i ^ (digit m j - (digit m j - S)) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hone : (x i * x j) ^ (digit m j - (digit m j - S)) = 1 := by rw [hx, one_pow]
    rw [hS]
    conv_rhs => rw [h1]
    linear_combination (-(mono x (m - (digit m j - (digit m j - S)) * 256 ^ j) *
      x i ^ (S - (digit m j - (digit m j - S))))) * hone
  · rw [hc, h4 l hli, h2 l hlj]

theorem mono_lauCode {ik iki inu ini a b m : ℕ} (hk : ik ≠ iki) (hn : inu ≠ ini) (h1 : inu ≠ ik)
    (h2 : inu ≠ iki) (hxk : x ik * x iki = 1) (hxn : x inu * x ini = 1) (ha : digit m ik + a < 256)
    (hb : digit m inu + b < 256) :
    mono x (lauCode ik iki inu ini a b m) = x ik ^ a * x inu ^ b * mono x m := by
  obtain ⟨e1, d1⟩ := mono_elimCode x (S := a) (m := m) hk hxk ha
  have hb' : digit (elimCode (Nat.pow 256 ik) (Nat.pow 256 iki) a m) inu + b < 256 := by
    rw [d1 inu h1 h2]; exact hb
  obtain ⟨e2, _⟩ := mono_elimCode x hn hxn hb'
  show mono x (elimCode (Nat.pow 256 inu) (Nat.pow 256 ini) b
    (elimCode (Nat.pow 256 ik) (Nat.pow 256 iki) a m)) = _
  rw [e2, e1]
  ring

theorem lauBound_spec {ik inu a b : ℕ} {p : CPoly} (h : lauBound ik inu a b (orAll p) = true) :
    ∀ t ∈ p, digit t.2 ik + a < 256 ∧ digit t.2 inu + b < 256 := by
  have h' : (Nat.blt (digit (orAll p) ik + a) 256 && Nat.blt (digit (orAll p) inu + b) 256) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  intro t ht
  exact ⟨lt_of_le_of_lt (Nat.add_le_add_right (digit_le_orAll ht ik) a) h'.1,
    lt_of_le_of_lt (Nat.add_le_add_right (digit_le_orAll ht inu) b) h'.2⟩

section

variable {ik iki inu ini : ℕ} (hk : ik ≠ iki) (hn : inu ≠ ini) (h1 : inu ≠ ik) (h2 : inu ≠ iki)
  (hxk : x ik * x iki = 1) (hxn : x inu * x ini = 1)
include hk hn h1 h2 hxk hxn

theorem eval_lauQ {a b : ℕ} : ∀ p : CPoly, (∀ t ∈ p, digit t.2 ik + a < 256 ∧ digit t.2 inu + b < 256) →
    eval x (lauQ ik iki inu ini a b p) = x ik ^ a * x inu ^ b * eval x p := by
  intro p
  induction p with
  | nil => intro _; simp [lauQ]
  | cons t p ih =>
    intro h
    show eval x ((t.1, lauCode ik iki inu ini a b t.2) :: lauQ ik iki inu ini a b p) = _
    obtain ⟨ha, hb⟩ := h t List.mem_cons_self
    rw [eval_cons, eval_cons, ih (fun s hs => h s (List.mem_cons_of_mem _ hs)),
      mono_lauCode x hk hn h1 h2 hxk hxn ha hb]
    ring

theorem eval_lauSort {a b : ℕ} : ∀ p : CPoly, (∀ t ∈ p, digit t.2 ik + a < 256 ∧ digit t.2 inu + b < 256) →
    eval x (lauSort ik iki inu ini a b p) = x ik ^ a * x inu ^ b * eval x p := by
  intro p
  induction p with
  | nil => intro _; simp [lauSort]
  | cons t p ih =>
    intro h
    show eval x (addAux (t.1, lauCode ik iki inu ini a b t.2) (fun ys => ys) (lauSort ik iki inu ini a b p)) = _
    obtain ⟨ha, hb⟩ := h t List.mem_cons_self
    rw [eval_addAux x _ (fun ys => ys) 0 (fun zs => by simp),
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs)), eval_cons,
      mono_lauCode x hk hn h1 h2 hxk hxn ha hb]
    ring

theorem lauPairs_sum {S T : ℕ} :
    ∀ cs : List ((ℕ × ℕ) × CPoly × CPoly), lauAllOk ik inu S T cs = true →
      ((lauPairs ik iki inu ini S T cs).map fun c => eval x c.1 * eval x c.2).sum =
        x ik ^ S * x inu ^ T * (cs.map fun c => eval x c.2.1 * eval x c.2.2).sum := by
  intro cs
  induction cs with
  | nil => intro _; simp [lauPairs]
  | cons c cs ih =>
    intro h
    have h' : (Nat.ble c.1.1 S && Nat.ble c.1.2 T && lauBound ik inu S T (orAll c.2.1) &&
        lauBound ik inu S T (orAll c.2.2) && lauAllOk ik inu S T cs) = true := h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h'
    obtain ⟨⟨⟨⟨ha, hb⟩, hq⟩, hp⟩, hr⟩ := h'
    have bq := lauBound_spec hq
    have bp := lauBound_spec hp
    show List.sum (List.map (fun c => eval x c.1 * eval x c.2)
      ((lauQ ik iki inu ini c.1.1 c.1.2 c.2.1,
        lauSort ik iki inu ini (S - c.1.1) (T - c.1.2) c.2.2) :: lauPairs ik iki inu ini S T cs)) = _
    rw [List.map_cons, List.sum_cons, ih hr, List.map_cons, List.sum_cons,
      eval_lauQ x hk hn h1 h2 hxk hxn _ (fun t ht => ⟨by have := (bq t ht).1; omega, by have := (bq t ht).2; omega⟩),
      eval_lauSort x hk hn h1 h2 hxk hxn _ (fun t ht => ⟨by have := (bp t ht).1; omega, by have := (bp t ht).2; omega⟩)]
    have eS : x ik ^ S = x ik ^ c.1.1 * x ik ^ (S - c.1.1) := by
      rw [← pow_add, Nat.add_sub_cancel' ha]
    have eT : x inu ^ T = x inu ^ c.1.2 * x inu ^ (T - c.1.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hb]
    rw [eS, eT]
    ring

/-- **Soundness of the Laurent check.** Under the guards `x ik x iki = 1` and `x inu x ini = 1`, the
products of the original pairs sum to zero. -/
theorem checkLaurent_sound {S T : ℕ} (cs : List ((ℕ × ℕ) × CPoly × CPoly))
    (h : checkLaurent ik iki inu ini S T cs = true) :
    (cs.map fun c => eval x c.2.1 * eval x c.2.2).sum = 0 := by
  have h' : (lauAllOk ik inu S T cs && checkSum (lauPairs ik iki inu ini S T cs)) = true := h
  rw [Bool.and_eq_true] at h'
  have h0 := checkSum_sound x _ h'.2
  rw [lauPairs_sum x hk hn h1 h2 hxk hxn cs h'.1] at h0
  have e : (x ik * x iki) ^ S * (x inu * x ini) ^ T = 1 := by rw [hxk, hxn, one_pow, one_pow, one_mul]
  calc (cs.map fun c => eval x c.2.1 * eval x c.2.2).sum
      = (x ik * x iki) ^ S * (x inu * x ini) ^ T * (cs.map fun c => eval x c.2.1 * eval x c.2.2).sum := by
        rw [e, one_mul]
    _ = x iki ^ S * x ini ^ T * (x ik ^ S * x inu ^ T * (cs.map fun c => eval x c.2.1 * eval x c.2.2).sum) := by
        ring
    _ = 0 := by rw [h0, mul_zero]

end

end QS.RowLiftAlt
