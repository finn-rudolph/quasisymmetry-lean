module

public import QS.Lib.PressureInputShape
public import QS.Defs.PressureSources
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! **The source polynomials of `QS/Defs/PressureSources.lean` on tables, through total degree 3.**

Table versions of `speed`, `angular`, `pressureSlope`, `strength`, `invStrengthSq`,
`combined`, `density`, `longitudinal`, `angularInverse`, `particular`, `harmonic`,
`transported` and `radial`, with their soundness lemmas at a total degree `n ≤ 3` (the radial
source at degree `≤ 2`, which is what the shape recursion through degree 3 reads, `InsOk`).

Every term whose coefficients vanish below degree 4 or more is represented by the empty table
through the vanishing lemmas `LowZero` (no variable is needed for it): `I₆ q²`, `pp4 q²`, the
`q²` and `q³` corrections of `combined`, `mean₄`, the cubic and quartic parts of
`angularInverse` (at degree ≤ 2), the strengths of degree ≥ `n + 1`, and the transported pairs
of degree ≥ 3 in `radial`. See `PressureQuarticSources` for the degree-four extension,
including `B₄₀` and the cubic sines.

The profile constants and the pairs `(1,1)`, `(2,2)` enter as certificate polynomials with
their values (`PIns`, `PInsOk`). -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert

attribute [local semireducible] Rep

noncomputable section

/-- Certificate polynomials for the profile constants and the low pairs. -/
structure PIns where
  b : ℕ → ℕ → CPoly
  n : CPoly
  ni : CPoly
  jn : CPoly
  I₂ : CPoly
  I₄ : CPoly
  j₂ : CPoly
  j₄ : CPoly
  pp : CPoly
  pp2 : CPoly
  a : ℕ → CPoly
  bm : ℕ → CPoly

/-- Their values: `b i j` for `2 ≤ i + j ≤ 3`, `n`, `n⁻¹`, `j₂ / n²`, `I₂`, `I₄`, `j₂`, `j₄`, `pp`, `pp2`, and the
pairs `a j j`, `b j j` for `j = 1, 2`. -/
structure PInsOk (x : ℕ → ℝ → ℝ) (J : Set ℝ) (d : PressureData) (P : PIns) : Prop where
  b : ∀ i j, 2 ≤ i + j → i + j ≤ 3 → ∀ l ∈ J, d.profiles.b i j = val x l (P.b i j)
  n : ∀ l ∈ J, d.profiles.n = val x l P.n
  ni : ∀ l ∈ J, d.profiles.n⁻¹ = val x l P.ni
  jn : ∀ l ∈ J, d.profiles.j₂ / d.profiles.n ^ 2 = val x l P.jn
  I₂ : ∀ l ∈ J, d.profiles.I₂ = val x l P.I₂
  I₄ : ∀ l ∈ J, d.profiles.I₄ = val x l P.I₄
  j₂ : ∀ l ∈ J, d.profiles.j₂ = val x l P.j₂
  j₄ : ∀ l ∈ J, d.profiles.j₄ = val x l P.j₄
  pp : ∀ l ∈ J, d.profiles.pp = val x l P.pp
  pp2 : ∀ l ∈ J, d.profiles.pp2 = val x l P.pp2
  a : ∀ j, 1 ≤ j → j ≤ 2 → ∀ l ∈ J, d.modes.a j j l = val x l (P.a j)
  bm : ∀ j, 1 ≤ j → j ≤ 2 → ∀ l ∈ J, d.modes.b j j l = val x l (P.bm j)

/-! ### Tables -/

def cO (P : CPoly) : OTab := cstO 1 P

def qO : OTab := addO (powO B uO 2) (powO B vO 2)

def speedO (n : ℕ) (P : PIns) : OTab :=
  addO (addO (cO P.n) (mulO n (cO P.j₂) qO)) (mulO n (cO P.j₄) (powO n qO 2))

def angularO (n : ℕ) (P : PIns) : OTab := addO (addO (cO P.I₂) (mulO n (cO P.I₄) qO)) zeroO

def slopeO (n : ℕ) (P : PIns) : OTab := addO (addO (cO P.pp) (mulO n (cO P.pp2) qO)) zeroO

/-- The strength terms of degree `m` (empty above `n`). -/
def strengthG (n : ℕ) (P : PIns) (m : ℕ) : OTab :=
  bif Nat.ble m n then
    sumO (fun j => mulO n (mulO n (cO (P.b (m - j) j)) (powO n uO (m - j))) (powO n vO j)) (m + 1)
  else zeroO

def strengthO (n : ℕ) (P : PIns) : OTab :=
  addO (addO oneO uO) (sumO (fun i => strengthG n P (2 + i)) (3 + 1))

def invO (n : ℕ) (P : PIns) : OTab :=
  sumO (fun a => mulO n (cstO 1 [((-1) ^ a * ((a : ℤ) + 1), 0)]) (powO n (subO (strengthO n P) oneO) a)) 6

def h2O (n : ℕ) (P : PIns) : OTab := subO oneO (mulO n (cstO 2 P.pp) qO)

def combinedO (n : ℕ) (P : PIns) : OTab := addO (addO (h2O n P) zeroO) zeroO

def densityO (n : ℕ) (P : PIns) : OTab := mulO n (invO n P) (combinedO n P)

def longitudinalO (n : ℕ) (P : PIns) : OTab :=
  subO (combinedO n P) (mulO n (mulO n (speedO n P) qO) (angularO n P))

def mean2O (s : OTab) : OTab := mulO B (cstO 2 [(1, 0)]) (addO (coeffO 2 0 s) (coeffO 0 2 s))

/-- The centered pressure source of `particular`, at degree 2. -/
def fO (P : PIns) : OTab :=
  mulO 2 (slopeO 2 P)
    (subO (subO (subO (densityO 2 P) oneO) (mulO 2 (mean2O (densityO 2 P)) qO)) zeroO)

def angInvO (f : OTab) : OTab :=
  subO (subO (subO (negO (RO (hcO 1 f))) (mulO 2 (cstO 4 [(1, 0)]) (RO (hcO 2 f)))) zeroO) zeroO

def particularO (P : PIns) : OTab :=
  mulO 2 (subO (cO P.ni) (mulO 2 (cO P.jn) qO)) (angInvO (fO P))

def harmonicO : ℕ → OTab × OTab
  | 0 => (oneO, zeroO)
  | m + 1 =>
    (subO (mulO B uO (harmonicO m).1) (mulO B vO (harmonicO m).2),
      addO (mulO B vO (harmonicO m).1) (mulO B uO (harmonicO m).2))

/-- The summand of `transported j` for the index `m` (pairs `(1,1)`, `(2,2)` only). -/
def transG (P : PIns) (j m : ℕ) : OTab :=
  if j % 2 = m % 2 then
    mulO B (powO B qO ((j - m) / 2))
      (addO (mulO B (cO (P.a m)) (harmonicO m).1) (mulO B (cO (P.bm m)) (harmonicO m).2))
  else zeroO

def transO (P : PIns) (j : ℕ) : OTab :=
  bif Nat.ble j 2 then sumO (fun i => transG P j (1 + i)) j else zeroO

def radialO (P : PIns) : OTab := addO (particularO P) (sumO (fun i => transO P (1 + i)) 4)

/-! ### Soundness -/

section Sound

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData} {P : PIns} {n : ℕ}

theorem lt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  rw [Nat.ble_eq_true_of_le (by omega)] at h
  exact Bool.noConfusion h

theorem rep_c {k : ℕ} {c : ℝ} {Q : CPoly} (h : ∀ l ∈ J, c = val x l Q) :
    Rep x J k (Pressure.scalar c) (cO Q) :=
  rep_axial fun l hl => by rw [Nat.cast_one, one_mul]; exact h l hl

theorem rep_q {k : ℕ} (hk : k ≤ B) : Rep x J k Pressure.q qO :=
  (rep_add (rep_pow rep_u 2) (rep_pow rep_v 2)).mono hk

theorem lowZero_finset_sum {m : ℕ} (s : Finset ℕ) (F : ℕ → Pressure.Poly) (h : ∀ i ∈ s, LowZero m (F i)) :
    LowZero m (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i j _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lowZero_scalar_q_pow (c : ℝ) (k : ℕ) : LowZero (2 * k) (Pressure.scalar c * Pressure.q ^ k) :=
  (lowZero_q.pow k).mul_left _

theorem rep_speed (hP : PInsOk x J d P) (hn : n ≤ B) : Rep x J n (Pressure.speed d.profiles) (speedO n P) :=
  rep_add (rep_add (rep_c hP.n) (rep_mul (rep_c hP.j₂) (rep_q hn)))
    (rep_mul (rep_c hP.j₄) (rep_pow (rep_q hn) 2))

theorem rep_angular (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (Pressure.angular d.profiles) (angularO n P) :=
  rep_add (rep_add (rep_c hP.I₂) (rep_mul (rep_c hP.I₄) (rep_q (by unfold B; omega))))
    (rep_lowZero (lowZero_scalar_q_pow _ 2) (by omega))

theorem rep_slope (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (Pressure.pressureSlope d.profiles) (slopeO n P) :=
  rep_add (rep_add (rep_c hP.pp) (rep_mul (rep_c hP.pp2) (rep_q (by unfold B; omega))))
    (rep_lowZero (lowZero_scalar_q_pow _ 2) (by omega))

theorem lowZero_monomial (c : ℝ) (a b : ℕ) :
    LowZero (a + b) (Pressure.scalar c * Pressure.u ^ a * Pressure.v ^ b) := by
  have hu : LowZero a (Pressure.u ^ a) := by simpa using lowZero_u.pow a
  have hv : LowZero b (Pressure.v ^ b) := by simpa using lowZero_v.pow b
  exact (hu.mul_left _).mul hv

theorem rep_strengthG (hP : PInsOk x J d P) (hn : n ≤ 3) (m : ℕ) (hm2 : 2 ≤ m) :
    Rep x J n (∑ j ∈ Finset.range (m + 1),
      Pressure.scalar (d.profiles.b (m - j) j) * Pressure.u ^ (m - j) * Pressure.v ^ j) (strengthG n P m) := by
  unfold strengthG
  cases hb : Nat.ble m n
  · have hm : n < m := lt_of_ble_false hb
    refine rep_lowZero (lowZero_finset_sum _ _ fun j hj => ?_) hm
    have := lowZero_monomial (d.profiles.b (m - j) j) (m - j) j
    rw [Finset.mem_range] at hj
    rwa [show m - j + j = m by omega] at this
  · have hm : m ≤ n := Nat.le_of_ble_eq_true hb
    refine rep_sum_range _ _ _ fun j hj => ?_
    exact rep_mul (rep_mul (rep_c (hP.b _ _ (by omega) (by omega))) (rep_pow rep_u _)) (rep_pow rep_v _)

theorem rep_strength (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (Pressure.strength d.profiles) (strengthO n P) :=
  rep_add (rep_add rep_one rep_u) (rep_sum_Icc _ (strengthG n P) 2 3 fun _ _ => rep_strengthG hP hn _ (by omega))

theorem rep_inv (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (Pressure.invStrengthSq d.profiles) (invO n P) := by
  refine rep_through_low (rep_sum_range _ _ _ fun a _ => ?_) (by omega)
  refine rep_mul (rep_axial fun l _ => ?_) (rep_pow (rep_sub (rep_strength hP hn) rep_one) a)
  simp [val, mono_zero]

theorem rep_h2 (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (1 - Pressure.scalar (d.profiles.pp / 2) * Pressure.q) (h2O n P) :=
  rep_sub rep_one (rep_mul (rep_axial fun l hl => by rw [← hP.pp l hl]; push_cast; ring)
    (rep_q (by unfold B; omega)))

theorem rep_combined (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (Pressure.combined d.profiles) (combinedO n P) := by
  refine rep_add (rep_add (rep_h2 hP hn) (rep_lowZero ?_ (show n < 2 * 2 by omega)))
    (rep_lowZero ?_ (show n < 2 * 3 by omega))
  · exact (lowZero_q.pow 2).mul_left _
  · exact (lowZero_q.pow 3).mul_left _

theorem rep_density (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (Pressure.density d.profiles) (densityO n P) :=
  rep_through_low (rep_mul (rep_inv hP hn) (rep_combined hP hn)) (by omega)

theorem rep_longitudinal (hP : PInsOk x J d P) (hn : n ≤ 3) :
    Rep x J n (Pressure.longitudinal d.profiles) (longitudinalO n P) :=
  rep_through_low (rep_sub (rep_combined hP hn)
    (rep_mul (rep_mul (rep_speed hP (by unfold B; omega)) (rep_q (by unfold B; omega)))
      (rep_angular hP hn))) (by omega)

theorem rep_mean2 {s : Pressure.Poly} {t : OTab} {k : ℕ} (h : Rep x J 2 s t) (hk : k ≤ B) :
    Rep x J k (Pressure.mean₂ s) (mean2O t) := by
  have e : Pressure.axial (Pressure.coeff s 2 0 + Pressure.coeff s 0 2) =
      Pressure.axial (Pressure.coeff s 2 0) + Pressure.axial (Pressure.coeff s 0 2) := map_add _ _ _
  refine (rep_mul (rep_axial fun l _ => ?_) (Rep.congr (rep_add (rep_coeff h (by norm_num))
    (rep_coeff h (by norm_num))) e.symm)).mono hk
  rw [val_one]
  push_cast
  ring

theorem rep_f (hP : PInsOk x J d P) :
    Rep x J 2 (Pressure.pressureSlope d.profiles * (Pressure.density d.profiles - 1 -
      Pressure.mean₂ (Pressure.density d.profiles) * Pressure.q -
      Pressure.mean₄ (Pressure.density d.profiles) * Pressure.q ^ 2)) (fO P) :=
  rep_mul (rep_slope hP (by norm_num))
    (rep_sub (rep_sub (rep_sub (rep_density hP (by norm_num)) rep_one)
      (rep_mul (rep_mean2 (rep_density hP (by norm_num)) (by unfold B; omega))
        (rep_q (by unfold B; omega))))
      (rep_lowZero ((lowZero_q.pow 2).mul_left _) (by norm_num)))

theorem rep_angInv {f : Pressure.Poly} {t : OTab} (h : Rep x J 2 f t) :
    Rep x J 2 (Pressure.angularInverse f) (angInvO t) := by
  have h3 : LowZero 3 (Pressure.R (Pressure.degreePart f 3)) := (lowZero_hc f 3).R
  have h4 : LowZero 4 (Pressure.R (Pressure.degreePart f 4)) := (lowZero_hc f 4).R
  refine rep_sub (rep_sub (rep_sub (rep_neg (rep_R (rep_hc h (by norm_num))))
    (rep_mul (rep_axial fun l _ => ?_) (rep_R (rep_hc h (by norm_num))))) (rep_lowZero (m := 3) ?_ (by norm_num)))
    (rep_lowZero (m := 4) ?_ (by norm_num))
  · rw [val_one]; push_cast; ring
  · exact ((h3.mul_left _).add (h3.R.R.mono (le_refl 3))).mul_left _
  · exact ((h4.mul_left _).add h4.R.R).mul_left _

theorem rep_particular (hP : PInsOk x J d P) :
    Rep x J 2 (Pressure.particular d.profiles) (particularO P) :=
  rep_through_low (rep_mul (rep_sub (rep_c hP.ni) (rep_mul (rep_c hP.jn) (rep_q (by unfold B; omega))))
    (rep_angInv (rep_f hP))) (by norm_num)

theorem rep_harmonic : ∀ m, Rep x J B (Pressure.harmonic m).1 (harmonicO m).1 ∧
    Rep x J B (Pressure.harmonic m).2 (harmonicO m).2
  | 0 => ⟨rep_one, rep_zero⟩
  | m + 1 => by
    have ih := rep_harmonic m
    exact ⟨rep_sub (rep_mul rep_u ih.1) (rep_mul rep_v ih.2),
      rep_add (rep_mul rep_v ih.1) (rep_mul rep_u ih.2)⟩

theorem lowZero_harmonic : ∀ m, LowZero m (Pressure.harmonic m).1 ∧ LowZero m (Pressure.harmonic m).2
  | 0 => ⟨lowZero_zero_deg _, lowZero_zero_deg _⟩
  | m + 1 => by
    have ih := lowZero_harmonic m
    have a1 := lowZero_u.mul ih.1
    have a2 := lowZero_v.mul ih.2
    have a3 := lowZero_v.mul ih.1
    have a4 := lowZero_u.mul ih.2
    rw [Nat.add_comm] at a1 a2 a3 a4
    exact ⟨a1.sub a2, a3.add a4⟩

theorem lowZero_transported (c : TransportPairs) (j : ℕ) : LowZero j (Pressure.transported c j) := by
  refine lowZero_finset_sum _ _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  split_ifs with hp
  · have h1 : LowZero (2 * ((j - m) / 2)) (Pressure.q ^ ((j - m) / 2)) := lowZero_q.pow _
    have h2 : LowZero m (Pressure.axial (c.a j m) * (Pressure.harmonic m).1 +
        Pressure.axial (c.b j m) * (Pressure.harmonic m).2) :=
      ((lowZero_harmonic m).1.mul_left _).add ((lowZero_harmonic m).2.mul_left _)
    have := h1.mul h2
    rwa [show 2 * ((j - m) / 2) + m = j by omega] at this
  · intro i k _; simp

theorem rep_transG (hP : PInsOk x J d P) (j m : ℕ) (hj : j ≤ 2) (hm : 1 ≤ m) (hmj : m ≤ j) :
    Rep x J B (if j % 2 = m % 2 then Pressure.q ^ ((j - m) / 2) *
      (Pressure.axial (d.modes.a j m) * (Pressure.harmonic m).1 +
        Pressure.axial (d.modes.b j m) * (Pressure.harmonic m).2) else 0) (transG P j m) := by
  unfold transG
  split_ifs with hp
  · obtain rfl : m = j := by omega
    refine rep_mul (rep_pow (rep_q le_rfl) _) (rep_add (rep_mul (rep_axial fun l hl => ?_)
      (rep_harmonic m).1) (rep_mul (rep_axial fun l hl => ?_) (rep_harmonic m).2))
    · rw [Nat.cast_one, one_mul]; exact hP.a m hm hj l hl
    · rw [Nat.cast_one, one_mul]; exact hP.bm m hm hj l hl
  · exact rep_zero

theorem rep_trans (hP : PInsOk x J d P) (j : ℕ) (hj1 : 1 ≤ j) (hn : n ≤ 2) :
    Rep x J n (Pressure.transported d.modes j) (transO P j) := by
  unfold transO
  cases hb : Nat.ble j 2
  · exact rep_lowZero (lowZero_transported _ j) (by have := lt_of_ble_false hb; omega)
  · have hj : j ≤ 2 := Nat.le_of_ble_eq_true hb
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have := rep_sum_Icc (x := x) (J := J) (n := B)
      (fun m => if (k + 1) % 2 = m % 2 then Pressure.q ^ ((k + 1 - m) / 2) *
        (Pressure.axial (d.modes.a (k + 1) m) * (Pressure.harmonic m).1 +
          Pressure.axial (d.modes.b (k + 1) m) * (Pressure.harmonic m).2) else 0)
      (transG P (k + 1)) 1 k fun i _ => rep_transG hP (k + 1) (1 + i) hj (by omega) (by omega)
    rw [show 1 + k = k + 1 by omega] at this
    exact this.mono (by unfold B; omega)

theorem rep_radial (hP : PInsOk x J d P) (hn : n ≤ 2) : Rep x J n (Pressure.radial d) (radialO P) :=
  rep_add ((rep_particular hP).mono hn) (rep_sum_Icc _ (transO P) 1 3 fun _ _ => rep_trans hP _ (by omega) hn)

end Sound

end

end QS.PressureInput
