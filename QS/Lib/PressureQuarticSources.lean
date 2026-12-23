module

public import QS.Lib.PressureInputSources
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.IntervalCases

/-! **The source polynomials through total degree 4** (`QS/Defs/PressureSources.lean`), on tables.

What `InsOk` needs at degree 4 (`PressureInputShape`): `density`, `longitudinal`, `speed`
through degree 4 and `radial`, `angular` through degree 3. Beyond the degree-3 tables
(`PressureInputSources`) this adds:

- the strengths of degree 4 (`b i j`, `i + j = 4`: `rep_strength4`, `rep_inv4`);
- the `q²` term of `combined`, `scalar (1/4) (scalar (2 j₂ I₂ - pp2) - scalar pp · μ₂) q²`
  with `μ₂` the mean of the quadratic part of `invStrengthSq · h₂` (`combined4O`); the `q³`
  term vanishes below degree 6;
- `longitudinal` at degree 4: `I₆ q²` in `angular` meets one more `q`, so it vanishes below
  degree 6 (`rep_speed_q_angular`, no variable for `I₆`);
- `radial` at degree 3: the particular solution with the cubic part of `angularInverse`
  (`- (1/9)(10 R f₃ + R³ f₃)`, `f` through degree 3 with `pp4 q²` and `mean₄ s · q²` vanishing
  below degree 4), and the transported pairs `(3, 1)`, `(3, 3)` (`trans3O`).

`pp4`, `I₆` and `mean₄` need no variable here. The extra inputs are certificate polynomials
with their values (`QIns`, `QInsOk`). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

attribute [local semireducible] Rep

noncomputable section

/-- The degree-three inputs together with the value of `2 j₂ I₂ - pp2` and the cubic pairs. -/
structure QIns where
  P : PIns
  c4 : CPoly
  a31 : CPoly
  b31 : CPoly
  a33 : CPoly
  b33 : CPoly

structure QInsOk (x : ℕ → ℝ → ℝ) (J : Set ℝ) (d : PressureData) (Q : QIns) : Prop where
  P : PInsOk x J d Q.P
  b4 : ∀ i j, i + j = 4 → ∀ l ∈ J, d.profiles.b i j = val x l (Q.P.b i j)
  c4 : ∀ l ∈ J, 2 * d.profiles.j₂ * d.profiles.I₂ - d.profiles.pp2 = val x l Q.c4
  a31 : ∀ l ∈ J, d.modes.a 3 1 l = val x l Q.a31
  b31 : ∀ l ∈ J, d.modes.b 3 1 l = val x l Q.b31
  a33 : ∀ l ∈ J, d.modes.a 3 3 l = val x l Q.a33
  b33 : ∀ l ∈ J, d.modes.b 3 3 l = val x l Q.b33

/-! ### Tables -/

/-- `μ₂ = mean₂ (invStrengthSq · h₂)`. -/
def mu2O (P : PIns) : OTab := mean2O (mulO 2 (invO 2 P) (h2O 2 P))

/-- `combined` through degree 4: `h₂ + (1/4) (c₄ - pp μ₂) q²`. -/
def combined4O (n : ℕ) (Q : QIns) : OTab :=
  addO (addO (h2O n Q.P) (mulO n (mulO n (cstO 4 [(1, 0)]) (subO (cO Q.c4) (mulO n (cO Q.P.pp) (mu2O Q.P))))
    (powO n qO 2))) zeroO

def density4O (n : ℕ) (Q : QIns) : OTab := mulO n (invO n Q.P) (combined4O n Q)

def longitudinal4O (n : ℕ) (Q : QIns) : OTab :=
  subO (combined4O n Q) (mulO n (mulO n (speedO n Q.P) qO) (angularO n Q.P))

/-- The centered pressure source of `particular` through degree 3. -/
def f3O (P : PIns) : OTab :=
  mulO 3 (slopeO 3 P) (subO (subO (subO (densityO 3 P) oneO) (mulO 3 (mean2O (densityO 2 P)) qO)) zeroO)

def ten : CPoly := [(10, 0)]

/-- `angularInverse` through degree 3. -/
def angInv3O (f : OTab) : OTab :=
  subO (subO (subO (negO (RO (hcO 1 f))) (mulO 3 (cstO 4 [(1, 0)]) (RO (hcO 2 f))))
    (mulO 3 (cstO 9 [(1, 0)]) (addO (mulO 3 (cO ten) (RO (hcO 3 f))) (RO (RO (RO (hcO 3 f))))))) zeroO

def particular3O (P : PIns) : OTab :=
  mulO 3 (subO (cO P.ni) (mulO 3 (cO P.jn) qO)) (angInv3O (f3O P))

/-- The summand of `transported j` for `m`, with the amplitudes `A m`, `Bm m` of the pairs `(j, m)`. -/
def transGQ (A Bm : ℕ → CPoly) (j m : ℕ) : OTab :=
  if j % 2 = m % 2 then
    mulO B (powO B qO ((j - m) / 2))
      (addO (mulO B (cO (A m)) (harmonicO m).1) (mulO B (cO (Bm m)) (harmonicO m).2))
  else zeroO

def trans3O (Q : QIns) : OTab :=
  sumO (fun i => transGQ (fun m => if m = 1 then Q.a31 else Q.a33) (fun m => if m = 1 then Q.b31 else Q.b33)
    3 (1 + i)) 3

def trans4O (Q : QIns) (j : ℕ) : OTab :=
  if j ≤ 2 then transO Q.P j else if j = 3 then trans3O Q else zeroO

def radial4O (Q : QIns) : OTab := addO (particular3O Q.P) (sumO (fun i => trans4O Q (1 + i)) 4)

/-! ### Soundness -/

section Sound

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData} {Q : QIns} {n : ℕ}

theorem QInsOk.b (hQ : QInsOk x J d Q) :
    ∀ i j, 2 ≤ i + j → i + j ≤ 4 → ∀ l ∈ J, d.profiles.b i j = val x l (Q.P.b i j) := by
  intro i j h2 h4
  rcases Nat.lt_or_ge (i + j) 4 with h | h
  · exact hQ.P.b i j h2 (by omega)
  · exact hQ.b4 i j (by omega)

/-- Representation is unchanged by a difference that vanishes below a degree above the table degree. -/
theorem rep_of_lowZero_sub {f g : Pressure.Poly} {t : OTab} {m : ℕ} (h : Rep x J n f t)
    (hz : LowZero m (g - f)) (hm : n < m) : Rep x J n g t := by
  rcases t with _ | ⟨N, T⟩
  · trivial
  · intro l hl i j hij
    have e : g.coeff (key i j) = f.coeff (key i j) := by
      have := hz i j (by omega)
      rw [MvPolynomial.coeff_sub, sub_eq_zero] at this
      exact this
    rw [MvPolynomial.coeff_C_mul, coeff_evl, e, ← coeff_evl, ← MvPolynomial.coeff_C_mul]
    exact h l hl i j hij

theorem rep_strengthG4 (hQ : QInsOk x J d Q) (hn : n ≤ 4) (m : ℕ) (hm2 : 2 ≤ m) :
    Rep x J n (∑ j ∈ Finset.range (m + 1),
      Pressure.scalar (d.profiles.b (m - j) j) * Pressure.u ^ (m - j) * Pressure.v ^ j)
      (strengthG n Q.P m) := by
  unfold strengthG
  cases hb : Nat.ble m n
  · have hm : n < m := lt_of_ble_false hb
    refine rep_lowZero (lowZero_finset_sum _ _ fun j hj => ?_) hm
    have := lowZero_monomial (d.profiles.b (m - j) j) (m - j) j
    rw [Finset.mem_range] at hj
    rwa [show m - j + j = m by omega] at this
  · have hm : m ≤ n := Nat.le_of_ble_eq_true hb
    refine rep_sum_range _ _ _ fun j hj => ?_
    exact rep_mul (rep_mul (rep_c (hQ.b _ _ (by omega) (by omega))) (rep_pow rep_u _)) (rep_pow rep_v _)

theorem rep_strength4 (hQ : QInsOk x J d Q) (hn : n ≤ 4) :
    Rep x J n (Pressure.strength d.profiles) (strengthO n Q.P) :=
  rep_add (rep_add rep_one rep_u)
    (rep_sum_Icc _ (strengthG n Q.P) 2 3 fun _ _ => rep_strengthG4 hQ hn _ (by omega))

theorem rep_inv4 (hQ : QInsOk x J d Q) (hn : n ≤ 4) :
    Rep x J n (Pressure.invStrengthSq d.profiles) (invO n Q.P) := by
  refine rep_through_low (rep_sum_range _ _ _ fun a _ => ?_) (by omega)
  refine rep_mul (rep_axial fun l _ => ?_) (rep_pow (rep_sub (rep_strength4 hQ hn) rep_one) a)
  simp [val, mono_zero]

theorem rep_mu2 (hQ : QInsOk x J d Q) {k : ℕ} (hk : k ≤ B) :
    Rep x J k (Pressure.mean₂ (Pressure.invStrengthSq d.profiles *
      (1 - Pressure.scalar (d.profiles.pp / 2) * Pressure.q))) (mu2O Q.P) :=
  rep_mean2 (rep_mul (rep_inv4 hQ (by norm_num)) (rep_h2 hQ.P (by norm_num))) hk

/-- `rep_h2` at any degree up to `B`. -/
theorem rep_h2' (hQ : QInsOk x J d Q) (hn : n ≤ B) :
    Rep x J n (1 - Pressure.scalar (d.profiles.pp / 2) * Pressure.q) (h2O n Q.P) :=
  rep_sub rep_one (rep_mul (rep_axial fun l hl => by rw [← hQ.P.pp l hl]; push_cast; ring) (rep_q hn))

theorem rep_combined4 (hQ : QInsOk x J d Q) (hn : n ≤ 4) :
    Rep x J n (Pressure.combined d.profiles) (combined4O n Q) := by
  have hq : Rep x J n Pressure.q qO := rep_q (by unfold B; omega)
  have h4 : Rep x J n (Pressure.scalar (1 / 4)) (cstO 4 [(1, 0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  refine rep_add (rep_add (rep_h2' hQ (by unfold B; omega)) (rep_mul (rep_mul h4 (rep_sub (rep_c hQ.c4)
    (rep_mul (rep_c hQ.P.pp) (rep_mu2 hQ (by unfold B; omega))))) (rep_pow hq 2)))
    (rep_lowZero ?_ (show n < 2 * 3 by omega))
  exact (lowZero_q.pow 3).mul_left _

theorem rep_density4 (hQ : QInsOk x J d Q) (hn : n ≤ 4) :
    Rep x J n (Pressure.density d.profiles) (density4O n Q) :=
  rep_through_low (rep_mul (rep_inv4 hQ hn) (rep_combined4 hQ hn)) (by omega)

/-- `speed · q · angular` through degree 4: the `I₆ q²` part of `angular` meets `q`, so it starts in degree 6. -/
theorem rep_speed_q_angular (hQ : QInsOk x J d Q) (hn : n ≤ 4) :
    Rep x J n (Pressure.speed d.profiles * Pressure.q * Pressure.angular d.profiles)
      (mulO n (mulO n (speedO n Q.P) qO) (angularO n Q.P)) := by
  have hq : Rep x J n Pressure.q qO := rep_q (by unfold B; omega)
  have ha : Rep x J n (Pressure.scalar d.profiles.I₂ + Pressure.scalar d.profiles.I₄ * Pressure.q + 0)
      (angularO n Q.P) := rep_add (rep_add (rep_c hQ.P.I₂) (rep_mul (rep_c hQ.P.I₄) hq)) rep_zero
  refine rep_of_lowZero_sub (m := 6) (rep_mul (rep_mul (rep_speed hQ.P (by unfold B; omega)) hq) ha) ?_
    (by omega)
  have e : Pressure.speed d.profiles * Pressure.q * Pressure.angular d.profiles -
      Pressure.speed d.profiles * Pressure.q *
        (Pressure.scalar d.profiles.I₂ + Pressure.scalar d.profiles.I₄ * Pressure.q + 0) =
      Pressure.q * (Pressure.speed d.profiles * Pressure.scalar d.profiles.I₆ * Pressure.q ^ 2) := by
    simp only [Pressure.angular]; ring
  rw [e]
  have h2 : LowZero 4 (Pressure.speed d.profiles * Pressure.scalar d.profiles.I₆ * Pressure.q ^ 2) :=
    (lowZero_q.pow 2).mul_left _
  simpa using lowZero_q.mul h2

theorem rep_longitudinal4 (hQ : QInsOk x J d Q) (hn : n ≤ 4) :
    Rep x J n (Pressure.longitudinal d.profiles) (longitudinal4O n Q) :=
  rep_through_low (rep_sub (rep_combined4 hQ hn) (rep_speed_q_angular hQ hn)) (by omega)

theorem rep_f3 (hQ : QInsOk x J d Q) :
    Rep x J 3 (Pressure.pressureSlope d.profiles * (Pressure.density d.profiles - 1 -
      Pressure.mean₂ (Pressure.density d.profiles) * Pressure.q -
      Pressure.mean₄ (Pressure.density d.profiles) * Pressure.q ^ 2)) (f3O Q.P) :=
  rep_mul (rep_slope hQ.P (by norm_num))
    (rep_sub (rep_sub (rep_sub (rep_density hQ.P (by norm_num)) rep_one)
      (rep_mul (rep_mean2 (rep_density hQ.P (by norm_num)) (by unfold B; omega))
        (rep_q (by unfold B; omega))))
      (rep_lowZero ((lowZero_q.pow 2).mul_left _) (by norm_num)))

theorem rep_ten {k : ℕ} : Rep x J k (10 : Pressure.Poly) (cO ten) := by
  have e : (10 : Pressure.Poly) = Pressure.axial (fun _ => (10 : ℝ)) := by
    rw [Pressure.axial]; exact (map_ofNat MvPolynomial.C 10).symm
  rw [e]
  exact rep_axial fun l _ => by simp [ten, val, mono_zero]

theorem rep_angInv3 {f : Pressure.Poly} {t : OTab} (h : Rep x J 3 f t) :
    Rep x J 3 (Pressure.angularInverse f) (angInv3O t) := by
  have h4 : LowZero 4 (Pressure.R (Pressure.degreePart f 4)) := (lowZero_hc f 4).R
  have s4 : Rep x J 3 (Pressure.scalar (1 / 4)) (cstO 4 [(1, 0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  have s9 : Rep x J 3 (Pressure.scalar (1 / 9)) (cstO 9 [(1, 0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  have r3 := rep_R (rep_hc (n' := 3) h (m := 3) le_rfl)
  refine rep_sub (rep_sub (rep_sub (rep_neg (rep_R (rep_hc h (by norm_num))))
    (rep_mul s4 (rep_R (rep_hc h (by norm_num)))))
    (rep_mul s9 (rep_add (rep_mul rep_ten r3) (rep_R (rep_R r3)))))
    (rep_lowZero (m := 4) ?_ (by norm_num))
  exact ((h4.mul_left _).add h4.R.R).mul_left _

theorem rep_particular3 (hQ : QInsOk x J d Q) :
    Rep x J 3 (Pressure.particular d.profiles) (particular3O Q.P) :=
  rep_through_low (rep_mul (rep_sub (rep_c hQ.P.ni) (rep_mul (rep_c hQ.P.jn) (rep_q (by unfold B; omega))))
    (rep_angInv3 (rep_f3 hQ))) (by norm_num)

theorem rep_transGQ {A Bm : ℕ → CPoly} (j m : ℕ)
    (hab : j % 2 = m % 2 → (∀ l ∈ J, d.modes.a j m l = val x l (A m)) ∧
      ∀ l ∈ J, d.modes.b j m l = val x l (Bm m)) :
    Rep x J B (if j % 2 = m % 2 then Pressure.q ^ ((j - m) / 2) *
      (Pressure.axial (d.modes.a j m) * (Pressure.harmonic m).1 +
        Pressure.axial (d.modes.b j m) * (Pressure.harmonic m).2) else 0) (transGQ A Bm j m) := by
  unfold transGQ
  split_ifs with hp
  · refine rep_mul (rep_pow (rep_q le_rfl) _) (rep_add (rep_mul (rep_axial fun l hl => ?_)
      (rep_harmonic m).1) (rep_mul (rep_axial fun l hl => ?_) (rep_harmonic m).2))
    · rw [Nat.cast_one, one_mul]; exact (hab hp).1 l hl
    · rw [Nat.cast_one, one_mul]; exact (hab hp).2 l hl
  · exact rep_zero

theorem rep_trans3 (hQ : QInsOk x J d Q) : Rep x J B (Pressure.transported d.modes 3) (trans3O Q) := by
  unfold Pressure.transported trans3O
  refine rep_sum_Icc _ _ 1 2 fun i hi => rep_transGQ 3 (1 + i) fun hp => ?_
  interval_cases i
  · exact ⟨fun l hl => by simpa using hQ.a31 l hl, fun l hl => by simpa using hQ.b31 l hl⟩
  · exact absurd hp (by norm_num)
  · exact ⟨fun l hl => by simpa using hQ.a33 l hl, fun l hl => by simpa using hQ.b33 l hl⟩

/-- The transported tables for `j ≤ 2`, at any degree. -/
theorem rep_trans_le2 (hQ : QInsOk x J d Q) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2) (hn : n ≤ B) :
    Rep x J n (Pressure.transported d.modes j) (transO Q.P j) := by
  unfold transO
  rw [Nat.ble_eq_true_of_le hj]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := rep_sum_Icc (x := x) (J := J) (n := B)
    (fun m => if (k + 1) % 2 = m % 2 then Pressure.q ^ ((k + 1 - m) / 2) *
      (Pressure.axial (d.modes.a (k + 1) m) * (Pressure.harmonic m).1 +
        Pressure.axial (d.modes.b (k + 1) m) * (Pressure.harmonic m).2) else 0)
    (transG Q.P (k + 1)) 1 k fun i _ => rep_transG hQ.P (k + 1) (1 + i) hj (by omega) (by omega)
  rw [show 1 + k = k + 1 by omega] at this
  exact this.mono hn

theorem rep_trans4 (hQ : QInsOk x J d Q) (j : ℕ) (hj1 : 1 ≤ j) :
    Rep x J 3 (Pressure.transported d.modes j) (trans4O Q j) := by
  unfold trans4O
  split_ifs with h2 h3
  · exact rep_trans_le2 hQ j hj1 h2 (by unfold B; omega)
  · subst h3; exact (rep_trans3 hQ).mono (by unfold B; omega)
  · exact rep_lowZero (lowZero_transported _ j) (by omega)

/-- **The radial input through degree 3.** -/
theorem rep_radial4 (hQ : QInsOk x J d Q) : Rep x J 3 (Pressure.radial d) (radial4O Q) :=
  rep_add (rep_particular3 hQ) (rep_sum_Icc _ (trans4O Q) 1 3 fun _ _ => rep_trans4 hQ _ (by omega))

end Sound

end

end QS.PressureQuartic
