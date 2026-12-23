module

public import QS.Lib.ClockLinearExample
import QS.Proofs.ClockQuadraticExampleSound
import QS.Proofs.QuarticExampleRoot
import Mathlib.Tactic.Ring

/-! Interpretation of the two first-pair calculations. After reduction
by the conic, vanishing uses polynomial division in the frequency. For
nonvanishing at k = 2n it suffices to group powers of n modulo four. -/

public section

namespace QS.ClockLinearExample

open Cert PressureInput QuarticExample
open ClockQuadraticExample (simplify simplify_ok energy)

variable {x : ℕ → ℝ → ℝ} {y : ℕ → ℝ} {l : ℝ} {b sample : Bool}

theorem den_mul (q : ℚ) : (q.den : ℝ) * (q : ℝ) = q.num := by
  rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast q.den_nz)]

/-- Specializing a rational multiple of a power of the frequency. -/
theorem term_ok (v : ℕ → ℝ) (q : ℚ) {e : ℕ} (he : e < 256) :
    (term q e).Represents v ((q : ℝ) * v 0 ^ e) := by
  unfold term Scaled.Represents
  rw [poly_eval v (by simpa using he), polynomial, polynomial, add_zero, ← mul_assoc, den_mul]

/-- Evaluation of a polynomial supported in degrees 3 mod 4. -/
private theorem factor_ok {q : ℚ} (hq : y 0 ^ 4 = (q : ℝ)) {p : CPoly}
    (h : p.all (fun a => decide (a.2 < 256 ∧ a.2 % 4 = 3)) = true) :
    eval y p = (factor q p : ℝ) * y 0 ^ 3 := by
  induction p with
  | nil => simp [factor]
  | cons a p ih =>
    obtain ⟨c,e⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hm : mono y e = (q : ℝ) ^ (e/4) * y 0 ^ 3 := by
      have h' := poly_eval y (p := [(1,e)]) (by simpa using h.1.1)
      simp only [eval_cons, eval_nil, polynomial, Int.cast_one, one_mul, add_zero] at h'
      rw [h', ← hq, ← pow_mul, ← pow_add, show 4 * (e / 4) + 3 = e by omega]
    rw [eval_cons, hm, ih h.2, factor, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]
    ring

/-- All substitutions at one arclength point. The sample flag permits
replacing the curvature by twice the frequency at the chosen point. -/
structure Specializes (x : ℕ → ℝ → ℝ) (l : ℝ) (y : ℕ → ℝ) (b sample : Bool) : Prop where
  energy_eq : x 6 l ^ 2 = val x l energy
  frequency : y 0 ≠ 0
  root : y 0 ^ 4 = (fourthPower (radiusSq b) : ℝ)
  assignment : ∀ i, (assign b sample i).Represents y (x i l)

private theorem zero_ok (hs : Specializes x l y b false) {p : CPoly}
    (hc : zeroTest b p = true) : val x l (simplify 5 p) = 0 := by
  let q := fourthPower (radiusSq b)
  have hn : -q.num ≠ 0 := by
    apply neg_ne_zero.mpr
    apply Rat.num_ne_zero.mpr
    apply (Rat.cast_ne_zero (α := ℝ)).mp
    rw [show (q : ℝ) = y 0 ^ 4 from hs.root.symm]
    exact pow_ne_zero _ hs.frequency
  have he : ((-q.num : ℤ) : ℝ) + eval y [((q.den : ℤ),4)] = 0 := by
    rw [poly_eval y (by simp), polynomial, polynomial, hs.root, Int.cast_neg, Int.cast_natCast,
      add_zero, den_mul q, neg_add_cancel]
  exact Scaled.check_ok hs.assignment hn he hc

private theorem nonzero_factor {q : ℚ} {s : Scaled} {v : ℝ} (hn : y 0 ≠ 0)
    (hq : y 0 ^ 4 = (q : ℝ)) (h : s.Represents y v)
    (hs : s.num.all (fun a => decide (a.2 < 256 ∧ a.2 % 4 = 3)) = true)
    (hc : factor q s.num ≠ 0) : v ≠ 0 := by
  unfold Scaled.Represents at h
  rw [factor_ok hq hs] at h
  intro he
  rw [he, mul_zero] at h
  exact mul_ne_zero (Rat.cast_ne_zero.mpr hc) (pow_ne_zero 3 hn) h.symm

private theorem nonzero_ok (hs : Specializes x l y true true) {p : CPoly}
    (hc : nonzeroTest p = true) : val x l (simplify 5 p) ≠ 0 := by
  simp only [nonzeroTest, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact nonzero_factor hs.frequency hs.root (Scaled.subst_ok hs.assignment (simplify 5 p))
    hc.1 hc.2

/-! Recover each checked column of the actual post-solve terminal. -/

variable {d : PressureData} {m i : ℕ} {a : OTab}

private theorem column_ok (hi : InsOk x Set.univ d 4 inputs) (hs : Specializes x l y b sample)
    (ht : Rep x Set.univ m (Pressure.terminal d (Pressure.shape d m) m) a)
    (hi' : i < m) {test : CPoly → Bool} (hc : column m i test a = true) :
    ∃ p, test p = true ∧ (Pressure.C d m i l = 0 ↔ val x l (simplify 5 p) = 0) := by
  rcases a with _ | ⟨N,T⟩
  · simp [column] at hc
  simp only [column, Bool.and_eq_true, Bool.not_eq_true'] at hc
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 from fun e => by simp [e] at hc)
  refine ⟨_, hc.2, ?_⟩
  rw [Rep] at ht
  have hv := ht l (Set.mem_univ _) (m-1-i) i (by omega)
  rw [MvPolynomial.coeff_C_mul, coeff_evl, coeff_tpoly,
    ← simplify_ok (hi.env.guards l (Set.mem_univ _)) hs.energy_eq 5] at hv
  rw [← hv, mul_eq_zero, or_iff_right hn]
  rfl

private theorem vanishes (hi : InsOk x Set.univ d 4 inputs) (hs : Specializes x l y b false)
    (ht : Rep x Set.univ m (Pressure.terminal d (Pressure.shape d m) m) a)
    (hi' : i < m) (hc : column m i (zeroTest b) a = true) : Pressure.C d m i l = 0 := by
  obtain ⟨p,hp,e⟩ := column_ok hi hs ht hi' hc
  exact e.mpr (zero_ok hs hp)

private theorem fails (hi : InsOk x Set.univ d 4 inputs) (hs : Specializes x l y true true)
    (ht : Rep x Set.univ m (Pressure.terminal d (Pressure.shape d m) m) a)
    (hi' : i < m) (hc : column m i nonzeroTest a = true) : Pressure.C d m i l ≠ 0 := by
  obtain ⟨p,hp,e⟩ := column_ok hi hs ht hi' hc
  exact mt e.mp (nonzero_ok hs hp)

theorem p4_of_check (hi : InsOk x Set.univ d 4 inputs) (hr : d.RiccatiOn Set.univ)
    (hs : ∀ l, ∃ y, Specializes x l y b false) (hc : lower b = true) :
    Pressure.P4 d Set.univ := by
  have i2 := hi.mono (k := 2) (by decide) (by decide)
  have i3 := hi.mono (k := 3) (by decide) (by decide)
  have s2 := rep_adv i2 (rep_leading i2) le_rfl (by decide) (by decide)
  have s3 := rep_adv i3 s2 le_rfl (by decide) (by decide)
  have t2 := rep_terminal i2 (s2.mono (by decide)) le_rfl (by decide)
  have t3 := rep_terminal i3 (s3.mono (by decide)) le_rfl (by decide)
  simp only [lower, Bool.and_eq_true] at hc
  refine ⟨hr, fun l _ => ?_⟩
  obtain ⟨y,hy⟩ := hs l
  exact ⟨by rw [Pressure.Q, vanishes hi hy t2 (by decide) hc.1.1, mul_zero],
    vanishes hi hy t3 (by decide) hc.1.2,
    by rw [Pressure.Q, vanishes hi hy t3 (by decide) hc.2, mul_zero]⟩

theorem upper_of_check (hi : InsOk x Set.univ d 4 inputs) (hn : d.profiles.n ≠ 0)
    (hs : ∀ l, ∃ y, Specializes x l y true false) (ht : Specializes x l y true true)
    (hc : upper = true) :
    (∀ s, Pressure.C d 4 3 s = 0) ∧ Pressure.C d 4 2 l ≠ 0 ∧ Pressure.Q d 4 l ≠ 0 := by
  have i2 := hi.mono (k := 2) (by decide) (by decide)
  have i3 := hi.mono (k := 3) (by decide) (by decide)
  have s2 := rep_adv i2 (rep_leading i2) le_rfl (by decide) (by decide)
  have s3 := rep_adv i3 s2 le_rfl (by decide) (by decide)
  have s4 := rep_adv hi s3 le_rfl (by decide) (by decide)
  have t4 := rep_terminal hi (s4.mono (by decide)) le_rfl (by decide)
  simp only [upper, Bool.and_eq_true] at hc
  refine ⟨fun s => ?_, fails hi ht t4 (by decide) hc.1.2, ?_⟩
  · obtain ⟨v,hv⟩ := hs s
    exact vanishes hi hv t4 (by decide) hc.1.1
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hn) (fails hi ht t4 (by decide) hc.2)

end QS.ClockLinearExample
