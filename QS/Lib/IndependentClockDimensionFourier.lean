module

public import QS.Lib.IndependentClockDimensionGrading
import Mathlib.Tactic.Ring

/-! A degree bound for Laurent polynomials in the clock. Multiplication
by the appropriate power reduces every check to ordinary polynomial
degrees. -/

@[expose] public section

namespace QS.IndependentClock

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift IntermediateField Conic

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {R : IntermediateField F K}
  {z a b : K} {n m : ℕ}

def Band (R : IntermediateField F K) (z : K) (n : ℕ) (a : K) : Prop :=
  Deg R z (n*2) (z^n*a)

namespace Band

theorem coeff (ha : a ∈ R) : Band R z 0 a := by
  unfold Band
  rw [pow_zero, one_mul]
  exact .coeff ha

theorem mono (ha : Band R z n a) (hl : n ≤ m) : Band R z m a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  unfold Band at *
  rw [pow_add, mul_comm (z^n), mul_assoc]
  exact ((Deg.X R z d).mul ha).mono (by omega)

theorem const (ha : a ∈ R) : Band R z n a := (coeff ha).mono (Nat.zero_le _)

theorem add (ha : Band R z n a) (hb : Band R z n b) : Band R z n (a+b) := by
  unfold Band at *
  rw [mul_add]
  exact ha.add hb

theorem neg (ha : Band R z n a) : Band R z n (-a) := by
  unfold Band at *
  rw [mul_neg]; exact ha.neg

theorem sub (ha : Band R z n a) (hb : Band R z n b) : Band R z n (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem mul (ha : Band R z n a) (hb : Band R z m b) : Band R z (n+m) (a*b) := by
  unfold Band at *
  rw [pow_add, Nat.add_mul, mul_mul_mul_comm]
  exact ha.mul hb

theorem coeff_mul (ha : Band R z n a) (hb : b ∈ R) : Band R z n (b*a) := by
  rw [mul_comm]; exact ha.mul (.coeff hb)

theorem pow (ha : Band R z n a) (m : ℕ) : Band R z (n*m) (a^m) := by
  induction m with
  | zero => rw [pow_zero]; exact .const (one_mem _)
  | succ m ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul ha

theorem harmonic (ha : a ∈ R) : Band R z n (a*z^n) := by
  unfold Band
  rw [mul_left_comm, ← pow_add, ← Nat.mul_two]
  exact (Deg.X R _ _).coeff_mul ha

theorem negative (ha : a ∈ R) (hz : z ≠ 0) : Band R z n (a*(z⁻¹)^n) := by
  unfold Band
  rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  exact .const ha

theorem pair {i c d : K} (hz : z ≠ 0) (hi : i ∈ R) (hi' : i ≠ 0)
    (hc : c ∈ R) (hd : d ∈ R) (h₂ : (2 : K) ≠ 0)
    (hp : a+i*b = c*z^n) (hm : a-i*b = d*(z⁻¹)^n) :
    Band R z n a ∧ Band R z n b := by
  have h₁ := harmonic (z := z) (n := n) hc
  have h₃ := negative (n := n) hd hz
  rw [← hp] at h₁
  rw [← hm] at h₃
  have h₄ := (h₁.add h₃).coeff_mul (R.inv_mem (ofNat_mem _ 2))
  have h₅ := (h₁.sub h₃).coeff_mul (R.inv_mem (R.mul_mem (ofNat_mem _ 2) hi))
  rw [show a+i*b+(a-i*b) = 2*a by ring, inv_mul_cancel_left₀ h₂] at h₄
  rw [show a+i*b-(a-i*b) = 2*i*b by ring, inv_mul_cancel_left₀ (mul_ne_zero h₂ hi')] at h₅
  exact ⟨h₄,h₅⟩

variable {x : ℕ → K}

theorem acceleration (hx : ∀ i ∈ ratesState, Band R z (phaseGrade i) (x i)) :
    Band R z 2 (val x B) := by
  have hm : ∀ t ∈ B.terms, Band R z 2 ((t.1 : K) * Cert.mono x t.2) := by
    intro t ht
    apply Band.coeff_mul _ (intCast_mem _ _)
    have hu := Bool.and_eq_true_iff.mp phase_check
    have hl := Nat.ble_eq.mp (List.all_eq_true.mp hu.2 t ht)
    have hh (n : ℕ) : Band R z (∑ i ∈ Finset.range n, phaseGrade i * digit t.2 i)
        (∏ i ∈ Finset.range n, x i ^ digit t.2 i) := by
      induction n with
      | zero => rw [Finset.prod_range_zero]; exact .const (one_mem _)
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        apply ih.mul
        by_cases hn : digit t.2 n = 0
        · rw [hn, pow_zero]; exact .const (one_mem _)
        exact (hx n (suppOk_spec hu.1 n (term_support ht hn))).pow _
    rw [mono_eq_prod _ (le_max_right 49 t.2)]
    exact (hh _).mono (by rw [phase_sum _ _ (le_max_left _ _)]; exact hl)
  change Band R z 2 (eval x B.terms)
  revert hm
  generalize B.terms = ts
  induction ts with
  | nil => intro _; rw [eval_nil]; exact .const (zero_mem _)
  | cons t ts ih =>
    intro h'
    rw [eval_cons]
    exact (h' _ List.mem_cons_self).add (ih (fun _ ht => h' _ (List.mem_cons_of_mem _ ht)))

end Band
end QS.IndependentClock
