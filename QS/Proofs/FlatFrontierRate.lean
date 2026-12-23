module

public import QS.Proofs.FlatFrontierActiveSeq
import QS.Proofs.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Restore all polynomial frequency weights after the sequential
argument. The exponents and the frequency cutoff are independent of the weight. -/

@[expose] public section

namespace QS.FrontierSeq

open Set FlatCollar

def AtLevel (d : FlatCollar) (f : Modes) : Prop :=
  ∀ q : Sample d, (∀ i, q.x i = q.τ i) → q.Big f → False

def Rate (d : FlatCollar) (f : Modes) (k : ℝ) (N : ℕ) : Prop :=
  ∀ b ∈ Ioc 1 k, ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε,
    ∀ τ ∈ Ioc 0 η, ∀ a : ℝ, ∀ n : ℤ, n ≠ 0 → (N : ℝ) ≤ |(n : ℝ)| →
      ‖f n (τ,a)‖ ≤ C * |(n : ℝ)| ^ (0 - (m:ℝ)) * d.F τ ^ b

theorem mix_weights {F x y C k a b : ℝ} (hC : 0 < C) (h0 : 0 ≤ F) (h1 : F ≤ 1)
    (hx : 0 < x) (hy : 0 ≤ y) (_ha : 0 < a) (hk : 0 < k) (hb : 0 < b)
    (hm : b ≤ (k + a) / 2) (hy' : y ≤ F ^ k) (h : x ^ 2 * y ≤ C * F ^ a) :
    y ≤ (C+1) * x⁻¹ * F ^ b := by
  by_cases hz : F = 0
  · rw [hz, Real.zero_rpow hk.ne'] at hy'
    rw [hz, Real.zero_rpow hb.ne', mul_zero]
    exact hy'
  have hf := lt_of_le_of_ne h0 (Ne.symm hz)
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hx]
  have hsq : (y*x)^2 ≤ ((C+1) * F ^ b)^2 := by
    calc (y*x)^2 = y * (x^2 * y) := by ring
      _ ≤ F ^ k * (C * F ^ a) :=
        mul_le_mul hy' h (by positivity) (by positivity)
      _ = C * F ^ (k+a) := by rw [Real.rpow_add hf]; ring
      _ ≤ (C+1)^2 * F ^ (b*2) := mul_le_mul (by nlinarith)
        (Real.rpow_le_rpow_of_exponent_ge hf h1 (by linarith)) (by positivity) (by positivity)
      _ = ((C+1) * F ^ b)^2 := by rw [Real.rpow_mul h0,Real.rpow_two,mul_pow]
  exact le_of_sq_le_sq hsq (by positivity)

theorem rate {d : FlatCollar} (hv : d.Valid)
    (hF : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    {f : Modes} (h : d.ModeBound 1 {f}) (ha : AtLevel d f) :
    ∃ k : ℝ, 1 < k ∧ ∃ N : ℕ, Rate d f k N := by
  obtain ⟨k,hk,N,w,hw,hh⟩ := improves_of_test (L := fun τ x => x = τ) hv hF
    (mode_zero h _) ha
  obtain ⟨s,hs,hs'⟩ := d.F_small hv 1 one_pos
  obtain ⟨γ,h0,hγ⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hk))
  have hg := hγ.trans_le (min_le_left _ _)
  have hg' := hγ.trans_le (min_le_right _ _)
  refine ⟨(k + (1-γ)) / 2,by linarith,N,?_⟩
  intro b hb m
  obtain ⟨C,hC,v,hv',h'⟩ := h.2 (m*2) 0 γ h0 hg hg
  refine ⟨C+1,by positivity,min w (min s v),⟨lt_min hw.1 (lt_min hs.1 hv'.1),
    (min_le_left _ _).trans hw.2⟩,?_⟩
  rintro τ ⟨ht,ht'⟩ a n hn hN
  simp only [le_min_iff] at ht'
  have H := h' τ ⟨ht,ht'.2.2⟩ _ rfl n hn (τ,a) ⟨ht.le,le_rfl⟩ 0 le_rfl
  rw [norm_iteratedFDeriv_zero,pow_mul] at H
  rw [zero_sub,Real.rpow_neg (abs_nonneg _),Real.rpow_natCast]
  exact mix_weights hC (d.F_nonneg_of_valid hv _ ⟨ht,ht'.1.trans hw.2⟩)
    (hs' τ ⟨ht,ht'.2.1⟩) (pow_pos (zero_lt_one.trans_le (FrontierRows.one_le hn)) _)
    (norm_nonneg _) (by linarith) (by linarith) (zero_lt_one.trans hb.1) hb.2
    (hh τ ⟨ht,ht'.1⟩ τ ⟨ht.le,le_rfl⟩ rfl a n hn hN) H

end QS.FrontierSeq
