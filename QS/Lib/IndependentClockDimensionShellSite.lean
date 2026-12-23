module

public import QS.Lib.IndependentClockDimensionShellFlow
public import QS.Lib.ActiveClockFieldLimitRing
import Mathlib.Tactic.Linarith

/-! Boundedness of the compact coordinates at the selected place.
The guard slot is small even if the norm of the normalized pair
vanishes. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar MomentField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {D : Derivation ℤ K K} {x : ℕ → K} {j : ℕ}

structure Site (B : IntermediateField ℝ K) (o : K → ℚ) (D : Derivation ℤ K K)
    (x : ℕ → K) (j : ℕ) : Prop where
  orbit : Orbit x D
  pole : Slice.Moving B o (Slice.norm x) (Slice.entries x)
  scale : Slice.Scale x o j
  ground : ∀ i ∈ fixedState, i ≠ 4 → i ≠ 5 → i ≠ 12 → i ≠ 43 → x i ∈ B

namespace Site

variable (s : Site B o D x j)
include s

omit [CharZero K] in
theorem base {a : K} (ha : a ∈ B) : OrdGe o a 0 :=
  or_iff_not_imp_left.mpr fun hn => (s.pole.unit _ ha hn).ge

omit [CharZero K] in
theorem small : Higher o (x j)⁻¹ 0 := .inr (by
  rw [s.pole.order.inv s.scale.nz];exact neg_pos.mpr s.scale.neg)

omit [CharZero K] in
theorem norm_ne : Slice.norm x ≠ 0 := by
  have h : 24*x 43*Slice.norm x ≠ 0 := s.orbit.guard.symm ▸ one_ne_zero
  exact right_ne_zero_of_mul h

theorem guard : Higher o (x 43) 0 := by
  have hz : x 43 ≠ 0 := by
    intro hh
    have he := s.orbit.guard
    rw [hh,mul_zero,zero_mul] at he
    exact zero_ne_one he
  have ht : (24:K) ≠ 0 := by norm_num
  have hm : 24*x 43*Slice.norm x = 1 := s.orbit.guard
  have ho := s.pole.order
  have hh := congrArg o hm
  rw [ho.mul _ _ (mul_ne_zero ht hz) s.norm_ne,ho.mul _ _ ht hz,ho.one,
    s.pole.unit _ (ofNat_mem B 24) ht,s.pole.pole] at hh
  exact .inr (by linarith)

theorem coordinates (i : ℕ) (hi : i ∈ ratesState) :
    OrdGe o (point (x j)⁻¹ x i) 0 := by
  have ho := s.pole.order
  by_cases hw : i ∈ Slice.weights
  · have hg : ∀ i ∈ Slice.weights, order i = 1 := by decide +kernel
    rw [point,hg i hw,pow_one]
    simpa only [neg_add_cancel] using ho.ge_mul (OrdGe.of_eq (ho.inv s.scale.nz)) (s.scale.bound _ hw)
  by_cases hs : i = 42
  · subst i
    rw [point,show order 42 = 2 by decide]
    exact (ho.ge_mul (ho.ge_pow (OrdGe.of_eq (ho.inv s.scale.nz)) 2) s.scale.last).mono
      (by norm_num)
  have hh : ∀ i ∈ ratesState, i ∉ Slice.weights → i ≠ 42 →
      order i = 0 ∧ i ∈ fixedState ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 12 := by decide +kernel
  obtain ⟨he,hf,hx,hp,hv⟩ := hh i hi hw hs
  rw [point,he,pow_zero,one_mul]
  by_cases hz : i = 43
  · subst i; exact s.guard.ge
  exact s.base (s.ground _ hf hx hp hv hz)

omit [CharZero K] in
theorem integer (a : ℤ) (hn : (a:K) ≠ 0) : o (a:K) = 0 :=
  s.pole.unit _ (intCast_mem B _) hn

end Site

end QS.IndependentClock.Shell
