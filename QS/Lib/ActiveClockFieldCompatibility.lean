module

public import QS.Lib.ActiveClockFieldCorrectionScale
public import QS.Lib.ActiveClockFieldSecondF
public import QS.Lib.ActiveClockFieldSecondM
public import QS.Lib.ActiveClockFieldReality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Eliminate the translated coordinates from the four second-order rows. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}

def B₂ (x : ℕ → K) :=
  (64*x 25 - 32*x 27 + 16*x 37 + 37)*x 0 ^ 2 - 84*W x

def B₃ (x : ℕ → K) :=
  32*x 47*x 19*x 0 ^ 2 + 228*x 2*W x - 185*x 2*x 0 ^ 2

namespace Signed

variable [CharZero K] (s : Signed x δ o)
include s

theorem e2 : Higher o (lin x 3 (-1) (R x)) 2 := by
  have h := s.e_lead s.bounds.1
  norm_num at h
  exact h

theorem f2 : Higher o (lin x 28 (-12) (fc x)) 2 := by
  have h := s.difference (by norm_num) le_rfl s.bounds.1 s.bounds.2 f_check
    s.dF_val (fTarget_val x)
  have hh := s.estF 2 0 s.bounds.2 s.gv (by norm_num)
  rw [add_zero, Rat.cast_ofNat] at hh
  have h₁ := (s.mul hh (s.nat 8)).sub s.order h
  have h₂ := (s.mul s.Jerror (s.nat 16)).mul_ge s.order s.bounds.2
  rw [zero_add] at h₂
  convert h₁.sub s.order h₂ using 1
  unfold lin
  push_cast; ring

theorem c2 : Higher o (lin x 20736 6912 (cc x)) 2 :=
  s.c_lead (by norm_num) le_rfl s.bounds.1 s.bounds.2

theorem m2 : Higher o (lin x (-86400*x 1^2) (127872*x 1^2) (mc x)) 2 := by
  have h₁ := s.truncated m_support
  rw [s.partly_val (Bool.and_eq_true_iff.mp m_support).1] at h₁
  have h₂ := s.difference (by norm_num) le_rfl s.bounds.1 s.bounds.2 m_check
    s.reduced_val (mTarget_val x)
  have h := h₁.add s.order h₂
  rw [sub_add_sub_cancel, zero_sub] at h
  simpa only [neg_neg] using h.neg s.order

theorem fminus : Higher o (lin x 28 (-12) (fc x) - 12 * lin x 3 (-1) (R x)) 2 :=
  s.f2.sub s.order (s.mul s.e2 (s.nat 12))

theorem first : Higher o (B₂ x * x 44 ^ 2) 2 := by
  have h := (s.c2.add s.order (s.mul s.e2 (s.nat 6912))).add s.order
    (s.mul s.fminus (s.nat 5184))
  apply s.remove (by decide : (-384 : ℤ) ≠ 0)
  convert h using 1
  unfold B₂ lin cc fc L
  push_cast; ring

omit s [CharZero K] in
theorem combine (x : ℕ → K) (hk : x 0 * x 1 = 1) (hn : x 2 * x 3 = 1) :
    -36*(B₃ x*x 44^2) =
      x 2*x 0^2 * lin x (-86400*x 1^2) (127872*x 1^2) (mc x) +
      127872*x 2 * lin x 3 (-1) (R x) +
      37152*x 2 * (lin x 28 (-12) (fc x) - 12*lin x 3 (-1) (R x)) +
      2868*x 2 * (B₂ x*x 44^2) := by
  have hk' : x 0 ^ 2 * x 1 ^ 2 = 1 := by rw [← mul_pow, hk, one_pow]
  unfold B₃ B₂ lin mc fc L
  linear_combination x 2 * (86400*x 47*x 48 - 127872*x 47*x 49 +
    (127872*R x-84096*W x)*x 44^2) * hk' + 1152*x 0^2*x 19*x 47*x 44^2 * hn

theorem second : Higher o (B₃ x * x 44 ^ 2) 2 := by
  have hn := s.fixed 2 (by decide)
  have h := (((s.mul s.m2 (s.times₀ hn (s.square (s.fixed 0 (by decide))))).add s.order
    (s.mul s.e2 (s.times₀ (s.nat 127872) hn))).add s.order
    (s.mul s.fminus (s.times₀ (s.nat 37152) hn))).add s.order
    (s.mul s.first (s.times₀ (s.nat 2868) hn))
  apply s.remove (by decide : (-36 : ℤ) ≠ 0)
  push_cast at h ⊢
  rw [combine x s.model.guard_k s.model.guard_nu]
  exact h

omit [CharZero K] in
theorem cancel_H {a : K} (h : Higher o (a * x 44 ^ 2) 2) : Higher o a 0 := by
  have hn := left_ne_zero_of_mul (s.guard ▸ (one_ne_zero : (1 : K) ≠ 0) : x 44 * x 12 ≠ 0)
  have ht : o (x 44 ^ 2) = 2 := by rw [s.order.pow hn, s.oh]; norm_num
  exact Higher.cancel_at s.order (pow_ne_zero _ hn) ht (by rw [add_zero,mul_comm]; exact h)

theorem identities (h₂ : B₂ x ≠ 0 → o (B₂ x) = 0) (h₃ : B₃ x ≠ 0 → o (B₃ x) = 0) :
    Resonance x (x 47) := by
  have he : B₂ x = 0 := by
    by_contra hn
    exact (s.cancel_H s.first).exact_false hn (h₂ hn)
  have hf : B₃ x = 0 := by
    by_contra hn
    exact (s.cancel_H s.second).exact_false hn (h₃ hn)
  exact ⟨s.j, sub_eq_zero.mp he, hf⟩

end Signed

end QS.ActiveClock.Torsion
