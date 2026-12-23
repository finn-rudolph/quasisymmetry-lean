module

public import QS.Lib.ActiveClockFieldTorsionFilter
import Mathlib.Tactic.Ring

/-! Extend a Laurent jet by its projective coordinates. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open Cert RowLift MomentField

noncomputable section

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}

def N₁ (x : ℕ → K) (j : K) := P x + j*N x
def E (x : ℕ → K) (j : K) := U x - j + P x * H x
def F (x : ℕ → K) (j : K) := V x - j + 2 * N₁ x j * H x

def point (x : ℕ → K) (δ : Derivation ℤ K K) (j : K) (i : ℕ) : K :=
  match i with
  | 40 => P x
  | 41 => δ (P x)
  | 42 => δ (δ (P x))
  | 43 => δ (δ (δ (P x)))
  | 44 => H x
  | 45 => U x
  | 46 => V x
  | 47 => j
  | 48 => E x j
  | 49 => F x j
  | _ => x i

theorem point_eq (x : ℕ → K) (δ : Derivation ℤ K K) (j : K) {i : ℕ} (hi : i < 40) :
    point x δ j i = x i := by unfold point; split <;> first | rfl | omega

theorem point_eval (x : ℕ → K) (δ : Derivation ℤ K K) (j : K)
    {p : CPoly} (h : orAll p < 256 ^ 40) :
    eval (point x δ j) p = eval x p := by
  apply eval_match
  intro i hi
  apply point_eq
  by_contra! h'
  exact hi (by rw [digit, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) h'))])

theorem frame_point (h : Model x δ) (hh : Reduced x) (hn : x 12 ≠ 0) (j : K) :
    Frame (point x δ j) δ where
  model := ⟨h.d_k, h.d_ki, h.d_x, h.d_P0, h.d_P1, h.d_P2, h.d_P3, h.d_P4, h.d_P5,
    h.d_T0, h.d_T1, h.d_T2, h.d_T3, h.d_T4, h.d_T5, h.d_a, h.d_b, h.d_c, h.d_d,
    h.d_nu, h.d_ni, h.d_b20, h.d_b11, h.d_b02, h.d_c30, h.d_c21, h.d_c12, h.d_I2,
    h.d_I4, h.d_pp, h.guard_k, h.guard_nu⟩
  rows := ⟨(point_eval x δ j (p := jet_Q2_0) (by decide +kernel)).trans hh.q,
    (point_eval x δ j (p := jet_C_0) (by decide +kernel)).trans hh.c,
    (point_eval x δ j (p := jet_M_0) (by decide +kernel)).trans hh.m⟩
  p := rfl
  p1 := rfl
  p2 := rfl
  p3 := rfl
  h := rfl
  u := rfl
  vel := rfl
  ne := hn

structure Tame (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) : Prop extends Frame x δ where
  order : IsOrder o
  scalar : ∀ q : ℚ, (q : K) ≠ 0 → o (q : K) = 0
  fixed : ∀ i ∈ fixedSlots, OrdGe o (x i) 0
  oh : o (x 44) = 1

theorem AtY.tame (p : AtY x δ o) (j : K) : Tame (point x δ j) δ o := by
  refine ⟨frame_point p.model p.rows p.ne j, p.order, p.scalar, ?_, p.h_order⟩
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · have hl : i < 40 := by
      simp only [coeffs, List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    rw [point_eq x δ j hl]
    exact p.ge i h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact or_iff_not_imp_left.mpr fun hn => (p.jets 0 hn).ge
    · exact or_iff_not_imp_left.mpr fun hn => (p.jets 1 hn).ge
    · exact or_iff_not_imp_left.mpr fun hn => (p.jets 2 hn).ge
    · exact or_iff_not_imp_left.mpr fun hn => (p.jets 3 hn).ge

namespace Tame

variable (p : Tame x δ o)
include p

theorem ints (a : ℤ) : OrdGe o (a : K) 0 := by
  apply or_iff_not_imp_left.mpr
  intro h
  have h' := p.scalar a
  rw [Rat.cast_intCast] at h'
  exact (h' h).ge

theorem remove [CharZero K] {a : K} {t : ℚ} {n : ℤ} (hn : n ≠ 0)
    (h : Higher o ((n : K)*a) t) : Higher o a t := by
  have h₁ := p.scalar n
  rw [Rat.cast_intCast] at h₁
  exact Higher.cancel p.order (Int.cast_ne_zero.mpr hn) (h₁ (Int.cast_ne_zero.mpr hn)) h

omit p in
theorem scale_fixed {i : ℕ} (hi : i ∈ fixedSlots) (t : ℚ) : scale t i = 0 := by
  have hl : i ≤ 43 := by
    simp only [fixedSlots, List.mem_append, coeffs, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  simp only [scale, ite_eq_right (show i ≠ 44 by omega), ite_eq_right (show i ≠ 45 by omega),
    ite_eq_right (show i ≠ 46 by omega), ite_eq_right (show i ≠ 48 by omega),
    ite_eq_right (show i ≠ 49 by omega), zero_add]

theorem uv_form (u v : K) (t : ℚ)
    (hu : Initial o (x 45) u t) (hv : Initial o (x 46) v t) :
    ∀ i ∈ uv, Initial o (x i) (if i = 45 then u else if i = 46 then v else x i) (scale t i) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · have hl : i ≤ 43 := by
      simp only [fixedSlots, List.mem_append, coeffs, List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    rw [scale_fixed h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Initial.refl (p.fixed i h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · simpa [scale] using Initial.refl (OrdGe.of_eq p.oh)
    · simpa [scale] using hu
    · simpa [scale] using hv

theorem uv_bound (t : ℚ) (hu : OrdGe o (x 45) t) (hv : OrdGe o (x 46) t) :
    ∀ i ∈ uv, OrdGe o (x i) (scale t i) :=
  fun i hi => (p.uv_form _ _ _ (Initial.refl hu) (Initial.refl hv) i hi).bound

end Tame

end

end QS.ActiveClock.Torsion
