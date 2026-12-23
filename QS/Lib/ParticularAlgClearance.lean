module

public import QS.Lib.ParticularAlgEdges
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clearing the fourth-order pole of 3Q₂ after specializing X to zero.
The coefficient of k² left over after the singular combination has been
removed is a linear combination of p and T with bounded coefficients.
This is important in the last case G proportional to k². -/

@[expose] public section

namespace QS.ParticularAlg.Tilt

open Cert RowLift Symbols

noncomputable section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Germ Γ} {E : Derivation ℂ Germ Germ}
  {k n p T a b : Germ} {c : ℕ → ℂ}

def middle (n p T : Germ) (E : Derivation ℂ Germ Germ) (x : ℕ → Germ) : Germ :=
  p * eval x first.poly + T * (eval x second.poly - 8 * n * E (norm p T))

def tail (k n p T : Germ) (E : Derivation ℂ Germ Germ) (c : ℕ → ℂ) (x : ℕ → Germ) : Germ :=
  4 * (p * E p - n^2) * E (norm p T) +
    p^2 * (2 * E (norm p T) - profile c * k^2 - 8 * (E p * E p + E T * E T)) +
    eval x remainder

private theorem clear_arith (hk : k ≠ 0) (F H R : Germ)
    (h₀ : 8 * (p * first₂ E p (W k n T) p + T * first₂ E p (W k n T) T) +
      8 * (k⁻¹ ^ 4 * n ^ 2 * (p ^ 2 + T ^ 2)) +
      k⁻¹ ^ 2 * (n ^ 2 * profile c + p * F + T * H) + R = 0)
    (hq : 4 * E (E (norm p T)) - 2 * E (norm p T) + profile c * k^2 = 0) :
    n^2 * (8 * norm p T + 4 * E (norm p T) + profile c * k^2) +
    k^2 * (p * F + T * (H - 8 * n * E (norm p T))) +
    k^4 * (4 * (p * E p - n^2) * E (norm p T) +
      p^2 * (2 * E (norm p T) - profile c * k^2 - 8 * (E p * E p + E T * E T)) + R) = 0 := by
  rw [norm_second, norm_deriv] at hq
  rw [norm_deriv, norm]
  unfold first₂ W at h₀
  linear_combination (norm := (field_simp; ring)) k^4 * h₀ - k^4 * p^2 * hq

private theorem clear_identity (hk : k ≠ 0)
    (h₀ : eval (low c E k n p T a b) jet_Q2_0 = 0)
    (hq : 4 * E (E (norm p T)) - 2 * E (norm p T) + profile c * k^2 = 0) :
    n^2 * (8 * norm p T + 4 * E (norm p T) + profile c * k^2) +
    k^2 * middle n p T E (low c E k n p T a b) +
    k^4 * tail k n p T E c (low c E k n p T a b) = 0 := by
  unfold middle tail
  refine clear_arith (n := n) (p := p) (T := T) (E := E) (c := c) hk
    (eval (low c E k n p T a b) first.poly)
    (eval (low c E k n p T a b) second.poly) (eval (low c E k n p T a b) remainder)
    ?_ hq
  rw [singular_eq] at h₀
  exact h₀

private theorem eval_bounded {R : Subring Germ} {x : ℕ → Germ} {r : CPoly}
    (h : ∀ t ∈ r, ∀ i, digit t.2 i ≠ 0 → x i ∈ R) : eval x r ∈ R := by
  induction r with
  | nil => rw [eval_nil]; exact zero_mem _
  | cons t r ih =>
    rw [eval_cons]
    refine add_mem (mul_mem (intCast_mem R _) ?_) (ih fun _ hu => h _ (List.mem_cons_of_mem _ hu))
    unfold mono
    apply prod_mem
    intro i _
    by_cases hi : digit t.2 i = 0
    · rw [hi, pow_zero]
      exact one_mem _
    exact pow_mem (h t List.mem_cons_self i hi) _

private theorem bounded_of_support {R : Subring Germ} {x : ℕ → Germ} {r : CPoly}
    (hr : suppOk regularSlots 39 (orAll r) = true)
    (hx : ∀ i ∈ regularSlots, x i ∈ R) : eval x r ∈ R :=
  eval_bounded fun _ ht i hi => hx i
    (suppOk_spec hr i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))

private theorem regular_inputs {R : Subring Germ} (hc : ∀ z : ℂ, algebraMap ℂ Germ z ∈ R)
    (hk : k ∈ R) (hn : n ∈ R) (hp : p ∈ R) (ht : T ∈ R) (hp' : E p ∈ R) (ht' : E T ∈ R)
    (c : ℕ → ℂ) (a b : Germ) : ∀ i ∈ regularSlots, low c E k n p T a b i ∈ R := by
  intro i hi
  simp only [regularSlots, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact hk
  · exact hn
  · exact zero_mem _
  · exact hp
  · exact mul_mem hp hp'
  · exact ht
  · exact mul_mem hp ht'
  all_goals simp only [low, input]; exact hc _

private theorem bounded_profile {R : Subring Germ} (hc : ∀ z : ℂ, algebraMap ℂ Germ z ∈ R)
    (c : ℕ → ℂ) : profile c ∈ R := by
  unfold profile
  exact sub_mem (add_mem (sub_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) (hc _)))
    (mul_mem (ofNat_mem _ _) (hc _))) (hc _)

private theorem remaining {R : Subring Germ} (hc : ∀ z : ℂ, algebraMap ℂ Germ z ∈ R)
    (hk : k ∈ R) (hn : n ∈ R) (hp : p ∈ R) (ht : T ∈ R) (hp' : E p ∈ R) (ht' : E T ∈ R)
    (c : ℕ → ℂ) (a b : Germ) :
    eval (low c E k n p T a b) first.poly ∈ R ∧
    eval (low c E k n p T a b) second.poly - 8 * n * E (norm p T) ∈ R ∧
    tail k n p T E c (low c E k n p T a b) ∈ R := by
  have hh := regular_inputs hc hk hn hp ht hp' ht' c a b
  have hu : E (norm p T) ∈ R := by
    rw [norm_deriv]
    exact add_mem (mul_mem (mul_mem (ofNat_mem _ _) hp) hp')
      (mul_mem (mul_mem (ofNat_mem _ _) ht) ht')
  refine ⟨bounded_of_support first_regular hh,
    sub_mem (bounded_of_support second_regular hh)
      (mul_mem (mul_mem (ofNat_mem _ _) hn) hu), ?_⟩
  unfold tail
  refine add_mem (add_mem ?_ ?_) (bounded_of_support rest_regular hh)
  · exact mul_mem (mul_mem (ofNat_mem _ _) (sub_mem (mul_mem hp hp') (pow_mem hn _))) hu
  · exact mul_mem (pow_mem hp _)
      (sub_mem (sub_mem (mul_mem (ofNat_mem _ _) hu)
        (mul_mem (bounded_profile hc c) (pow_mem hk _)))
        (mul_mem (ofNat_mem _ _) (add_mem (mul_mem hp' hp') (mul_mem ht' ht'))))

private theorem tail_bounds (o : Origin k E v) (hn : v n = 1) {P : Prop}
    (hp : Size v P p) (ht : Size v P T) (hp' : Size v P (E p)) (ht' : Size v P (E T))
    (c : ℕ → ℂ) (a b : Germ) :
    Size v P (middle n p T E (low c E k n p T a b)) ∧
    v (tail k n p T E c (low c E k n p T a b)) ≤ 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := remaining (R := v.valuationSubring.toSubring)
    (E := E) (k := k) (p := p) (T := T) (n := n)
    o.bounded o.small.le hn.le hp.1 ht.1 hp'.1 ht'.1 c a b
  refine ⟨?_, h₃⟩
  unfold middle
  rw [mul_comm p, mul_comm T]
  exact (hp.mul (y := eval (low c E k n p T a b) first.poly) h₁).add
    (ht.mul (y := eval (low c E k n p T a b) second.poly - 8 * n * E (norm p T)) h₂)

theorem clearance (o : Origin k E v) (hn : v n = 1)
    (h₀ : eval (low c E k n p T a b) jet_Q2_0 = 0)
    (hq : 4 * E (E (norm p T)) - 2 * E (norm p T) + profile c * k^2 = 0) :
    Leading.Clearance v E k (norm p T) (E (norm p T)) (profile c) p T := by
  intro t P _ hsize hp ht hp' ht'
  obtain ⟨hm, hr⟩ := tail_bounds o hn hp ht hp' ht' c a b
  have he : n^2 * ((8 * norm p T + 4 * E (norm p T) + profile c * k^2) / t) =
      -((k^2/t) * (middle n p T E (low c E k n p T a b) + k^2 * tail k n p T E c (low c E k n p T a b))) := by
    linear_combination (1/t) * (clear_identity o.nonzero h₀ hq)
  have hk : v (k^2 * tail k n p T E c (low c E k n p T a b)) < 1 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le hr).trans_lt (pow_lt_one₀ zero_le o.small (by decide))
  have hz := congrArg v he
  rw [map_mul, map_pow, hn, one_pow, one_mul, v.map_neg, map_mul] at hz
  rw [hz]
  rcases hsize with h | ⟨h, hP⟩
  · exact (mul_le_of_le_one_right zero_le (v.map_add_le hm.1 hk.le)).trans_lt h
  · exact (mul_le_of_le_one_left zero_le h).trans_lt (v.map_add_lt (hm.2 hP) hk)

end

end QS.ParticularAlg.Tilt
