module

public import QS.Lib.ParticularAlgSymbols
import Mathlib.Tactic.Ring

/-! Jets at an independent tilt. A = p − x, B = D A and C = D B,
so that the first three jets of an algebraic function f(k) are
A E f, B E f + A² E² f, C E f + 3AB E² f + A³ E³ f. -/

@[expose] public section

namespace QS.ParticularAlg.Tilt

open TaylorField LaurentSeries Symbols

noncomputable section

def input (c : ℕ → ℂ) (k n x p p₁ p₂ p₃ T T₁ T₂ T₃ : Germ) : ℕ → Germ
  | 0 => k
  | 1 => k⁻¹
  | 2 => n
  | 4 => x
  | 5 => p
  | 6 => p₁
  | 7 => p₂
  | 8 => p₃
  | 12 => T
  | 13 => T₁
  | 14 => T₂
  | 15 => T₃
  | i => algebraMap ℂ Germ (c i)

def W (k n T : Germ) := -k⁻¹ ^ 4 * n^2 + 2 * k⁻¹ ^ 2 * n * T + n^2

def initial (c : ℕ → ℂ) (k n x p T : Germ) : ℕ → Germ :=
  input c k n x p (derivative ℂ p) (derivative ℂ (derivative ℂ p))
    (derivative ℂ (derivative ℂ (derivative ℂ p))) T (derivative ℂ T)
    (derivative ℂ (derivative ℂ T)) (derivative ℂ (derivative ℂ (derivative ℂ T)))

def last₂ (E : Derivation ℂ Germ Germ) (f : Germ) := E (E f) - E f

def last₃ (E : Derivation ℂ Germ Germ) (f : Germ) := -2 * E f + 3 * E (E f) - E (E (E f))

def first₂ (E : Derivation ℂ Germ Germ) (p w f : Germ) :=
  (p * E p - w) * E f + p^2 * E (E f)

def high (c : ℕ → ℂ) (E : Derivation ℂ Germ Germ) (k n p T : Germ) : ℕ → Germ :=
  input c k n 1 p (-(E p)) (last₂ E p) (last₃ E p)
    T (-(E T)) (last₂ E T) (last₃ E T)

def low (c : ℕ → ℂ) (E : Derivation ℂ Germ Germ) (k n p T a b : Germ) : ℕ → Germ :=
  input c k n 0 p (p * E p) (first₂ E p (W k n T) p) a
    T (p * E T) (first₂ E p (W k n T) T) b

structure Motion (k n x p T : Germ) (E : Derivation ℂ Germ Germ) : Prop where
  rate : ∀ f, derivative ℂ f = (p-x) * E f
  euler : E k = k
  riccati : derivative ℂ x = x^2 + W k n T
  n_mem : n ∈ alg k
  p_mem : p ∈ alg k
  T_mem : T ∈ alg k

namespace Motion

variable {k n x p T f : Germ} {E : Derivation ℂ Germ Germ} (h : Motion k n x p T E)

include h

theorem W_mem : W k n T ∈ alg k := by
  unfold W
  have hi := inv_mem (self_mem k)
  exact add_mem (add_mem (mul_mem (neg_mem (pow_mem hi 4)) (pow_mem h.n_mem 2))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem hi 2)) h.n_mem) h.T_mem))
    (pow_mem h.n_mem 2)

private theorem A : Term k x 1 (p-x) p (-1) := by
  simpa only [sub_zero, zero_sub] using
    ((Term.const h.p_mem).raise (m := 1) (by decide)).sub (Term.variable_x k x)

theorem first_jet (hf : f ∈ alg k) :
    Term k x 1 (derivative ℂ f) (p * E f) (-(E f)) := by
  rw [h.rate]
  have hk : E k ∈ alg k := by rw [h.euler]; exact self_mem _
  convert h.A.mul (Term.const (derivation_mem hk hf)) using 1
  ring

private theorem dx : Term k x 2 (derivative ℂ x) (W k n T) 1 := by
  rw [h.riccati]
  have h' := ((Term.variable_x k x).pow 2).add ((Term.const h.W_mem).raise (m := 2) (by decide))
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, zero_add, add_zero]
    using h'

private theorem B : Term k x 2 (derivative ℂ (p-x)) (p * E p - W k n T) (-1) := by
  rw [map_sub]
  simpa only [zero_sub] using (((h.first_jet h.p_mem).raise (m := 2) (by decide)).sub h.dx)

private theorem second_identity (f : Germ) :
    derivative ℂ (derivative ℂ f) =
      derivative ℂ (p-x) * E f + (p-x)^2 * E (E f) := by
  rw [h.rate f, TaylorField.derivative_mul, h.rate (E f)]
  ring

theorem second_jet (hf : f ∈ alg k) :
    Term k x 2 (derivative ℂ (derivative ℂ f)) (first₂ E p (W k n T) f) (last₂ E f) := by
  have hk : E k ∈ alg k := by rw [h.euler]; exact self_mem _
  have hf' := derivation_mem hk hf
  rw [h.second_identity]
  convert (h.B.mul (.const hf')).add ((h.A.pow 2).mul (.const (derivation_mem hk hf'))) using 1
  · rfl
  · unfold last₂
    ring

omit h in
private theorem keep_high {a b c y : Germ} {m : ℕ} (h : Term k x m f a b)
    (hy : y = f) (hc : c = b) : ∃ a, Term k x m y a c := ⟨_, hy.symm ▸ hc.symm ▸ h⟩

private theorem C : ∃ b, Term k x 3 (derivative ℂ (derivative ℂ (p-x))) b (-2) := by
  have he : derivative ℂ (derivative ℂ x) =
      2 * x * derivative ℂ x + derivative ℂ (W k n T) := by
    rw [h.riccati, map_add, derivative_pow x 1, h.riccati]
    ring
  have ht := (Term.const (x := x) (ofNat_mem (alg k) 2)).mul ((Term.variable_x k x).mul h.dx)
  have hu := ht.add ((h.first_jet h.W_mem).raise (m := 3) (by decide))
  have hv := ((h.second_jet h.p_mem).raise (m := 3) (by decide)).sub hu
  rw [map_sub, map_sub, he]
  exact keep_high hv (by ring) (by ring)

private theorem third_identity (f : Germ) :
    derivative ℂ (derivative ℂ (derivative ℂ f)) =
      derivative ℂ (derivative ℂ (p-x)) * E f +
      3 * ((p-x) * derivative ℂ (p-x)) * E (E f) + (p-x)^3 * E (E (E f)) := by
  rw [h.second_identity f, map_add, TaylorField.derivative_mul,
    TaylorField.derivative_mul, derivative_pow (p-x) 1, h.rate (E f), h.rate (E (E f))]
  ring

theorem third_jet (hf : f ∈ alg k) :
    ∃ b, Term k x 3 (derivative ℂ (derivative ℂ (derivative ℂ f))) b (last₃ E f) := by
  have hk : E k ∈ alg k := by rw [h.euler]; exact self_mem _
  have hf' := derivation_mem hk hf
  have hf'' := derivation_mem hk hf'
  obtain ⟨b, hb⟩ := h.C
  have h3 := (Term.const (x := x) (ofNat_mem (alg k) 3)).mul (h.A.mul h.B)
  have hv := ((hb.mul (.const hf')).add (h3.mul (.const hf''))).add
    ((h.A.pow 3).mul (.const (derivation_mem hk hf'')))
  rw [h.third_identity f]
  exact keep_high hv rfl (by unfold last₃; ring)

theorem all_jets (c : ℕ → ℂ) :
    ∃ a b, ∀ i ∈ slots, Term k x (weight i) (initial c k n x p T i)
      (low c E k n p T a b i) (high c E k n p T i) := by
  obtain ⟨a, ha⟩ := h.third_jet h.p_mem
  obtain ⟨b, hb⟩ := h.third_jet h.T_mem
  refine ⟨a, b, ?_⟩
  intro i hi
  simp only [slots, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact .const (self_mem k)
  · exact .const (inv_mem (self_mem k))
  · exact .const h.n_mem
  · exact .const (const_mem k (c 3))
  · exact .variable_x _ _
  · exact .const h.p_mem
  · exact h.first_jet h.p_mem
  · exact h.second_jet h.p_mem
  · exact ha
  · exact .const h.T_mem
  · exact h.first_jet h.T_mem
  · exact h.second_jet h.T_mem
  · exact hb
  all_goals exact .const (const_mem k _)

end Motion

end

end QS.ParticularAlg.Tilt
