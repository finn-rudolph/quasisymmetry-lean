module

public import QS.Data.QuarticExample
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A root for the particular conic. The parameter t is -n. Use a rational interval on which the
strict signs already follow from bounding each monomial separately. -/

@[expose] public section

namespace QS.QuarticExample

open Cert

noncomputable section

def polynomial (t : ℝ) : CPoly → ℝ
  | [] => 0
  | (c,e) :: p => (c : ℝ) * t ^ e + polynomial t p

def read (p : Scaled) (t : ℝ) := polynomial t p.num / p.den

theorem poly_eval (x : ℕ → ℝ) {p : CPoly} (hp : p.all (fun z => decide (z.2 < 256)) = true) :
    eval x p = polynomial (x 0) p := by
  have pow (m : ℕ) (hm : m < 256) : mono x m = (x 0) ^ m := by
    induction m with
    | zero => simp [mono_zero]
    | succ m ih =>
      have hd : digit m 0 < 255 := by rw [digit_zero, Nat.mod_eq_of_lt (by omega)]; omega
      simpa only [pow_zero, ih (by omega), pow_succ] using mono_add_unit x m 0 hd
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨c,e⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [eval_cons, pow _ hp.1, ih hp.2, polynomial]

theorem represents_read (x : ℕ → ℝ) {p : Scaled} (hd : p.den ≠ 0)
    (hp : p.num.all (fun z => decide (z.2 < 256)) = true) :
    p.Represents x (read p (x 0)) := by
  rw [Scaled.Represents, read, poly_eval x hp, mul_div_cancel₀ _ (by exact_mod_cast hd)]

private def bound (a b : ℝ) : CPoly → ℝ
  | [] => 0
  | (c,e) :: p => (c : ℝ) * (if 0 ≤ c then a else b) ^ e + bound a b p

private theorem bounds {a t b : ℝ} (ha : 0 ≤ a) (hl : a ≤ t) (hu : t ≤ b) (p : CPoly) :
    bound a b p ≤ polynomial t p ∧ polynomial t p ≤ bound b a p := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons w p ih =>
    obtain ⟨c,e⟩ := w
    have h₁ := pow_le_pow_left₀ ha hl e
    have h₂ := pow_le_pow_left₀ (ha.trans hl) hu e
    simp only [polynomial, bound]
    split_ifs with hc
    · have h : (0 : ℝ) ≤ c := by exact_mod_cast hc
      exact ⟨add_le_add (mul_le_mul_of_nonneg_left h₁ h) ih.1,
        add_le_add (mul_le_mul_of_nonneg_left h₂ h) ih.2⟩
    · have h : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
      exact ⟨add_le_add (mul_le_mul_of_nonpos_left h₂ h) ih.1,
        add_le_add (mul_le_mul_of_nonpos_left h₁ h) ih.2⟩

def equation (t : ℝ) : ℝ := Input.constant + polynomial t Input.tail

private def lo : ℝ := 531/1000
private def hi : ℝ := 532/1000

private theorem continuous_equation : Continuous equation := by
  have hp (p : CPoly) : Continuous (fun t => polynomial t p) := by
    induction p with
    | nil => exact continuous_const
    | cons w p ih =>
      obtain ⟨c,e⟩ := w
      exact (continuous_const.mul (continuous_id.pow e)).add ih
  exact continuous_const.add (hp Input.tail)

/-- The small positive root gives A > 1, nonzero shear and nonzero second
pressure coefficient. No root-count or uniqueness assertion is required. -/
theorem root : ∃ t : ℝ, 0 < t ∧ equation t = 0 ∧ 1 < read Input.amp t ∧
    read Input.j2 t < 0 ∧ read Input.pp2 t < 0 := by
  have h₁ : equation lo ≤ 0 := by norm_num [equation, Input.constant, Input.tail, polynomial, lo]
  have h₂ : 0 ≤ equation hi := by norm_num [equation, Input.constant, Input.tail, polynomial, hi]
  obtain ⟨t, ⟨hl,hu⟩, he⟩ := intermediate_value_Icc (show lo ≤ hi by norm_num [lo, hi])
    continuous_equation.continuousOn ⟨h₁, h₂⟩
  have hp : 0 < lo := by norm_num [lo]
  have hb := bounds hp.le hl hu
  refine ⟨t, hp.trans_le hl, he, ?_, ?_, ?_⟩
  · rw [read, lt_div_iff₀ (by norm_num [Input.amp])]
    exact lt_of_lt_of_le (by norm_num [Input.amp, bound, lo, hi]) (hb Input.amp.num).1
  · rw [read, div_lt_iff₀ (by norm_num [Input.j2])]
    exact lt_of_le_of_lt (hb Input.j2.num).2 (by norm_num [Input.j2, bound, lo, hi])
  · rw [read, div_lt_iff₀ (by norm_num [Input.pp2])]
    exact lt_of_le_of_lt (hb Input.pp2.num).2 (by norm_num [Input.pp2, bound, lo, hi])

end
end QS.QuarticExample
