module

public import QS.Data.ClockQuadraticExample
public import QS.Proofs.QuarticExampleRoot
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

/-! Select the smaller positive frequency in the quadratic family by
a single sign change. The interval already gives all three strict signs.
Use the same monomial bounds as in QuarticExampleRoot. -/

@[expose] public section

namespace QS.ClockQuadraticExample

open Cert
open QuarticExample (polynomial read)

noncomputable section

def equation (t : ℝ) : ℝ := Input.constant + polynomial t Input.tail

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

private def lo : ℝ := 689/1000
private def hi : ℝ := 690/1000

private theorem continuous_equation : Continuous equation := by
  have hp (p : CPoly) : Continuous (fun t => polynomial t p) := by
    induction p with
    | nil => exact continuous_const
    | cons w p ih =>
      obtain ⟨c,e⟩ := w
      exact (continuous_const.mul (continuous_id.pow e)).add ih
  exact continuous_const.add (hp Input.tail)

theorem root : ∃ t : ℝ, 0 < t ∧ equation t = 0 ∧ 1 < read Input.amp t ∧
    0 < read Input.V t ∧ read Input.pp2 t < 0 := by
  have hl : 0 ≤ equation lo := by norm_num [equation, Input.constant, Input.tail, polynomial, lo]
  have hu : equation hi ≤ 0 := by norm_num [equation, Input.constant, Input.tail, polynomial, hi]
  obtain ⟨t, ⟨ha,hb⟩, he⟩ := intermediate_value_Icc' (show lo ≤ hi by norm_num [lo, hi])
    continuous_equation.continuousOn ⟨hu, hl⟩
  have hp : 0 < lo := by norm_num [lo]
  have h := bounds hp.le ha hb
  refine ⟨t, hp.trans_le ha, he, ?_, ?_, ?_⟩
  · rw [QuarticExample.read, lt_div_iff₀ (by norm_num [Input.amp])]
    exact lt_of_lt_of_le (by norm_num [Input.amp, bound, lo, hi]) (h Input.amp.num).1
  · rw [QuarticExample.read, lt_div_iff₀ (by norm_num [Input.V])]
    exact lt_of_lt_of_le (by norm_num [Input.V, bound, lo, hi]) (h Input.V.num).1
  · rw [QuarticExample.read, div_lt_iff₀ (by norm_num [Input.pp2])]
    exact lt_of_le_of_lt (h Input.pp2.num).2 (by norm_num [Input.pp2, bound, lo, hi])

end
end QS.ClockQuadraticExample
