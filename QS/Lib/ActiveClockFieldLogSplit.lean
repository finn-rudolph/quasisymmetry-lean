module

public import QS.Lib.ActiveClockFieldEulerOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split the original derivative into a derivative on coefficients and an
Euler operator. At the pole the latter has an exact leading multiplier. -/

public section

namespace QS.ActiveClock.LogOrder

open MomentField MomentField.Puiseux IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {k F : IntermediateField ℝ K} {z a : K} {o : K → ℚ} {d : K → K}

namespace AtInfinity

variable (p : AtInfinity k z o)
include p

theorem euler_exact (h : Euler k F o d) (hz : z ∈ F) (hd : d z = z)
    (ha : a ∈ F) (halg : IsAlgebraic (Extension k z) a) (hn : a ≠ 0) :
    Higher o (d a + (o a : K) * a) (o a) := by
  let m := (o a).den
  let l := (o a).num
  have hm : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (o a).den_ne_zero
  have hdq : (m : ℚ) * o a = l := by
    rw [mul_comm]
    exact ((div_eq_iff (show (m : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr
      (o a).den_ne_zero)).mp (Rat.num_div_den (o a))).symm
  let g := a ^ (m : ℤ) * z ^ l
  have hg : g ∈ F := F.mul_mem (zpow_mem ha _) (zpow_mem hz _)
  have hg' : IsAlgebraic (Extension k z) g := by
    apply mem_algClosure.mp
    exact mul_mem (zpow_mem (mem_algClosure.mpr halg) _)
      (zpow_mem (le_algClosure _ variable_mem) _)
  have hg₀ : g ≠ 0 := mul_ne_zero (zpow_ne_zero _ hn) (zpow_ne_zero _ p.ne)
  have hg₁ : o g = 0 := by
    unfold g
    rw [p.order.mul _ _ (zpow_ne_zero _ hn) (zpow_ne_zero _ p.ne),
      ord_zpow p.order hn, ord_zpow p.order p.ne, Int.cast_natCast, p.pole, hdq]
    ring
  have h₀ := p.euler_unit h hg hg' (OrdGe.of_eq hg₁)
  have hdK : (m : K)*(o a : K) = (l : K) := by exact_mod_cast hdq
  have he : d g = g * ((m : K) * ((d a + (o a : K) * a) / a)) := by
    unfold g
    rw [h.deriv.mul _ (zpow_mem ha _) _ (zpow_mem hz _), derivOn_zpow h.deriv ha hn,
      derivOn_zpow h.deriv hz p.ne, hd, Int.cast_natCast, ← hdK]
    have hz' := p.ne
    field_simp
  rw [he] at h₀
  have hh := Higher.cancel p.order hm (p.base _ (k.natCast_mem _) hm)
    (Higher.cancel p.order hg₀ hg₁ h₀)
  simpa only [zero_add, div_mul_cancel₀ _ hn] using hh.mul_ge p.order (OrdGe.of_eq (a := a) rfl)

theorem extend_bound {D : K → K} (h : IsDerivOn k D)
    (halg : IsAlgebraic (Extension k z) a) {μ : K} (hm : μ ∈ k) :
    ∃ d, IsDerivOn (Extension (Extension k z) a) d ∧ (∀ c ∈ k, d c = D c) ∧
      d z = μ*z ∧ ∀ y ∈ Extension (Extension k z) a, y ≠ 0 → OrdGe o (d y) (o y) := by
  obtain ⟨d₁, hd₁, he₁, hz₁⟩ := exists_derivOn_adjoin_transcendental h p.trans
    (u := μ*z) (mul_mem (base_le hm) variable_mem)
  obtain ⟨d₂, hd₂, he₂⟩ := exists_derivOn_adjoin_algebraic hd₁ halg
  have hd : ∀ c ∈ k, d₂ c = D c := fun c hc => (he₂ c (base_le hc)).trans (he₁ c hc)
  have hz : d₂ z = μ*z := (he₂ z variable_mem).trans hz₁
  refine ⟨d₂, hd₂, hd, hz, ?_⟩
  unfold Extension at *
  rw [adjoin_insert_adjoin] at hd₂ ⊢
  exact ordGe_derivOn_of_isAlgebraic halg p.order p.base p.pole p.ne hd₂
    (fun c hc => by rw [hd c hc]; exact h.mem c hc) hm hz

theorem split_derivative {D : K → K} (h : IsDerivOn k D)
    (halg : IsAlgebraic (Extension k z) a)
    (hD : IsDerivInto (Extension (Extension k z) a) D) (hn : a ≠ 0) :
    ∃ b c : K, D a = b + D z / z * (c - (o a : K) * a) ∧
      OrdGe o b (o a) ∧ Higher o c (o a) := by
  obtain ⟨d₁, hd₁, h₁, hz₁, hb₁⟩ := p.extend_bound h halg (k.zero_mem)
  obtain ⟨d₂, hd₂, h₂, hz₂, hb₂⟩ := p.extend_bound (isDerivOn_zero k) halg (k.one_mem)
  rw [zero_mul] at hz₁
  rw [one_mul] at hz₂
  let F := Extension (Extension k z) a
  have he : Euler k F o d₂ := ⟨base_le.trans base_le, hd₂, h₂, hb₂⟩
  let f := fun y => D y - d₁ y - D z / z * d₂ y
  have hf : IsDerivInto F f := by
    constructor
    · intro u hu v hv
      unfold f
      rw [hD.add _ hu _ hv, hd₁.add _ hu _ hv, hd₂.add _ hu _ hv]
      ring
    · intro u hu v hv
      unfold f
      rw [hD.mul _ hu _ hv, hd₁.mul _ hu _ hv, hd₂.mul _ hu _ hv]
      ring
    · intro c
      unfold f
      rw [hD.const, hd₁.const, hd₂.const, mul_zero, sub_self, sub_zero]
  have h₀ : ∀ u ∈ Extension k z, f u = 0 := by
    intro u hu
    apply hf.eq_zero_of_mem_adjoin (S := insert z (k : Set K)) base_le _ hu
    rintro _ (rfl | hv)
    · unfold f
      rw [hz₁, hz₂, div_mul_cancel₀ _ p.ne, sub_zero, sub_self]
    · unfold f
      rw [h₁ _ hv, h₂ _ hv, mul_zero, sub_self, sub_zero]
  have hh := hf.eq_zero_of_isAlgebraic base_le h₀ variable_mem halg
  unfold f at hh
  refine ⟨d₁ a, d₂ a + (o a : K) * a, ?_, hb₁ a variable_mem hn,
    p.euler_exact he (base_le variable_mem) hz₂ variable_mem halg hn⟩
  rw [add_sub_cancel_right, add_comm, ← sub_eq_iff_eq_add]
  exact sub_eq_zero.mp hh

end AtInfinity

end QS.ActiveClock.LogOrder
