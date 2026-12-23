module

public import QS.Lib.ClockCurveExclusionPlace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing branching by a product

Use an unrotated phase. A common polynomial principal part of F at infinity and regularity
over the punctured line imply a Laurent polynomial. For the second coordinate V the error need
only be o(z), allowing fractional powers strictly between zero and one. The product controls
the reversed end to one extra order.
-/

@[expose] public section

namespace QS.ClockCurve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

variable {z F V : Ser} {e d b N : ℂ}

theorem Phase.laurent {P : Ser} (h : Phase z) (hr : laurentConj F = F)
    (ho : Ordinary z F) (hp : Ordinary z P)
    (h0 : ∀ v : Place, 0 < v.o z → P ∈ v.reg)
    (hi : ∀ v : Place, v.o z < 0 → F - P ∈ v.reg) :
    ∃ a : ℂ, F = c a + P + laurentConj P ∧ conj a = a := by
  have hs : laurentConj (F - P - laurentConj P) = F - P - laurentConj P := by
    rw [map_sub, map_sub, hr, laurentConj_laurentConj, sub_right_comm]
  have hf : Ordinary z (F - P - laurentConj P) := by
    intro v hv
    exact v.reg.sub_mem (v.reg.sub_mem (ho v hv) (hp v hv))
      (v.bar_mem.mp (hp v.bar (by rw [h.flip, hv, neg_zero])))
  have he (v : Place) (hv : v.o z < 0) : F - P - laurentConj P ∈ v.reg :=
    v.reg.sub_mem (hi v hv) (v.bar_mem.mp (h0 v.bar (by rw [h.flip]; exact neg_pos.mpr hv)))
  obtain ⟨a, ha, ha'⟩ := h.constant hs hf he
  exact ⟨a, by rw [← ha]; ring, ha'⟩

theorem Phase.sine (h : Phase z) (hr : laurentConj F = F) (ho : Ordinary z F)
    (hi : ∀ v : Place, v.o z < 0 → F - c e * z ∈ v.reg) :
    ∃ a : ℂ, F = c a + c e * z + c (conj e) * z⁻¹ ∧ conj a = a := by
  have hm (v : Place) (hv : 0 ≤ v.o z) : c e * z ∈ v.reg :=
    v.reg.mul_mem (v.const e) (Or.inr hv)
  obtain ⟨a, ha, ha'⟩ := h.laurent hr ho (fun v hv => hm v hv.ge) (fun v hv => hm v hv.le) hi
  rw [map_mul, conj_c, h.star] at ha
  exact ⟨a, ha, ha'⟩

theorem Phase.second (h : Phase z) (hr : laurentConj F = F) (ho : Ordinary z F)
    (hi : ∀ v : Place, v.o z < 0 → F - (c d * z ^ 2 + c b * z) ∈ v.reg) :
    ∃ a : ℂ, F = c a + (c d * z ^ 2 + c b * z) +
      (c (conj d) * z⁻¹ ^ 2 + c (conj b) * z⁻¹) ∧ conj a = a := by
  have hm (v : Place) (hv : 0 ≤ v.o z) : c d * z ^ 2 + c b * z ∈ v.reg :=
    v.reg.add_mem (v.reg.mul_mem (v.const _) (v.reg.pow_mem (Or.inr hv) _))
      (v.reg.mul_mem (v.const _) (Or.inr hv))
  obtain ⟨a, ha, ha'⟩ := h.laurent hr ho (fun v hv => hm v hv.ge) (fun v hv => hm v hv.le) hi
  rw [map_add, map_mul, map_mul, map_pow, conj_c, conj_c, h.star] at ha
  exact ⟨a, ha, ha'⟩

/-- A prescribed second-order principal part up to o(z). -/
def TopTwo (v : Place) (z V : Ser) (d b : ℂ) : Prop :=
  v.small (V / z - c d * z - c b)

theorem TopTwo.bound {v : Place} (hv : v.o z < 0) (hz : z ≠ 0)
    (ht : TopTwo v z V d b) : V / z - c d * z ∈ v.reg ∧ v.small (V / z ^ 2 - c d) := by
  have hm := v.reg.add_mem (Place.small.regular ht) (v.const b)
  rw [sub_add_cancel] at hm
  refine ⟨hm, ?_⟩
  rw [show V / z ^ 2 - c d = z⁻¹ * (V / z - c d * z) by field_simp]
  exact (v.small_inv hv).mul hm

/-- If V has a double pole and the partner product is F² less a constant, the
partner has fixed constant term, even when the error in V branches. -/
theorem TopTwo.partner {v : Place} (hv : v.o z < 0) (hz : z ≠ 0)
    (hd : d ≠ 0) (ht : TopTwo v z V d b)
    (hF : F - c e * z ∈ v.reg) (hp : V * laurentConj V = F ^ 2 - c N) :
    (laurentConj V - c (e ^ 2 / d)) * z ∈ v.reg := by
  obtain ⟨hb, hs⟩ := ht.bound hv hz
  obtain ⟨h₁, h₂⟩ := hs.unit hd
  have hf : F / z + c e ∈ v.reg := by
    have hx := v.div_mem hF hv.le
    rw [sub_div, mul_div_cancel_right₀ _ hz] at hx
    simpa only [sub_add_cancel] using v.reg.add_mem (v.reg.add_mem hx (v.const e)) (v.const e)
  let t := e ^ 2 / d
  have he : c d * c t = c e ^ 2 := by
    rw [← map_mul, ← map_pow, show d * t = e ^ 2 from mul_div_cancel₀ _ hd]
  have hx := v.reg.sub_mem (v.reg.sub_mem (v.reg.mul_mem hF hf) (v.reg.mul_mem (v.const N) (v.inv_mem hv.le)))
    (v.reg.mul_mem hb (v.const t))
  have heq : (F - c e * z) * (F / z + c e) - c N * z⁻¹ - (V / z - c d * z) * c t =
      (V / z ^ 2) * ((laurentConj V - c t) * z) := by
    field_simp
    linear_combination -hp + z ^ 2 * he
  rw [heq] at hx
  simpa only [mul_div_cancel_left₀ _ h₁, t] using v.div_mem hx h₂.le

theorem Phase.descend (h : Phase z) (hd : d ≠ 0)
    (hV : Ordinary z V) (hp : V * laurentConj V = F ^ 2 - c N)
    (hF : ∀ v : Place, v.o z < 0 → F - c e * z ∈ v.reg)
    (ht : ∀ v : Place, v.o z < 0 → TopTwo v z V d b) :
    V = c d * z ^ 2 + c b * z + c (conj (e ^ 2 / d)) := by
  let t := conj (e ^ 2 / d)
  let R := (V - (c d * z ^ 2 + c b * z + c t)) / z
  have heq : R = V / z - c d * z - c b - z⁻¹ * c t := by
    unfold R
    have hz := h.ne
    field_simp
    ring
  have hi (v : Place) (hv : v.o z < 0) : v.small R := by
    rw [heq]
    exact Place.small.sub (ht v hv) ((v.small_inv hv).mul (v.const t))
  have he (v : Place) : R ∈ v.reg := by
    rcases lt_trichotomy (v.o z) 0 with hv | hv | hv
    · exact (hi v hv).regular
    · rw [heq]
      exact v.reg.sub_mem (v.reg.sub_mem (v.reg.sub_mem (v.div_mem (hV v hv) hv.le)
        (v.reg.mul_mem (v.const _) (Or.inr hv.ge))) (v.const _))
        (v.reg.mul_mem (v.inv_mem hv.le) (v.const _))
    · have hw : v.bar.o z < 0 := by rw [h.flip]; exact neg_neg_of_pos hv
      have hx := v.bar_mem.mp ((ht v.bar hw).partner hw h.ne hd (hF v.bar hw) hp)
      rw [map_mul, map_sub, laurentConj_laurentConj, conj_c, h.star] at hx
      rw [show R = (V - c t) * z⁻¹ - c d * z - c b by rw [heq, div_eq_mul_inv]; ring]
      exact v.reg.sub_mem (v.reg.sub_mem hx (v.reg.mul_mem (v.const _) (Or.inr hv.le))) (v.const _)
  obtain ⟨v, hv⟩ := h.pole
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (regular_zero he (hi v hv))).resolve_right h.ne)

end QS.ClockCurve
