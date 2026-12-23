module

public import QS.Lib.IndependentClockDimensionOffset
public import QS.Lib.IndependentClockDimensionHarmonic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A free clock is impossible when G is the special offset and one
early harmonic is active. The first harmonic would produce a genuine
quadratic leading rotation. The second is read off from the C row. -/

public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {x : ℕ → K} {D : Derivation ℤ K K} {z μ i u v : K}

namespace Special

variable (h : Special E R x D)
include h

omit h [Algebra ℝ K] in
theorem forcing_identity (hi : i^2 = -1) (hz : z ≠ 0)
    (hp : x 19+i*x 20 = u*z) (hm : x 19-i*x 20 = v*z⁻¹) :
    z*forcing x = ((x 5-i*x 2)*u)*z^2 + (x 5+i*x 2)*v := by
  have h₁ : z*(x 19-i*x 20) = v := by
    rw [hm, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
  unfold forcing
  linear_combination (x 5-i*x 2)*z*hp+(x 5+i*x 2)*h₁+2*x 2*x 20*z*hi

theorem leading_zero [CharZero K] (c : Carrier E R x D z μ)
    (hi : i ∈ E) (hu : u ∈ E) (hv : v ∈ E)
    (he : z*forcing x = ((x 5-i*x 2)*u)*z^2 + (x 5+i*x 2)*v) : u = 0 := by
  have hl := h.free.le
  have hm := hl (E.mul_mem hi h.nu)
  have ho := hl h.om
  have hw := R.div_mem (R.mul_mem (R.sub_mem h.free.pm hm) (hl hu)) ho
  have hb := R.div_mem h.angular ho
  have hc := R.div_mem (R.mul_mem (R.add_mem h.free.pm hm) (hl hv)) ho
  have ht := c.leading hw hb hc (by
    have hn := h.offset_ne
    field_simp
    linear_combination he)
  by_contra hn
  have hp := (ht.mul (algebraic_of_mem h.om)).mul (algebraic_of_mem hu).inv
  rw [div_mul_cancel₀ _ h.offset_ne, mul_inv_cancel_right₀ hn] at hp
  have hh := hp.add (algebraic_of_mem (E.mul_mem hi h.nu))
  rw [sub_add_cancel] at hh
  exact h.free.trans hh

theorem pairs [CharZero K] (ht : Transcendental R z) (hz : z ≠ 0)
    (hμ : μ ∈ R) (hd : D μ = 0) (hdz : D z = μ*z)
    (hi : i ∈ E) (hi' : i^2 = -1) (hu : u ∈ E) (hv : v ∈ E)
    (huv : u = 0 → v = 0)
    (hp : x 19+i*x 20 = u*z) (hm : x 19-i*x 20 = v*z⁻¹)
    (h₂ : Band R z 2 (x 21) ∧ Band R z 2 (x 22)) :
    (x 19 ∈ R ∧ x 20 ∈ R) ∧ (x 21 ∈ R ∧ x 22 ∈ R) := by
  have hn : i ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide : 2 ≠ 0)] at hi'; simp at hi'
  have hr := h.free.le
  have h₁ := Band.pair (a := x 19) (b := x 20) (n := 1) hz (hr hi) hn (hr hu) (hr hv)
    two_ne_zero (by rwa [pow_one]) (by rwa [pow_one])
  have hfix : ∀ j ∈ fixedState, Band R z (phaseGrade j) (x j) := by
    intro j hj
    have hs : j ∈ [19,20,21,22] ++ quiet := of_decide_eq_true (List.all_eq_true.mp
      (show fixedState.all (fun n => decide (n ∈ [19,20,21,22] ++ quiet)) = true by decide) j hj)
    rcases List.mem_append.mp hs with hs | hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact h₁.1
      · exact h₁.2
      · exact h₂.1
      · exact h₂.2
    exact .const (h.fixedR _ hs)
  have c : Carrier E R x D z μ :=
    ⟨h.free,h.orbit,ht,hμ,hd,hdz,h.coeff,h.const,h.radial,hfix⟩
  have h₀ := h.leading_zero c hi hu hv (forcing_identity hi' hz hp hm)
  rw [h₀, zero_mul] at hp
  rw [huv h₀, zero_mul] at hm
  have ha : x 19 = 0 := by linear_combination (hp+hm)/2
  have hb : x 20 = 0 := (mul_eq_zero.mp (show i*x 20 = 0 by linear_combination (hp-hm)/2)).resolve_left hn
  have ma : x 19 ∈ R := ha.symm ▸ R.zero_mem
  have mb : x 20 ∈ R := hb.symm ▸ R.zero_mem
  exact ⟨⟨ma,mb⟩, h.second ma mb⟩

end Special
end QS.IndependentClock.Conic
