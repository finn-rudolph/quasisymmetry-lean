module

public import QS.Lib.IndependentClockDimensionCurve
public import QS.Lib.IndependentClockDimensionSolve
public import QS.Lib.IndependentClockDimensionGrading
public import QS.Lib.IndependentClockDimensionPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Separate the base E from the conic field R and the free tilt x 4.
In this file a point x need only satisfy the displayed field and orbit
conditions. The actual fields of Taylor germs are supplied separately. -/

@[expose] public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar ActiveClock.Packed MomentField IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {x : ℕ → K} {D : Derivation ℤ K K} {a c w b e u v j r t : K}

structure Setup (E R : IntermediateField ℝ K) (x : ℕ → K) (D : Derivation ℤ K K) : Prop where
  free : Free E R (x 5) (x 12)
  orbit : Orbit x D
  trans : Transcendental R (x 4)
  fixed : ∀ i ∈ fixedState, i ≠ 4 → i ≠ 5 → i ≠ 12 → x i ∈ E
  coeff : ∀ z ∈ E, ∃ α ∈ E, ∃ β ∈ R, D z = α*x 4+β
  const : ∀ z : ℝ, D (algebraMap ℝ K z) = 0

structure NormJets (E : IntermediateField ℝ K) (x : ℕ → K) (D : Derivation ℤ K K)
    (u v j r t : K) : Prop where
  um : u ∈ E
  vm : v ∈ E
  jm : j ∈ E
  rm : r ∈ E
  tm : t ∈ E
  first : D (g x) = u*(x 5-x 4)+j
  mixed : D u*(x 5-x 4)+D j = v*(x 5-x 4)^2+r*(x 5-x 4)+t

structure Rates (E R : IntermediateField ℝ K) (x : ℕ → K) (a c w b e : K) : Prop where
  am : a ∈ E
  cm : c ∈ R
  wm : w ∈ R
  bm : b ∈ R
  em : e ∈ R
  radial : x 40 = a*x 4+c
  angular : x 41 = w*x 4^2+b*x 4+e

namespace Setup

variable (h : Setup E R x D)
include h

theorem gm : g x ∈ E := h.free.norm
theorem km : k x ∈ E := pow_mem (h.fixed 0 (by decide) (by decide) (by decide) (by decide)) 2
theorem nm : n x ∈ E :=
  mul_mem (pow_mem (h.fixed 1 (by decide) (by decide) (by decide) (by decide)) 2)
    (h.fixed 2 (by decide) (by decide) (by decide) (by decide))
theorem zm : x 43 ∈ E := h.fixed 43 (by decide) (by decide) (by decide) (by decide)
theorem dm : d x ∈ E := by
  have hf := h.fixed
  exact E.sub_mem (E.add_mem (E.sub_mem (ofNat_mem _ 2) (E.mul_mem (ofNat_mem _ 4)
    (hf 25 (by decide) (by decide) (by decide) (by decide)))) (E.mul_mem (ofNat_mem _ 2)
    (hf 27 (by decide) (by decide) (by decide) (by decide))))
    (hf 37 (by decide) (by decide) (by decide) (by decide))

theorem fixedR (i : ℕ) (hi : i ∈ fixedState) (hi' : i ≠ 4) : x i ∈ R := by
  by_cases hp : i = 5
  · rw [hp]; exact h.free.pm
  by_cases hy : i = 12
  · rw [hy]; exact h.free.ym
  exact h.free.le (h.fixed i hi hi' hp hy)

theorem drift_mem : drift x ∈ R := by
  have hi := h.fixedR 1 (by decide) (by decide)
  have hn := h.fixedR 2 (by decide) (by decide)
  exact R.add_mem (R.add_mem (R.mul_mem (R.neg_mem (pow_mem hi 4)) (pow_mem hn 2))
    (R.mul_mem (R.mul_mem (R.mul_mem (ofNat_mem _ 2) (pow_mem hi 2)) hn) h.free.ym))
    (pow_mem hn 2)

theorem velocity : D (x 4) - x 4^2 ∈ R := by
  rw [dx h.orbit, add_sub_cancel_right]
  exact h.drift_mem

theorem tail : val x tailQ ∈ R := val_mem R tail_check.2 fun i hi =>
  h.fixedR i (of_decide_eq_true (List.all_eq_true.mp (show ground.all (fun i => decide (i ∈ fixedState)) = true by decide) i hi))
    (fun he => (by decide : 4 ∉ ground) (he ▸ hi))

theorem remainder (z : NormJets E x D u v j r t) : forcing x + rem x u v j r t ∈ R := by
  have hf := h.fixedR
  have hp := h.free.pm
  have hl := h.free.le
  have hu := hl z.um
  have hj := R.add_mem (R.mul_mem hu hp) (hl z.jm)
  have h₁ := R.add_mem (R.add_mem (R.mul_mem (R.mul_mem (ofNat_mem _ 4) (hl z.vm))
    (pow_mem hp 2)) (R.mul_mem (R.mul_mem (ofNat_mem _ 4) (hl z.rm)) hp))
    (R.mul_mem (ofNat_mem _ 4) (hl z.tm))
  have h₂ := R.sub_mem h₁ (R.mul_mem (R.mul_mem (ofNat_mem _ 4) hu) h.drift_mem)
  have h₃ := R.mul_mem (R.mul_mem (R.add_mem (R.mul_mem (ofNat_mem _ 2) hu) (hl h.km))
    (R.div_mem hj (hl h.gm))) hp
  exact R.add_mem (R.mul_mem (ofNat_mem _ 2)
    (R.add_mem (R.mul_mem hp (hf 19 (by decide) (by decide)))
      (R.mul_mem (hf 2 (by decide) (by decide)) (hf 20 (by decide) (by decide)))))
    (R.add_mem (R.sub_mem (R.add_mem h₂ h₃)
      (R.mul_mem (R.mul_mem (ofNat_mem _ 8) hp) hj)) h.tail)

theorem slope_mem (hu : u ∈ E) : slope x u ∈ E :=
  E.add_mem (E.mul_mem (ofNat_mem _ 4) hu) (E.mul_mem (ofNat_mem _ 2) h.km)
theorem offset_mem : offset x ∈ E :=
  E.mul_mem (E.mul_mem (ofNat_mem _ 4) h.nm) h.gm
theorem den_mem (hu : u ∈ E) : den x u ∈ R :=
  R.add_mem (R.mul_mem (h.free.le (h.slope_mem hu)) h.free.ym) (h.free.le h.offset_mem)

theorem offset_ne [CharZero K] : offset x ≠ 0 := by
  have hi := right_ne_zero_of_mul (h.orbit.model.guard_k.trans_ne one_ne_zero)
  have hn := left_ne_zero_of_mul (h.orbit.model.guard_nu.trans_ne one_ne_zero)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hi) hn)) h.free.ne

theorem den_ne [CharZero K] (hu : u ∈ E) : den x u ≠ 0 := by
  intro he
  by_cases hs : slope x u = 0
  · exact h.offset_ne (by simpa [den, hs] using he)
  have hh := E.div_mem (E.neg_mem h.offset_mem) (h.slope_mem hu)
  rw [← eq_neg_of_add_eq_zero_left he, mul_div_cancel_left₀ _ hs] at hh
  exact h.free.yfree (algebraic_of_mem hh)

theorem gamma_mem (hu : u ∈ E) (hv : v ∈ E) : gamma x u v ∈ E :=
  E.add_mem (E.sub_mem (E.mul_mem (ofNat_mem _ 4) hv) (E.mul_mem (ofNat_mem _ 2) hu))
    (E.mul_mem h.dm h.km)
theorem lin_mem (hu : u ∈ E) (hv : v ∈ E) : lin x u v ∈ E := by
  have h₁ := E.add_mem (E.mul_mem (E.neg_mem (ofNat_mem _ 8)) hv)
    (E.mul_mem (ofNat_mem _ 6) hu)
  have h₂ := E.add_mem (E.sub_mem h₁ (E.mul_mem (ofNat_mem _ 4) h.gm))
    (E.mul_mem (ofNat_mem _ 4) (pow_mem (h.fixed 35 (by decide) (by decide) (by decide)
      (by decide)) 2))
  exact E.sub_mem (E.sub_mem h₂ (E.mul_mem (ofNat_mem _ 6) h.km))
    (E.mul_mem (E.add_mem (E.mul_mem (ofNat_mem _ 2) hu) h.km) (E.div_mem hu h.gm))

theorem B_mem : 12*x 26 ∈ E :=
  E.mul_mem (ofNat_mem _ 12) (h.fixed 26 (by decide) (by decide) (by decide) (by decide))

theorem cross_mem (hj : j ∈ E) (hr : r ∈ E) : cross x j r ∈ E :=
  E.sub_mem (E.sub_mem (E.mul_mem (E.mul_mem (E.mul_mem (ofNat_mem _ 6) h.km)
    (h.fixed 2 (by decide) (by decide) (by decide) (by decide)))
    (h.fixed 26 (by decide) (by decide) (by decide) (by decide)))
    (E.mul_mem (ofNat_mem _ 4) hr)) (E.mul_mem (ofNat_mem _ 2) hj)

theorem rates [CharZero K] (z : NormJets E x D u v j r t) :
    ∃ a c w b e, Rates E R x a c w b e ∧ den x u*w = gamma x u v ∧
      den x u*b = lin x u v*x 5+12*x 26*x 12+cross x j r := by
  have hl := h.free.le
  have hf := h.den_mem z.um
  have hn := h.den_ne z.um
  have hm := E.mul_mem (ofNat_mem _ 2) h.gm
  have hq := R.add_mem (R.add_mem (R.mul_mem (hl (h.lin_mem z.um z.vm)) h.free.pm)
    (R.mul_mem (hl h.B_mem) h.free.ym)) (hl (h.cross_mem z.jm z.rm))
  refine ⟨_,_,_,_,_,⟨E.div_mem (E.neg_mem z.um) hm,
    R.div_mem (R.add_mem (R.mul_mem (hl z.um) h.free.pm) (hl z.jm)) (hl hm),
    R.div_mem (hl (h.gamma_mem z.um z.vm)) hf, R.div_mem hq hf,
    R.div_mem (h.remainder z) hf, ?_, ?_⟩, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn⟩
  · have hdg := z.first
    rw [dg h.orbit] at hdg
    have hh : g x ≠ 0 := h.free.ne
    field_simp
    linear_combination hdg
  · apply mul_left_cancel₀ hn
    rw [solve h.orbit h.free.ne z.first z.mixed]
    simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ hn]

end Setup
end QS.IndependentClock.Conic
