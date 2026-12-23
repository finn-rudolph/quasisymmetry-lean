module

public import QS.Lib.IndependentClockDimensionPartial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The special offset G = I₂² − k²/4. On this locus the nonlinear
contribution of W to the second derivative of G cancels the Y term
of the Q₂ pivot. In the acceleration row the second sine is isolated
by a direct support check. -/

@[expose] public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar ActiveClock.Packed IntermediateField

noncomputable section

def quiet := [0,1,2,3,4,5,12,25,26,27,28,29,30,35,36,37,43]

def noSecond := plus B (prod [const 12, Z, v 22])

theorem second_check : noSecond.ok = true ∧
    uses noSecond ([19,20,40,41,42] ++ quiet) = true := by decide +kernel

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {x : ℕ → K} {D : Derivation ℤ K K}

structure Special (E R : IntermediateField ℝ K) (x : ℕ → K) (D : Derivation ℤ K K) : Prop where
  free : Free E R (x 5) (x 12)
  orbit : Orbit x D
  fixed : ∀ i ∈ quiet, i ≠ 5 → i ≠ 12 → x i ∈ E
  coeff : ∀ t ∈ E, D t ∈ R
  const : ∀ t : ℝ, D (algebraMap ℝ K t) = 0
  eq : g x = x 35^2-k x/4

namespace Special

variable (h : Special E R x D)
include h

theorem gm : g x ∈ E := h.free.norm
theorem km : k x ∈ E := pow_mem (h.fixed 0 (by decide) (by decide) (by decide)) 2
theorem nu : x 2 ∈ E := h.fixed 2 (by decide) (by decide) (by decide)
theorem nm : n x ∈ E :=
  mul_mem (pow_mem (h.fixed 1 (by decide) (by decide) (by decide)) 2) h.nu
theorem om : offset x ∈ E := E.mul_mem (E.mul_mem (ofNat_mem _ 4) h.nm) h.gm

theorem fixedR (i : ℕ) (hi : i ∈ quiet) : x i ∈ R := by
  by_cases hp : i = 5
  · rw [hp]; exact h.free.pm
  by_cases hy : i = 12
  · rw [hy]; exact h.free.ym
  exact h.free.le (h.fixed i hi hp hy)

theorem nu_ne : x 2 ≠ 0 := left_ne_zero_of_mul (h.orbit.model.guard_nu.trans_ne one_ne_zero)

theorem offset_ne [CharZero K] : offset x ≠ 0 := by
  have hi := right_ne_zero_of_mul (h.orbit.model.guard_k.trans_ne one_ne_zero)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hi) h.nu_ne)) h.free.ne

theorem dnorm [CharZero K] : D (g x) = -(k x)*(x 5-x 4)/2 := by
  have he : 4*g x = 4*x 35^2 - k x := by rw [h.eq]; ring
  have ht := congrArg D he
  have h₄ : D 4 = 0 := by simpa using D.map_natCast 4
  rw [map_sub, Derivation.leibniz, Derivation.leibniz, h₄, constant_I h.orbit,
    euler_K h.orbit] at ht
  simp only [smul_eq_mul] at ht
  linear_combination ht / 4

theorem radial [CharZero K] : x 40 ∈ R := by
  have he := h.dnorm
  rw [dg h.orbit] at he
  have hh := h.free.le
  have hm := R.div_mem (R.div_mem (R.mul_mem (R.neg_mem (hh h.km))
    (R.sub_mem h.free.pm (h.fixedR 4 (by decide)))) (ofNat_mem _ 2))
    (R.mul_mem (ofNat_mem _ 2) (hh h.gm))
  have hg : g x ≠ 0 := h.free.ne
  rwa [← he, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hg)] at hm

theorem reduced_DDG [CharZero K] :
    8*g x*x 44 - 2*k x*x 12*x 41 =
      -4*k x*(x 5-x 4)^2-2*k x*(x 40*x 5-D (x 4)) := by
  have he : 2 * D (g x) = -(k x)*(x 5-x 4) := by rw [h.dnorm]; ring
  have ht := congrArg D he
  have h₂ : D 2 = 0 := by simpa using D.map_natCast 2
  rw [Derivation.leibniz, Derivation.leibniz, h₂, ddg h.orbit, map_neg, map_sub,
    euler_K h.orbit, h.orbit.dp] at ht
  simp only [smul_eq_mul] at ht
  linear_combination 2*ht

theorem angular [CharZero K] : offset x*x 41 - forcing x ∈ R := by
  have hm := val_mem R (x := x) tail_check.2 fun i hi => h.fixedR i (of_decide_eq_true
    (List.all_eq_true.mp (show ground.all (fun i => decide (i ∈ quiet)) = true by decide) i hi))
  have h₀ : offset x*x 41 - forcing x =
      (-4*k x*(x 5-x 4)^2-2*k x*(x 40*x 5-D (x 4))) +
      (d x*k x*x 4^2 + ((-6*k x-4*g x+4*x 35^2)*x 5+6*k x*x 2*x 26+12*x 12*x 26)*x 4) +
      (2*k x*x 5-4*g x*x 4-16*g x*x 5)*x 40 + val x tailQ := by
    have hq := row h.orbit
    unfold rhs at hq
    unfold offset forcing
    linear_combination h.reduced_DDG - hq
  rw [h₀]
  have hk := h.free.le h.km
  have hg := h.free.le h.gm
  have ha := h.radial
  have hd := h.coeff _ (h.fixed 4 (by decide) (by decide) (by decide))
  unfold d
  repeat' first
    | exact hk | exact hg | exact ha | exact hm | exact hd
    | apply R.add_mem | apply R.sub_mem | apply R.mul_mem | apply R.neg_mem
    | apply pow_mem | exact ofNat_mem _ _ | exact h.fixedR _ (by decide)

theorem stable [CharZero K] (hw : x 41 ∈ R) : ∀ t ∈ R, D t ∈ R := by
  have hd : IsDerivative D := by
    refine ⟨map_add D, fun u v => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hl : field E (x 5) (x 12) ≤ R := h.free.eq.ge
  intro t ht
  apply hd.adjoin_mem hl (fun c => by rw [h.const]; exact zero_mem _) _ t (h.free.eq.le ht)
  rintro _ (rfl | rfl | hm)
  · rw [h.orbit.dy]
    exact R.add_mem (R.mul_mem h.radial h.free.ym) (R.mul_mem hw h.free.pm)
  · rw [h.orbit.dp]
    exact R.sub_mem (R.mul_mem h.radial h.free.pm) (R.mul_mem hw h.free.ym)
  exact h.coeff _ hm

theorem second [CharZero K] (ha : x 19 ∈ R) (hb : x 20 ∈ R) :
    x 21 ∈ R ∧ x 22 ∈ R := by
  have hn := h.free.le h.nu
  have hw : x 41 ∈ R := by
    have hf : forcing x ∈ R := R.mul_mem (ofNat_mem _ 2)
      (R.add_mem (R.mul_mem h.free.pm ha) (R.mul_mem hn hb))
    have ht := R.div_mem (R.add_mem h.angular hf) (h.free.le h.om)
    rwa [sub_add_cancel, mul_div_cancel_left₀ _ h.offset_ne] at ht
  have hd := h.stable hw
  have hh := hd _ hw
  rw [h.orbit.dw] at hh
  have hdH := hd _ hh
  rw [h.orbit.dh] at hdH
  have hz := h.fixedR 43 (by decide)
  have hv : val x noSecond ∈ R := by
    apply val_mem R second_check.2
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact h.radial
      · exact hw
      · exact hh
    exact h.fixedR _ hi
  have he := (h.orbit.B_val.add ((num x 12).mul ((var x 43).mul (var x 22)))) second_check.1
  change val x noSecond = _ at he
  push_cast at he
  rw [he] at hv
  have ht := R.sub_mem hdH (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem _ 4)) h.radial) hh)
  rw [add_sub_cancel_left] at ht
  have h₁ := R.sub_mem hv ht
  rw [add_sub_cancel_left, ← mul_assoc] at h₁
  have hz' : x 43 ≠ 0 := right_ne_zero_of_mul
    (left_ne_zero_of_mul (h.orbit.guard.trans_ne one_ne_zero))
  have h₂ := R.div_mem h₁ (R.mul_mem (ofNat_mem _ 12) hz)
  rw [mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hz')] at h₂
  have h₃ := R.div_mem (hd _ h₂) (R.mul_mem (ofNat_mem _ 2) hn)
  rw [h.orbit.model.d_d, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h.nu_ne)] at h₃
  exact ⟨h₃,h₂⟩

end Special
end
end QS.IndependentClock.Conic
