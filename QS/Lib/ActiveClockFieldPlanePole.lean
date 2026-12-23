module

public import QS.Lib.ActiveClockFieldPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two components U=Hx and V=H²DY are bounded. -/

public section

namespace QS.ActiveClock.Torsion.Plane

open MomentField

variable {K : Type*} [Field K] [CharZero K] {o : K → ℚ} {U V H N P : K}
    {t : ℚ} (p : Plane o U V H N P)
include p

omit [CharZero K] in
theorem lin_ge (q : ℚ) {a : K} (ha : OrdGe o a t) : OrdGe o ((q : K)*a) t := by
  simpa only [zero_add] using p.order.ge_mul (p.rat q) ha

theorem alpha_ge (hv : OrdGe o V t) : OrdGe o ((1-(t : K))*V) t := by
  simpa only [Rat.cast_sub, Rat.cast_one] using p.lin_ge (1-t) hv

theorem quadratic_ge (hu : OrdGe o U t) (hv : OrdGe o V t) :
    OrdGe o (U^2 + 5*U*V - (6-2*(t : K))*V^2) (t+t) := by
  have hu' : OrdGe o (U^2) (t+t) := by rw [sq]; exact p.order.ge_mul hu hu
  have hv' : OrdGe o (V^2) (t+t) := by rw [sq]; exact p.order.ge_mul hv hv
  apply p.order.ge_sub
  · exact p.order.ge_add hu' (p.order.ge_mul (by simpa using p.lin_ge (5 : ℚ) hu) hv)
  · simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] using p.lin_ge (6-2*t) hv'

omit [CharZero K] in
theorem square_high {a : K} (hh : Higher o (a^2) (t+t)) : Higher o a t := by
  rw [sq] at hh
  exact or_self_iff.mp (Higher.product p.order hh)

theorem compare (hu : OrdGe o U t) (hv : OrdGe o V t)
    (he : Higher o (U - (1-(t : K))*V) t) :
    Higher o (U^2 + 5*U*V - (6-2*(t : K))*V^2 - ((t : K)*((t : K)-5))*V^2) (t+t) := by
  have h₅ : OrdGe o (5*V) t := by simpa using p.lin_ge (5 : ℚ) hv
  have hh := he.mul_ge p.order (p.order.ge_add (p.order.ge_add hu (p.alpha_ge hv)) h₅)
  convert hh using 1
  ring

theorem exact_V (hu : ¬Higher o U t) (he : Higher o (U - (1-(t : K))*V) t) :
    ¬ Higher o V t := by
  intro hv
  have h₁ : Higher o ((1-(t : K))*V) t := by
    simpa only [Rat.cast_sub, Rat.cast_one] using p.scale hv (p.rat (1-t))
  exact hu (by simpa only [sub_add_cancel] using he.add p.order h₁)

theorem quadratic_exclusion (ht : t < 1/2) (ht' : t ≠ 0)
    (hu : OrdGe o U t) (hv : OrdGe o V t) (hu₀ : ¬Higher o U t)
    (he : Higher o (U - (1-(t : K))*V) t)
    (hc : Higher o (8*P*H*U^3) (t+t)) : False := by
  have h₁ := p.regular_quad ht hu hv hc
  have h₂ := h₁.sub p.order (p.compare hu hv he)
  rw [sub_sub_cancel] at h₂
  have h₃ : Higher o (((t*(t-5) : ℚ) : K)*V^2) (t+t) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat] using h₂
  exact p.exact_V hu₀ he (p.square_high (p.rat_cancel (mul_ne_zero ht' (by linarith)) h₃))

theorem slope_exclusion (hu : OrdGe o U (-1)) (hv : OrdGe o V (-1))
    (hu₀ : ¬Higher o U (-1)) (he : Higher o (U - (1-((-1 : ℚ) : K))*V) (-1)) : False := by
  have hv₀ := p.exact_V hu₀ he
  obtain ⟨hv₁, hv₂⟩ := not_or.mp hv₀
  have hv₃ := le_antisymm (le_of_not_gt hv₂) (hv.resolve_left hv₁)
  have h₂ : Higher o (U-2*V) (-1) := by norm_num at he; exact he
  have h₃ := p.slope hv₁ hv₃ h₂
  have h₄ := (p.quad_leading (by norm_num : (-1 : ℚ) < 1/2) hu hv).sub p.order
    (p.compare hu hv he)
  have h₅ : OrdGe o (2*V) (-1) := by simpa using p.lin_ge (2 : ℚ) hv
  have h₆ := h₂.mul_ge p.order (p.order.ge_add
    (p.order.ge_add (p.order.ge_mul hu hu) (p.order.ge_mul hu h₅)) (p.order.ge_mul h₅ h₅))
  have h₇ := h₆.mul_ge p.order
    (p.order.ge_mul (p.order.ge_mul (p.num 8) p.P_ge) (OrdGe.of_eq p.oh))
  norm_num only [Rat.cast_neg, Rat.cast_one] at h₄
  norm_num only [Nat.cast_ofNat, zero_add] at h₇
  have h₈ := h₄.sub p.order (h₇.mono (by norm_num))
  have h₉ := (p.scale h₈ (p.num 19)).sub p.order
    ((p.scale (h₃.mul_ge p.order (p.order.ge_mul hv hv)) (p.num 2)).mono (by norm_num))
  have ht : Higher o (((80 : ℚ) : K)*V^2) (-1 + -1) := by
    convert h₉ using 1
    · push_cast; ring
    · norm_num
  exact hv₀ (p.square_high (p.rat_cancel (by norm_num : (80 : ℚ) ≠ 0) ht))

theorem no_U_pole (hu : U ≠ 0) (ht : o U < 0) : False := by
  let t := o U
  have ht₀ : t < 0 := ht
  have ht₁ : t < 1/2 := by linarith
  have h₀ : OrdGe o U t := OrdGe.of_eq rfl
  have hu' : ¬Higher o U t := fun h => h.exact_false hu rfl
  have hv : OrdGe o V t := by
    by_contra hn
    obtain ⟨hn₁, hn₂⟩ := not_or.mp hn
    have hl : o V < t := lt_of_not_ge hn₂
    have hh := p.ric_leading ht₁.le (hl.trans ht₁).le (by linarith) h₀ (OrdGe.of_eq rfl)
    have hh' := Higher.cancel_at p.order hu (t := t) rfl hh
    have h := (Higher.of_ge h₀ hl).sub p.order hh'
    rw [sub_sub_cancel] at h
    have hc : Higher o (((1-t : ℚ) : K)*V) (o V) := by
      simpa only [Rat.cast_sub, Rat.cast_one] using h
    exact (p.rat_cancel (by linarith : 1-t ≠ 0) hc).exact_false hn₁ rfl
  have he := Higher.cancel_at p.order hu (t := t) rfl
    (p.ric_leading ht₁.le ht₁.le (by linarith) h₀ hv)
  by_cases hp : P = 0
  · exact p.quadratic_exclusion ht₁ ht₀.ne h₀ hv hu' he
      (by rw [hp, mul_zero, zero_mul, zero_mul]; exact Higher.zero _ _)
  rcases lt_trichotomy t (-1) with hl | hl | hl
  · have hq := p.quad_leading ht₁ h₀ hv
    have h' := (hq.mono (by linarith : 1+3*t ≤ t+t)).sub p.order
      (Higher.of_ge (p.quadratic_ge h₀ hv) (by linarith))
    rw [add_sub_cancel_left] at h'
    have h8 : (8 : K) ≠ 0 := by norm_num
    have hph := mul_ne_zero (mul_ne_zero h8 hp) p.hne
    apply h'.exact_false (mul_ne_zero hph (pow_ne_zero _ hu))
    rw [p.order.mul _ _ hph (pow_ne_zero _ hu), p.order.mul _ _ (mul_ne_zero h8 hp) p.hne,
      p.order.mul _ _ h8 hp, p.order.pow hu, p.op hp, p.oh,
      show o (8 : K) = 0 from p.unit (by decide : 8 ≠ 0)]
    push_cast
    unfold t
    ring
  · rw [hl] at h₀ hv hu' he
    exact p.slope_exclusion h₀ hv hu' he
  · exact p.quadratic_exclusion ht₁ ht₀.ne h₀ hv hu' he (Higher.of_ge (p.cubic h₀) (by linarith))

end QS.ActiveClock.Torsion.Plane
