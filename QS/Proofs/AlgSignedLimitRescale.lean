module

public import QS.Proofs.AlgSignedLimitSystem
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! If x has a pole over k infinity we rescale once more, by x.
This changes the jet recurrence from radial rate w to tilt rate 1. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

variable {R : Type} [Field R] [Algebra ℂ R]
  {a b w y z r l u d Z g h j : R} {E : Derivation ℂ R R}

theorem change_clock (hb : a*b = 1) :
    vel E a 1 = a • vel E 1 b := by
  rw [vel,vel,smul_smul,show a*(1-b)=a-1 by rw [mul_sub,mul_one,hb]]

theorem change_jets (E : Derivation ℂ R R) (a w r : R)
    (he : (a • E : Derivation ℂ R R) a = a*(a*w-1)) (m : ℕ) :
    jets (a • E) 1 (a*r) m = a^m * jets E w r m := by
  have hh (m : ℕ) : (a • E : Derivation ℂ R R) (a^m) = a^m*m*(a*w-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Derivation.leibniz,he,ih,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
      ring
  induction m with
  | zero => simp [jets]
  | succ m ih =>
    rw [jets,ih,Derivation.leibniz,hh,smul_eq_mul,smul_eq_mul,jets]
    change a^m*(a*E (jets E w r m)) + _ + _ = _
    ring

omit [Algebra ℂ R] in
theorem Q_scale (a b w h j g d Z : R) :
    Q a (a*b) (a*w) h j g d Z = a^2*Q 1 b w h j g d Z := by
  unfold Q pq sq
  ring

omit [Algebra ℂ R] in
theorem C_scale (a b w y z r l u g d Z : R) :
    C a (a*b) (a^1*w) (a^2*y) (a^3*z) (a^1*r) (a^2*l) (a^3*u) g d Z =
      a^3*C 1 b w y z r l u g d Z := by
  unfold C pc sc
  ring

omit [Algebra ℂ R] in
theorem M_scale (a b w y z r l u g d Z : R) :
    M a (a*b) (a^1*w) (a^2*y) (a^3*z) (a^1*r) (a^2*l) (a^3*u) g d Z =
      a^4*M 1 b w y z r l u g d Z := by
  unfold M pm sm
  ring

theorem reciprocal (hb : b ≠ 0) (he : (1-b)*E b = b*(b-w)) :
    vel E b⁻¹ 1 b⁻¹ = b⁻¹*(b⁻¹*w-1) := by
  rw [change_clock (inv_mul_cancel₀ hb)]
  change b⁻¹*((1-b)*E b⁻¹) = _
  rw [E.leibniz_inv,smul_eq_mul]
  field_simp
  linear_combination -he

theorem rescale (hb : b ≠ 0) (he : (1-b)*E b = b*(b-w))
    (e : Equations E 1 b w w h j g d Z) :
    Equations E b⁻¹ 1 1 (b⁻¹*w) h j g d Z := by
  have hab := inv_mul_cancel₀ hb
  have hd := reciprocal hb he
  have hh := change_clock (E := E) hab
  rw [hh] at hd
  have hj (r : R) (m : ℕ) :
      jets (vel E b⁻¹ 1) 1 (b⁻¹*r) m = b⁻¹^m * jets (vel E 1 b) w r m := by
    rw [hh]
    exact change_jets _ _ _ _ hd _
  have hs : (b⁻¹-1)*h-b⁻¹*w = b⁻¹*((1-b)*h-w) := by
    linear_combination h * hab
  obtain ⟨hc,hm⟩ := e.rows
  refine ⟨?_,?_,?_⟩
  · simpa only [hab,e.speed,mul_zero] using Q_scale b⁻¹ b w h j g d Z
  · rw [hs,hj,hj,hj,hj,hj,hj]
    conv_lhs => arg 2; rw [←hab]
    rw [C_scale,hc,mul_zero]
  · rw [hs,hj,hj,hj,hj,hj,hj]
    conv_lhs => arg 2; rw [←hab]
    rw [M_scale,hm,mul_zero]

end

end QS.ParticularAlg.ConicEnd
