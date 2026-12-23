module

public import QS.Lib.ParticularAlgGrade
import Mathlib.Tactic.Ring

/-! Retain coefficients through relative error |X/p|. This is
strictly finer than the scale |X²/p| even if the latter is small. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

noncomputable section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation Germ Γ}
  {p x a b A B : Germ} {m n : ℕ}

structure Est (v : Valuation Germ Γ) (p x : Germ) (m : ℕ) (a A : Germ) : Prop where
  size : Size v p x
  coeff : v A ≤ 1
  err : v (a-A*p^m) * v p ≤ v x * v p^m

namespace Est

theorem bound (h : Est v p x m a A) : v a ≤ v p^m := by
  have h₁ : v (a-A*p^m) ≤ v p^m := by
    apply le_of_mul_le_mul_right _ h.size.pp
    exact h.err.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h.size.strict.le zero_le)
  have h₂ : v (A*p^m) ≤ v p^m := by
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left zero_le h.coeff
  simpa only [sub_add_cancel] using v.map_add_le h₁ h₂

theorem precise (h : Size v p x) (ha : v A ≤ 1) : Est v p x m (A*p^m) A :=
  ⟨h, ha, by simp⟩

theorem const (h : Size v p x) (ha : v a ≤ 1) : Est v p x 0 a a := by
  simpa using precise (m := 0) h ha

theorem num (h : Size v p x) (n : ℕ) [n.AtLeastTwo] :
    Est v p x 0 (OfNat.ofNat n) (OfNat.ofNat n) :=
  const h (Near.num n v).le

theorem pole (h : Size v p x) : Est v p x 1 p 1 := by
  simpa using precise (m := 1) (A := 1) h (by simp)

theorem ratio (h : Size v p x) : Est v p x 1 (x^2) (x^2/p) := by
  have he : v (x^2/p) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ h.pp).mpr h.square
  simpa only [pow_one, div_mul_cancel₀ _ h.pn] using precise (m := 1) h he

theorem drop (h : Size v p x) (ha : v a ≤ v x*v p^m) : Est v p x (m+1) a 0 := by
  refine ⟨h, by simp, ?_⟩
  rw [zero_mul, sub_zero, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha zero_le

theorem lower (h : Size v p x) (ha : v a ≤ v p^m) : Est v p x (m+1) a 0 :=
  drop h (ha.trans (le_mul_of_one_le_left zero_le h.large.le))

theorem tilt (h : Size v p x) : Est v p x 1 x 0 :=
  drop (m := 0) h (by simp)

theorem raise (h : Est v p x m a A) : Est v p x (m+1) a 0 := lower h.size h.bound

theorem add (h : Est v p x m a A) (g : Est v p x m b B) : Est v p x m (a+b) (A+B) := by
  refine ⟨h.size, v.map_add_le h.coeff g.coeff, ?_⟩
  rw [show a+b-(A+B)*p^m = (a-A*p^m)+(b-B*p^m) by ring, ← map_mul, add_mul]
  apply v.map_add_le <;> rw [map_mul]
  · exact h.err
  · exact g.err

theorem neg (h : Est v p x m a A) : Est v p x m (-a) (-A) := by
  refine ⟨h.size, by rw [v.map_neg]; exact h.coeff, ?_⟩
  rw [show -a - -A*p^m = -(a-A*p^m) by ring, v.map_neg]
  exact h.err

theorem sub (h : Est v p x m a A) (g : Est v p x m b B) : Est v p x m (a-b) (A-B) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Est v p x m a A) (g : Est v p x n b B) :
    Est v p x (m+n) (a*b) (A*B) := by
  refine ⟨h.size, by rw [map_mul]; exact (mul_le_of_le_one_left zero_le h.coeff).trans g.coeff, ?_⟩
  rw [show a*b-A*B*p^(m+n) = (a-A*p^m)*b + (b-B*p^n)*(A*p^m) by rw [pow_add]; ring,
    ← map_mul, add_mul, pow_add]
  apply v.map_add_le
  · rw [mul_right_comm, map_mul, map_mul, ← mul_assoc]
    exact mul_le_mul' h.err g.bound
  · rw [mul_right_comm, map_mul, map_mul, mul_comm (v p^m), ← mul_assoc]
    exact mul_le_mul' g.err (precise h.size h.coeff (m := m)).bound

theorem sq (h : Est v p x m a A) : Est v p x (m+m) (a^2) (A^2) := by
  rw [pow_two, pow_two]
  exact h.mul h

theorem unit (h : Est v p x m a A) (hb : v b ≤ 1) : Est v p x m (b*a) (b*A) := by
  simpa only [zero_add] using (const h.size hb).mul h

theorem div_const (h : Est v p x m a A) (hb : v b⁻¹ ≤ 1) : Est v p x m (a/b) (A/b) := by
  simpa only [div_eq_mul_inv, Nat.add_zero] using h.mul (const h.size hb)

theorem vanish (h : Est v p x m 0 A) : v A * v p ≤ v x := by
  have he := h.err
  rw [zero_sub, v.map_neg, map_mul, map_pow, mul_right_comm] at he
  exact le_of_mul_le_mul_right he (pow_pos h.size.pp _)

end Est

end

end QS.ParticularAlg.Joint
