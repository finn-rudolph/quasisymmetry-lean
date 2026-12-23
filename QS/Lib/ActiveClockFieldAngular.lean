module

public import QS.Lib.ActiveClockFieldPrincipal
public import QS.Lib.ActiveClockFieldAngularCheck
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The fourth layer on the strictly W-dominant chart cannot vanish. -/

public section

namespace QS.ActiveClock.Polar

open RowLift Packed Cert MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ} {e : K}

theorem Principal.angular (h : Principal x) (ha : x 40 = 0) (hs : x 42 = 0)
    (hg : 24 * x 43 * (x 5 ^ 2 + x 12 ^ 2) = 1) :
    val x (piece prolonged 4) =
      48 * (x 1 ^ 2 * (x 5 ^ 2 + x 12 ^ 2)) * (x 5 * x 41 ^ 4) := by
  have h₁ : Gives x (raw []) (x 40) := fun _ => (eval_nil x).trans ha.symm
  have h₂ : Gives x (raw []) (x 42) := fun _ => (eval_nil x).trans hs.symm
  have hc : ∀ c ∈ angularSub, Gives x c.2 (x c.1) := by
    intro c hc
    simp only [angularSub, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact fun _ => h.DDL_eq
    · exact fun _ => h.DB_eq
    · exact fun _ => h.DL_eq
    · exact fun _ => h.B_eq
    · exact fun _ => h.L_eq
    · exact h₁
    · exact h₂
  have hguard := ((num x 24).mul ((var x 43).mul (Orbit.G_val x))).add (num x (-1))
  have hq := (num x 2).add ((num x (-12)).mul ((var x 0).square.mul (var x 43)))
  have hf := (num x 48).mul ((var x 1).square.mul ((Orbit.G_val x).mul ((var x 5).mul
    ((var x 41).square.square.mul ((num x 1).add (hguard.mul hq))))))
  have he := (substs_val (piece prolonged 4) hc).of_check hf angular_check
  push_cast at he
  rw [← mul_assoc 24, hg] at he
  rw [he]
  ring

namespace Scale

variable [CharZero K] (p : Scale x δ o e)
include p

theorem angular_H (ha : Higher o (x 40) (-(o e))) :
    Higher o (x 42) (2 * -(o e)) := by
  have hh := (ha.pow p.order (by decide : 0 < 4)).mul_ge p.order (p.int_ge 4)
  norm_num at hh
  rw [mul_comm _ (4 : K), ← mul_neg] at hh
  have hs := p.leading.sub p.order hh
  rw [add_sub_cancel_left] at hs
  apply Higher.root p.order (by decide : 0 < 2)
  convert hs using 1
  norm_num; ring

theorem angular_impossible (hw : e * x 41 = 1) (ha : Higher o (x 40) (-(o e))) : False := by
  let z : ℕ → K := fun i => if i = 40 ∨ i = 42 then 0 else x i
  have hz : Agrees o e x z ratesState := by
    intro i hi
    by_cases he : i = 40 ∨ i = 42
    · rcases he with rfl | rfl
      · rw [show grade 40 = 1 from rfl, Nat.cast_one, one_mul]
        exact Initial.zero ha
      · rw [show grade 42 = 2 from rfl, Nat.cast_ofNat]
        exact Initial.zero (p.angular_H ha)
    · simp only [z, ite_eq_right he]
      exact Initial.refl (p.gs _ hi)
  have hv := p.V_higher hz
  have hg : 24 * atFrame z 43 * (atFrame z 5 ^ 2 + atFrame z 12 ^ 2) = 1 := by
    rw [rates_eq z (by decide : 43 ∈ ratesState), rates_eq z (by decide : 5 ∈ ratesState),
      rates_eq z (by decide : 12 ∈ ratesState)]
    exact p.h.guard
  have h₁ : atFrame z 40 = 0 := rates_eq z (by decide)
  have h₂ : atFrame z 42 = 0 := rates_eq z (by decide)
  rw [(atFrame_system z).angular h₁ h₂ hg, rates_eq z (by decide : 1 ∈ ratesState),
    rates_eq z (by decide : 5 ∈ ratesState), rates_eq z (by decide : 12 ∈ ratesState),
    rates_eq z (by decide : 41 ∈ ratesState)] at hv
  change Higher o (48 * (x 1 ^ 2 * (x 5 ^ 2 + x 12 ^ 2)) * (x 5 * x 41 ^ 4)) _ at hv
  have h48 : (48 : K) ≠ 0 := by norm_num
  have hn := p.h.norm_ne
  have hp := p.p_nonzero hw
  have hi := p.h.ki_ne
  have hw' := right_ne_zero_of_mul (hw ▸ (one_ne_zero : (1 : K) ≠ 0) : e * x 41 ≠ 0)
  have hw₀ := p.order.mul _ _ p.ne hw'
  rw [hw, p.order.one] at hw₀
  have h48' : o 48 = 0 := by simpa using p.ints 48 (by norm_num)
  have hc := mul_ne_zero h48 (mul_ne_zero (pow_ne_zero 2 hi) hn)
  have hd := mul_ne_zero hp (pow_ne_zero 4 hw')
  have hl := hv.resolve_left (mul_ne_zero hc hd)
  rw [p.order.mul _ _ hc hd, p.order.mul _ _ h48 (mul_ne_zero (pow_ne_zero _ hi) hn),
    p.order.mul _ _ (pow_ne_zero _ hi) hn, p.order.mul _ _ hp (pow_ne_zero _ hw'),
    p.order.pow hi, p.order.pow hw', p.fixed 1 (by decide) hi, p.fixed 5 (by decide) hp,
    h48', p.norm] at hl
  norm_num at hl
  linarith

end Scale

end QS.ActiveClock.Polar
