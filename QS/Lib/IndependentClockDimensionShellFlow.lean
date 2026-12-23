module

public import QS.Lib.IndependentClockDimensionShellGrade
public import QS.Lib.IndependentClockDimensionScaleChoice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Velocities before and after subtracting the weighted Euler field. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar

variable {K : Type*} [Field K] {x : ℕ → K} {D : Derivation ℤ K K} {e : K}

def speed (e : K) (x : ℕ → K) (D : Derivation ℤ K K) (j : ℕ) :=
  e^(order j+1)*D (x j)

theorem change (D : Derivation ℤ K K) (e u : K) (n : ℕ) :
    e*D (e^n*u) = e^(n+1)*D u+n*D e*(e^n*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' e n,mul_assoc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,
      ← mul_assoc e e,mul_assoc e e,ih,pow_succ' e (n+1),Nat.cast_succ]
    ring

theorem speed_eq (e : K) (x : ℕ → K) (D : Derivation ℤ K K) (j : ℕ) :
    e*D (point e x j) = speed e x D j+order j*D e*point e x j := change D e _ _

variable (h : Orbit x D) (e : K)

include h

theorem speed_x : speed e x D 4 = point e x 4^2+2*point e x 1^2*point e x 2*point e x 12*e+
    (-point e x 1^4*point e x 2^2+point e x 2^2)*e^2 := by
  simp [speed,point,order,Pole.up,grade,h.model.d_x]
  ring

theorem speed_p : speed e x D 5 = point e x 40*point e x 5-point e x 41*point e x 12 := by
  simp [speed,point,order,Pole.up,grade,h.dp]
  ring

theorem speed_y : speed e x D 12 = point e x 40*point e x 12+point e x 41*point e x 5 := by
  simp [speed,point,order,Pole.up,grade,h.dy]
  ring

theorem speed_a : speed e x D 40 = -2*point e x 40^2+point e x 44 := by
  simp [speed,point,order,Pole.up,grade,h.da]
  ring

theorem speed_b : speed e x D 41 = point e x 42 := by
  rw [speed,h.dw];rfl

theorem speed_s : speed e x D 42 = -4*point e x 40*point e x 42+point e x 45 := by
  simp [speed,point,order,Pole.up,grade,h.dh]
  ring

theorem speed_z : e*D (x 43) = x 43*(-2*point e x 40) := by
  simp [point,order,Pole.up,grade,h.dz]
  ring

variable {e} {R : Subring K} (hr : Contains R (point e x) quadState) (he : e ∈ R)

include hr he

theorem speed_mem (j : ℕ) (hj : j ∈ ratesState) : speed e x D j ∈ R := by
  have hp (i) (hi : i ∈ quadState) := hr i hi
  have h₁ := hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  have hx := hp 4 (by decide)
  have hu := hp 5 (by decide)
  have hv := hp 12 (by decide)
  have ha := hp 40 (by decide)
  have hb := hp 41 (by decide)
  have hs := hp 42 (by decide)
  have hl := hp 44 (by decide)
  have hw := hp 45 (by decide)
  have hall : ∀ j ∈ ratesState, j = 4 ∨ j = 5 ∨ j = 12 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨
      j = 0 ∨ j = 1 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 43 ∨ j ∈ RowLift.consts := by
    decide +kernel
  rcases hall j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
  · rw [speed_x h]
    repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem |
      apply ofNat_mem | apply pow_mem
  · rw [speed_p h]; exact R.sub_mem (R.mul_mem ha hu) (R.mul_mem hb hv)
  · rw [speed_y h]; exact R.add_mem (R.mul_mem ha hv) (R.mul_mem hb hu)
  · rw [speed_a h]
    exact R.add_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) (pow_mem ha _)) hl
  · rw [speed_b h]; exact hs
  · rw [speed_s h]
    exact R.add_mem (R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 4)) ha) hs) hw
  · have hk := hp 0 (by decide)
    rw [show speed e x D 0 = -point e x 0*point e x 4+point e x 0*point e x 5 by
      simp [speed,point,order,Pole.up,grade,h.model.d_k];ring]
    exact R.add_mem (R.mul_mem (R.neg_mem hk) hx) (R.mul_mem hk hu)
  · rw [show speed e x D 1 = point e x 1*point e x 4-point e x 1*point e x 5 by
      simp [speed,point,order,Pole.up,grade,h.model.d_ki];ring]
    exact R.sub_mem (R.mul_mem h₁ hx) (R.mul_mem h₁ hu)
  · rw [speed,h.model.d_a]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using R.mul_mem (R.neg_mem h₂) (hp 20 (by decide))
  · rw [speed,h.model.d_b]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using R.mul_mem h₂ (hp 19 (by decide))
  · rw [speed,h.model.d_c]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using
      R.mul_mem (R.mul_mem (R.neg_mem (ofNat_mem R 2)) h₂) (hp 22 (by decide))
  · rw [speed,h.model.d_d]
    apply R.mul_mem (pow_mem he _)
    simpa [point,order,Pole.up,grade] using
      R.mul_mem (R.mul_mem (ofNat_mem R 2) h₂) (hp 21 (by decide))
  · rw [speed,show order 43 = 0 by decide,zero_add,pow_one,speed_z h]
    have hz : x 43 ∈ R := by simpa [point,order,Pole.up,grade] using hp 43 (by decide)
    exact R.mul_mem hz (R.mul_mem (R.neg_mem (ofNat_mem R 2)) ha)
  rw [speed,h.model.consts_ok j hc,mul_zero]; exact R.zero_mem

omit h he hr in
theorem inv_deriv {j : ℕ} (hj : j ∈ Slice.weights) (hp : e*x j = 1)
    (hw : speed e x D j ∈ R) : D e ∈ R := by
  have hi : ∀ j ∈ Slice.weights, order j = 1 := by decide +kernel
  have hv := congrArg D hp
  rw [Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hv
  rw [show D e = -speed e x D j by
    rw [speed,hi _ hj]
    linear_combination e*hv-D e*hp]
  exact R.neg_mem hw

end QS.IndependentClock.Shell
