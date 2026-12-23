module

public import QS.Lib.ActiveClockFieldPlaneSmall
public import QS.Lib.ActiveClockFieldLogEstimate
public import QS.Lib.ActiveClockFieldReduced
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Differential projection in H=1/Y, U=Hx, V=H²DY. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open RowLift MomentField LogOrder

noncomputable section

variable {K : Type*} [Field K] {o : K → ℚ} {x : ℕ → K} {δ : Derivation ℤ K K}

def H (x : ℕ → K) := (x 12)⁻¹
def U (x : ℕ → K) := H x * x 4
def V (x : ℕ → K) := H x ^ 2 * x 13
def N (x : ℕ → K) := x 2 * x 1 ^ 2
def P (x : ℕ → K) := x 5 - x 4
def bias (x : ℕ → K) := x 2 ^ 2 * (1 - x 1 ^ 4)
def coeffs := [0,1,2,3,19,20,21,22,25,26,27,28,29,30,35,36,37]

structure AtY (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) : Prop where
  model : Model x δ
  rows : Reduced x
  order : IsOrder o
  scalar : ∀ q : ℚ, (q : K) ≠ 0 → o (q : K) = 0
  fixed : ∀ i ∈ coeffs, x i ≠ 0 → o (x i) = 0
  jets : ∀ n : ℕ, δ^[n] (P x) ≠ 0 → o (δ^[n] (P x)) = 0
  ne : x 12 ≠ 0
  pole : o (x 12) = -1
  estU : Estimate o δ (H x) (V x) (U x)
  estV : Estimate o δ (H x) (V x) (V x)

/-- Necessary orders in the three polynomial rows. -/
structure Leading (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) : Prop where
  dv : ∀ t : ℚ, t ≤ 1/2 → OrdGe o (U x) t → OrdGe o (V x) t →
    Higher o (U x ^ 2 + 5*U x*V x - 6*V x ^ 2 + 8*P x*H x*U x ^ 3 + 3*N x*H x -
      2*H x*δ (V x)) (t+t)
  slope : V x ≠ 0 → o (V x) = -1 → Higher o (U x - 2*V x) (-1) →
    Higher o (608*P x*(H x*V x) + 17) 0
  center : OrdGe o (U x) 0 → OrdGe o (V x) 0 → Higher o (U x - V x) 0 →
    Higher o (U x ^ 2*(U x ^ 2+1)) 0
  half : OrdGe o (U x) (1/2) → OrdGe o (V x) (1/2) →
    Higher o (5*U x ^ 2 + 13*U x*V x + 10*N x*H x) 1

theorem H_deriv (h : Model x δ) : δ (H x) = -V x := by
  rw [H, Derivation.leibniz_inv, neg_smul, smul_eq_mul, h.d_T0]
  rfl

theorem U_deriv (h : Model x δ) (hy : x 12 ≠ 0) :
    H x * δ (U x) = U x * (U x - V x) + 2*N x*H x + bias x*H x ^ 2 := by
  have he : H x * x 12 = 1 := inv_mul_cancel₀ hy
  unfold U
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, H_deriv h, h.d_x]
  unfold N bias
  linear_combination 2*x 2*x 1^2*H x * he

namespace AtY

variable (p : AtY x δ o)
include p

theorem h_order : o (H x) = 1 := by rw [H, p.order.inv p.ne, p.pole, neg_neg]

theorem ge (i : ℕ) (hi : i ∈ coeffs) : OrdGe o (x i) 0 :=
  or_iff_not_imp_left.mpr fun h => (p.fixed i hi h).ge

theorem n_ne : N x ≠ 0 := by
  have hk := right_ne_zero_of_mul
    (p.model.guard_k ▸ (one_ne_zero : (1 : K) ≠ 0) : x 0 * x 1 ≠ 0)
  have hn := left_ne_zero_of_mul
    (p.model.guard_nu ▸ (one_ne_zero : (1 : K) ≠ 0) : x 2 * x 3 ≠ 0)
  exact mul_ne_zero hn (pow_ne_zero _ hk)

theorem n_order : o (N x) = 0 := by
  have hk := right_ne_zero_of_mul
    (p.model.guard_k ▸ (one_ne_zero : (1 : K) ≠ 0) : x 0 * x 1 ≠ 0)
  have hn := left_ne_zero_of_mul
    (p.model.guard_nu ▸ (one_ne_zero : (1 : K) ≠ 0) : x 2 * x 3 ≠ 0)
  rw [N, p.order.mul _ _ hn (pow_ne_zero _ hk), p.order.pow hk,
    p.fixed 1 (by decide) hk, p.fixed 2 (by decide) hn, mul_zero, add_zero]

theorem bias_order : OrdGe o (bias x * H x ^ 2) 2 := by
  have h₁ : OrdGe o (x 2 ^ 2) 0 := by simpa using p.order.ge_pow (p.ge 2 (by decide)) 2
  have h₂ : OrdGe o (x 1 ^ 4) 0 := by simpa using p.order.ge_pow (p.ge 1 (by decide)) 4
  have h₃ := p.order.ge_sub (OrdGe.of_eq p.order.one) h₂
  simpa only [bias, Nat.cast_ofNat, zero_add, mul_one] using!
    p.order.ge_mul (p.order.ge_mul h₁ h₃) (p.order.ge_pow (OrdGe.of_eq p.h_order) 2)

theorem plane (hl : Leading x δ o) : Plane o (U x) (V x) (H x) (N x) (P x) := by
  refine ⟨p.order, p.scalar, inv_ne_zero p.ne, p.h_order, p.n_ne, p.n_order,
    p.jets 0, ?_, ?_, hl.slope, hl.center, hl.half⟩
  · intro t v ht hv hu hw
    have hh := (p.estU t v hu hw (by linarith)).sub p.order
      (Higher.of_ge p.bias_order (by linarith))
    rw [U_deriv p.model p.ne] at hh
    convert hh using 1
    ring
  · intro t ht hu hw
    have h₂ : OrdGe o (2 : K) 0 :=
      or_iff_not_imp_left.mpr fun hn => (show o (2 : K) = 0 by
        simpa using p.scalar 2 (by simpa)).ge
    have hh := (hl.dv t ht hu hw).add p.order
      ((p.estV t t hw hw (by linarith)).times p.order h₂)
    convert hh using 1
    ring

end AtY

end

end QS.ActiveClock.Torsion
