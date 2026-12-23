module

public import QS.Proofs.CoreZeroGainPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Controlling the two real streams without a lower bound on the
background shear or the trace coefficient. The letters a and k below
stand for their nonnegative magnitudes, fixed on one orbit. -/

@[expose] public section

namespace QS.CoreZero.Orbit

noncomputable section

def factor (C : ℝ) := transportCost * (3*C)

theorem factor_pos {C : ℝ} (h : 0 < C) : 0 < factor C := by
  have := cost_pos
  unfold factor
  positivity

def weightCost (C : ℝ) := 2*C + 2*factor C*(1+C*(1+2*C))

theorem weightCost_pos {C : ℝ} (h : 0 < C) : 0 < weightCost C := by
  have := factor_pos h
  unfold weightCost
  positivity

/-- Elementary absorption with nonnegative quantities, including x = 0. -/
theorem absorb {x b d : ℝ} (hx : 0 ≤ x) (hd : 2*d ≤ 1)
    (h : x ≤ b+d*x) : x ≤ 2*b := by
  linarith only [h,mul_le_mul_of_nonneg_right hd hx]

private theorem comparable {a k s L M H R C d : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (k0 : 0 ≤ k) (ks : k ≤ s)
    (cp : 0 ≤ C) (dp : 0 ≤ d)
    (lp : 0 ≤ L) (hp : 0 ≤ H) (rp : 0 ≤ R)
    (rel : s*k ≤ 2*a^2) (small : 2*(d*s*C) ≤ 1)
    (full : M ≤ C*(L+H+R)) (harm : a^2*H ≤ C*L)
    (row : k*R ≤ d*(L+k*s*M)) :
    s*k*R ≤ 2*d*(1+C*(1+2*C))*L := by
  have sl : s*k*L ≤ L :=
    mul_le_of_le_one_left lp ((mul_le_of_le_one_left k0 s1).trans (ks.trans s1))
  have sh : s*k*H ≤ 2*C*L := by
    calc
      _ ≤ 2*a^2*H := by gcongr
      _ = 2*(a^2*H) := by ring
      _ ≤ 2*(C*L) := by gcongr
      _ = _ := by ring
  have b : k*R ≤ 2*(d*(1+C*(1+2*C))*L) := by
    apply absorb (mul_nonneg k0 rp) small
    refine row.trans ?_
    have h := mul_le_mul_of_nonneg_left full (show 0 ≤ s*k by positivity)
    have w : k*s*M ≤ C*(L + 2*C*L) + s*C*(k*R) := by
      linarith only [h,mul_le_mul_of_nonneg_left (add_le_add sl sh) cp]
    linarith only [mul_le_mul_of_nonneg_left w dp]
  rw [mul_assoc s k R]
  apply (mul_le_of_le_one_left (mul_nonneg k0 rp) s1).trans
  exact b.trans_eq (by ring)

/-- In the larger-k case use only the algebraic bound on E. In the
other case the factor in the transport error is small enough to absorb
against the harmonic equation. -/
theorem weight_bound {a k L M H E F C : ℝ}
    (a0 : 0 ≤ a) (k0 : 0 ≤ k) (s1 : a+k ≤ 1)
    (cp : 0 < C) (lp : 0 ≤ L) (hp : 0 ≤ H) (ep : 0 ≤ E) (fp : 0 ≤ F)
    (small : 2*(factor C*(a+k)*C) ≤ 1)
    (full : M ≤ C*(L+H+(E+F))) (harm : a^2*H ≤ C*L) (real : k^2*E ≤ C*L)
    (row : k*(E+F) ≤ factor C*(L+k*(a+k)*M)) :
    (a+k)*k*E ≤ weightCost C * L := by
  have dp := factor_pos cp
  rw [weightCost,add_mul (2*C)]
  rcases le_total a k with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [real,mul_le_mul_of_nonneg_right h (mul_nonneg k0 ep)]
  · have r := comparable (add_nonneg a0 k0) s1 k0 (le_add_of_nonneg_left a0) cp.le
      dp.le lp hp (add_nonneg ep fp)
      (by nlinarith [mul_le_mul_of_nonneg_right h k0, mul_le_mul_of_nonneg_right h a0])
      small full harm row
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right fp) (by positivity)).trans r)

end
end QS.CoreZero.Orbit
