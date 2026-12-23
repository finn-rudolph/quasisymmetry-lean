module

public import QS.Proofs.FlatFrontierFixedShell
public import QS.Proofs.FlatFrontierFixedSlope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The normalized geometric coefficient decreases strictly with the squared radius at the join,
uniformly over unit directions. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierMarked
open scoped ContDiff

theorem gap_identity {F A x b : ℝ} (hF : 0 < F) (hx : 0 < x)
    (hb : 0 < b) (hD : 0 < x*F-A^2) (he : x*F-A^2 = b^2*x) (v z : ℝ) :
    (x*F-A^2)⁻¹ * (x⁻¹ * v^2 + (v * (A / b / x) + z / b)^2) =
      (z^2 / (x*F-A^2) + (v*F+A*z)^2 / (x*F-A^2)^2) / F := by
  have h : (v * (A / b / x) + z / b)^2 = (v*A+z*x)^2 / (x*(x*F-A^2)) := by
    rw [he]
    field_simp
  rw [h]
  field_simp
  ring

namespace Shell

variable {d : FlatCollar} (s : Shell d) (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

noncomputable def zeta (k : ℤ × ℤ) (p : Plane) := s.F * skew d k p d.t₀
noncomputable def top (k : ℤ × ℤ) (p : Plane) := p.2*s.F+s.A*s.zeta k p

include s in
theorem x_pos (m : ℝ) : 0 < squareR d m := s.left.trans_le (s.mem m).1

include hv

theorem den_b (m) : squareR d m*s.F - s.A^2 = d.frame.b (center d m)^2 * squareR d m := by
  rw [s.den hv,mul_pow]; rfl

include hk

theorem nonzero_pair {p : Plane} (hp : p ≠ 0) : s.zeta k p ≠ 0 ∨ s.top k p ≠ 0 := by
  by_contra! h
  have h₂ : p.2 = 0 := by
    have H := h.2
    rw [top,h.1,mul_zero,add_zero] at H
    exact (mul_eq_zero.mp H).resolve_right s.strength_pos.ne'
  have H := h.1
  rw [zeta,skew,h₂,zero_mul,sub_zero] at H
  have H' := (mul_eq_zero.mp H).resolve_left s.strength_pos.ne'
  exact hp (Prod.ext ((mul_eq_zero.mp H').resolve_left (pitchA_ne hv hk hv.frontier.mem)) h₂)

include hG hθ

theorem slopeT_eq (p : Plane) (m) :
    slopeT d θ γ p (0,m) = p.2 * (s.A / d.frame.b (center d m) / squareR d m) +
      s.zeta k p / d.frame.b (center d m) := by
  rw [(slope_jet hv hG hk hθ m p).1,target]
  change p.2 * (d.frame.A (center d m) / _ / _) + ‖d.frame.star (center d m)‖ ^ 2 *
    skew d k p (d.s (G (d.base (0,m)))) / _ = _
  rw [s.pairing,s.strength,(label_jet hv hG m).1]; rfl

theorem slopeC_eq (p : Plane) (m) :
    slopeC d θ γ p (0,m) = s.zeta k p / d.frame.b (center d m) := by
  rw [slopeC,s.slopeT_eq hv hG hk hθ]
  have hw : d.omega (0,m) = s.A / d.frame.b (center d m) / squareR d m := by
    rw [← s.pairing m]; rfl
  rw [hw,add_sub_cancel_left]

theorem slopeG_eq (p : Plane) (m) :
    slopeG d θ γ p (0,m) =
      (s.zeta k p ^ 2 / (squareR d m*s.F-s.A^2) +
        s.top k p ^ 2 / (squareR d m*s.F-s.A^2)^2) / s.F := by
  rw [slopeG,s.slopeT_eq hv hG hk hθ]
  change d.frame.ℓ (center d m) ^ 2 * _ = _
  rw [s.ell_sq hv]
  exact gap_identity s.strength_pos (s.x_pos m) (hv.regular.b_pos (center_reg hv m))
    (s.den_pos (s.mem m)) (s.den_b hv m) p.2 (s.zeta k p)

include s

theorem slopeG_lt {p : Plane} (hp : p ≠ 0) {u v} (h : squareR d u < squareR d v) :
    slopeG d θ γ p (0,v) < slopeG d θ γ p (0,u) := by
  have hd := s.den_pos (s.mem u)
  have he := sub_lt_sub_right (mul_lt_mul_of_pos_right h s.strength_pos) (s.A^2)
  have hf := pow_lt_pow_left₀ he hd.le (by decide : 2 ≠ 0)
  rw [s.slopeG_eq hv hG hk hθ,s.slopeG_eq hv hG hk hθ]
  apply div_lt_div_of_pos_right _ s.strength_pos
  rcases s.nonzero_pair hv hk hp with hz|hz
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_left (sq_pos_of_ne_zero hz) hd he)
      (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hd) hf.le)
  · exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg _) hd he.le)
      (div_lt_div_of_pos_left (sq_pos_of_ne_zero hz) (sq_pos_of_pos hd) hf)

end Shell
end QS.FlatFixed
