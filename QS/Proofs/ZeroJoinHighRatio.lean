module

public import QS.Proofs.ZeroJoinHighPeriodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Periodicity rules out the exceptional nonconstant solutions of the
Wronskian equation. The normal correction M may be any dot-constant
analytic trace. -/

public section

namespace QS.Meridian.High.Point.View

variable {A₀ : ℝ}

variable {b : Point A₀} {K : Type} [Field K] {v : b.View K} {x M : K}

theorem d_one (v : b.View K) : v.dot 1 = 0 := by
  have h := v.dprod 1 1
  simp only [one_mul,mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem d_two (v : b.View K) : v.dot 2 = 0 := by
  rw [← one_add_one_eq_two,map_add,v.d_one,zero_add]

/-- Both `dot` and the rescaling `E = b² dot` used for an isodynamic
join preserve tangential fractions. Neither clock admits a fraction with
derivative identically one. -/
structure Clock (v : b.View K) (D : K → K) : Prop where
  prod : ∀ x y, D (x*y) = D x*y + x*D y
  neg_two : D (-2) = 0
  closed : ∀ {x}, v.Ratio x → v.Ratio (D x)
  no_one : ∀ {x}, v.Ratio x → D x ≠ 1

theorem dot_clock (v : b.View K) : v.Clock v.dot where
  prod := v.dprod
  neg_two := by rw [map_neg, v.d_two, neg_zero]
  closed := fun hx => hx.dot
  no_one := by
    intro x hx he
    have h : v.Track (v.dot x) (fun _ => 1) := by rw [he]; exact .one
    exact hx.no_pos h fun _ _ => one_pos

theorem Clock.wronskian {D : K → K} (d : v.Clock D) (hx : v.Ratio x) (h : 3*(D x)^2 - 2*x*D (D x) = 0) :
    D x = 0 := by
  by_contra hn
  let z := -2*x*(D x)⁻¹
  have hz : v.Ratio z := ((Analytic.two.neg.ratio.mul hx).mul ((d.closed hx).inv hn))
  have he : z*D x = -2*x := by unfold z; rw [mul_assoc,inv_mul_cancel₀ hn,mul_one]
  apply d.no_one hz
  have hd := congrArg D he
  rw [d.prod z (D x),d.prod (-2) x,d.neg_two] at hd
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  linear_combination (D x)*hd - D (D x)*he - h

theorem Clock.affine {D : K → K} (d : v.Clock D) (hx : v.Ratio x) (h : D (D x) = 0) : D x = 0 := by
  by_contra hn
  apply d.no_one (hx.mul ((d.closed hx).inv hn))
  have hd := congrArg D (show x*(D x)⁻¹*D x = x by
    rw [mul_assoc,inv_mul_cancel₀ hn,mul_one])
  rw [d.prod,h,mul_zero,add_zero] at hd
  exact mul_right_cancel₀ hn (hd.trans (one_mul _).symm)

theorem Ratio.solve (hx : v.Ratio x) (hm : v.Analytic M) (h₀ : v.dot M = 0)
    (h : 3*(v.dot (v.dot x + M))^2 -
      2*(v.dot x + M)*v.dot (v.dot (v.dot x + M)) = 0) :
    ∃ c : ℝ, x = v.num c := by
  have he := v.dot_clock.wronskian (hx.dot.add hm.ratio) h
  rw [map_add,h₀,add_zero] at he
  exact hx.constant (v.dot_clock.affine hx he)

end QS.Meridian.High.Point.View
