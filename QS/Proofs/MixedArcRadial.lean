module

public import QS.Proofs.MixedArcAngularInfinity
import QS.Proofs.MixedArcSlowBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The remaining radial identities cannot hold in a one-variable algebraic
function field. The test is at a pole of w, with d w = 2w. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

structure RadialPole (v : Place K) (w G μ C e : K) : Prop where
  hw : v.Exact w (-1)
  ht : v.θ = 0
  mw : w ∈ v.L
  mg : G ∈ v.L
  mm : μ ∈ v.L
  he : v.Exact e 0
  hm : μ ≠ 0
  dw : v.D w = 2*w
  dμ : v.D μ = C*μ
  dg : v.D G = -(w*(1+e*μ))/2
  solve : μ⁻¹ = v.D G/2+C*G

namespace RadialPole

variable {v : Place K} {w G μ C e : K} (p : RadialPole v w G μ C e)

include p

theorem small_mu : v.Small μ 0 := by
  have hh : v.D (μ^2*G) = 2*μ := by
    rw [v.hd.mul, v.hd.sq, p.dμ]
    have h : μ*(v.D G/2+C*G) = 1 := by rw [← p.solve]; exact mul_inv_cancel₀ p.hm
    linear_combination 2*μ*h
  have hm := v.exact_ord p.hm
  rcases lt_or_ge 0 (v.ord μ) with h | h
  · exact Or.inr h
  have hL := mul_mem (pow_mem p.mm 2) p.mg
  have hd := (v.num 2).mul hm
  rw [← hh, zero_add] at hd
  rcases h.eq_or_lt with h|h
  · rw [show v.ord μ = -v.θ by linarith [p.ht]] at hd
    exact (v.no_residue hL hd).elim
  have h1 := hd.primitive hL (by linarith [p.ht])
  have h2 := h1.of_mul (hm.pow 2)
  have h3 := ((p.he.mul hm).add (v.one.bound.small (by linarith)))
  rw [add_comm] at h3
  have h4 := (p.hw.mul h3).neg.div (v.num 2)
  rw [← p.dg] at h4
  have h5 := h4.eq (h2.deriv p.mg (by push_cast; linarith [p.ht]))
  push_cast at h5
  exfalso
  linarith [p.ht]

theorem small_g : v.Small (G+w/4) (-1) := by
  have hd : v.Small (v.D (G+w/4)) (-1) := by
    rw [v.hd.add, v.hd.div_ofNat, p.dw, p.dg]
    convert ((p.hw.bound.mulS (p.small_mu.scale p.he.bound)).neg.div
      (v.num 2)).mono (q := -1) (by norm_num) using 1
    ring
  have hL : G+w/4 ∈ v.L := add_mem p.mg (div_mem p.mw (ofNat_mem _ 4))
  simpa only [p.ht, add_zero] using hd.primitive hL (by rw [p.ht]; norm_num)

theorem leading_c : v.Small (C + 2*(v.ord μ : K)) 0 := by
  have hu : v.Small (2+v.u) 0 := by
    have h := Place.Bound.small (v := v) (v.power.rule w p.mw p.hw.ne)
      (q := -1) (by rw [p.ht,p.hw.ord_eq]; linarith [v.power.sigma_pos])
    rw [p.dw, p.hw.ord_eq, Rat.cast_neg, Rat.cast_one,
      show 2*w - -1*v.u*w = w*(2+v.u) by ring] at h
    exact (h.cancel p.hw).mono (by norm_num)
  have h := Place.Bound.small (v := v) (v.power.rule μ p.mm p.hm)
    (q := v.ord μ) (by rw [p.ht]; linarith [v.power.sigma_pos])
  rw [p.dμ, show C*μ - (v.ord μ:K)*v.u*μ = μ*(C-(v.ord μ:K)*v.u) by ring] at h
  convert ((h.cancel (v.exact_ord p.hm)).mono (q := 0) (by linarith)).add
    (hu.times (v.rat (v.ord μ))) using 1
  ring

theorem c_bound : v.Bound C 0 := by
  simpa only [add_sub_cancel_right] using
    p.leading_c.bound.sub ((v.num 2).bound.times (v.rat (v.ord μ)))

theorem inv_lead : v.Small (μ⁻¹+(C+1)*w/4) (-1) := by
  rw [p.solve, p.dg]
  have h1 := (p.c_bound.mulS p.small_g).mono (q := -1) (by norm_num)
  have h2 := ((p.hw.bound.mulS (p.small_mu.scale p.he.bound)).div (v.num 4)).mono
    (q := -1) (by norm_num)
  convert h1.sub h2 using 1
  ring

theorem q_lead :
    v.Small ((-w/2 + e*w*μ/2 - (2*G+w/4)*C + 2*C*μ⁻¹) +
      w*(1/2+C/4+C^2/2)) (-1) := by
  have h0 := (((p.he.bound.mul p.hw.bound).mulS p.small_mu).div (v.num 2)).mono
    (q := -1) (by norm_num)
  have h2 := (v.num 2).bound.times p.c_bound
  have h1 := (h2.mulS (p.inv_lead.sub p.small_g)).mono (q := -1) (by norm_num)
  convert h0.add h1 using 1
  ring

theorem q_pole :
    v.Exact (-w/2 + e*w*μ/2 - (2*G+w/4)*C + 2*C*μ⁻¹) (-1) := by
  let r := v.ord μ
  have hn : (1/2 - r/2 + 2*r^2 : ℚ) ≠ 0 := by
    apply ne_of_gt
    nlinarith [sq_nonneg (4*r-1)]
  have hrat : v.Exact (1/2 - (r:K)/2 + 2*(r:K)^2) 0 := by
    have h := v.real_ne (c := ((1/2 - r/2 + 2*r^2 : ℚ) : ℝ))
      (Rat.cast_ne_zero.mpr hn)
    rw [map_ratCast] at h
    push_cast at h
    exact h
  have h := (p.hw.mul hrat).neg
  rw [add_zero] at h
  apply h.of_diff
  have h2 : v.Bound (1/4 + C/2-(r:K)) 0 :=
    (((v.one.bound.div (v.num 4)).mono (by norm_num)).add
      ((p.c_bound.div (v.num 2)).mono (by norm_num))).sub (v.rat _)
  convert p.q_lead.sub ((p.hw.bound.mulS
    (p.leading_c.times h2)).mono (by norm_num)) using 1
  unfold r
  ring

end RadialPole

end
end QS.RankMixed.MixedArc
