module

public import QS.Proofs.MixedArcPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! At a pole of w in regular time, y is bounded and x has half the pole order of w. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Pole

variable {v : Place K} {c : Profile} {w iw m f x y : K} (p : Pole v c w iw m f x y)

include p

theorem energy_y {r : ℚ} (hy : v.Exact y r) (hr : r < -v.θ) (hr' : 2*r < -1) :
    v.Exact (fE w x y) (2*r) := by
  have hy2 : v.Exact (y^2) (2*r) := by simpa using hy.pow 2
  apply hy2.of_diff
  rw [p.energy, show x^2+y^2+w/4-y^2 = x^2+w/4 by ring]
  exact ((p.hx.bound.pow 2).small (by push_cast; linarith)).add
    ((p.hw.bound.div (v.num 4)).small (by linarith))

theorem regular_y_lower (ht : 0 < v.θ) : v.Bound y (min (-v.θ) (-1/2)) := by
  rcases v.cases_bound y (min (-v.θ) (-1/2)) with hy|⟨r,hy,h⟩
  · exact hy
  obtain ⟨hr, hr'⟩ := lt_min_iff.mp h
  have he := p.energy_y hy hr (by linarith)
  have hm := p.m_exact (he.deriv p.memE (by linarith))
  have hdm := hm.deriv p.mm (by linarith)
  have := hdm.le (p.dm_bound hy.bound (min_le_left 0 (r+1)) (min_le_right _ _))
  exact False.elim ((not_lt_of_ge this) (lt_min (by linarith) (by linarith)))

theorem regular_m (ht : 0 < v.θ) : v.Bound m 0 := by
  have h : v.Bound (v.D m) (-v.θ) := p.dm_bound (p.regular_y_lower ht) (by linarith)
    (by rcases min_choice (-v.θ) (-1/2) with h|h <;> rw [h] <;> linarith)
  simpa using h.primitive p.mm le_rfl

theorem regular_energy (ht : 0 < v.θ) : v.Small (fE w x y) (-1) := by
  have hd : v.Small (v.D (fE w x y)) (-1-v.θ) :=
    (p.dE_bound (p.regular_m ht)).small (by linarith)
  simpa only [sub_add_cancel] using hd.primitive p.memE (by linarith)

theorem regular_norm (ht : 0 < v.θ) : v.Exact (fG x y) (-1) := by
  have h : v.Exact (-(w/4)) (-1) := by simpa using (p.hw.div (v.num 4)).neg
  apply h.of_diff
  rw [sub_neg_eq_add]
  simpa only [fE, map_inv₀, map_ofNat, div_eq_mul_inv] using p.regular_energy ht

/-- The spin formula covers both large-angle branches and all orders at the boundary. -/
theorem regular_spin (ht : 0 < v.θ) {r : ℚ} (hy : v.Exact y r) (hr : r < 0) :
    v.Exact (fS v.D w x y) (r-1) := by
  have h : v.Exact (x * fS v.D w x y) (-1 + (r - v.θ)) := by
    rw [p.spin]
    refine (((p.regular_norm ht).mul (hy.deriv p.my hr.ne)).add ?_).add ?_
    · exact ((((v.num 2).bound.mul p.hx.bound).mulS
        (p.regular_energy ht)).mul hy.bound).mono (by linarith)
    · exact (((((p.he.bound.mul p.hw.bound).mul (p.regular_m ht)).mul
        hy.bound).div (v.num 4))).small (by linarith)
  convert h.of_mul p.hx using 1
  ring

theorem regular_phi (ht : 0 < v.θ) {r : ℚ} (hy : v.Bound y r) (hr : r ≤ 0) :
    v.Bound (fφ c w iw m x y) (r-1) := by
  have hm := p.regular_m ht
  have h0 : v.Bound (algebraMap ℝ K (c.higher 2 2 / 2) +
      algebraMap ℝ K (3 * c.higher 1 3) * m * algebraMap ℝ K 2⁻¹ +
      algebraMap ℝ K (3 * c.higher 0 4) * m ^ 2) 0 :=
    ((v.real _).add ((((v.real _).mul hm).mul (v.real _)).mono (by norm_num))).add
      (((v.real _).mul (hm.pow 2)).mono (by norm_num))
  unfold fφ
  refine (((p.hw.bound.mul h0).mono (by linarith)).add
    (((v.real _).mul p.hiw.bound).mono (by linarith))).add ?_
  suffices h : v.Bound (2*w*y + w * algebraMap ℝ K (2*c.I+c.P/2-1/2) -
      algebraMap ℝ K (c.I^2) + fG x y) (r-1) from
    (((p.he.bound.mul h).mul (v.real _)).mono (by linarith))
  exact ((((((v.num 2).bound.mul p.hw.bound).mul hy).mono (by linarith)).add
    ((p.hw.bound.mul (v.real _)).mono (by linarith))).sub
    ((v.real _).mono (by linarith))).add ((p.regular_norm ht).bound.mono (by linarith))

theorem regular_y (ht : 0 < v.θ) : v.Bound y 0 := by
  rcases v.cases_bound y 0 with hy|⟨r,hy,hr⟩
  · exact hy
  have ha : v.Exact (fa v.D c w m x y) (r-1-v.θ) := by
    refine ((p.regular_spin ht hy hr).deriv p.memS (by linarith)).add ?_
    have h : v.Small (w*m*y-x) (r-1-v.θ) :=
      (((p.hw.bound.mul (p.regular_m ht)).mul hy.bound).small (by linarith)).sub
        (p.hx.bound.small (by linarith))
    exact ((v.real _).mulS h).mono (by linarith)
  have hd := ha.deriv p.memA (by linarith)
  rw [p.arc.da] at hd
  have := hd.le (p.regular_phi ht hy.bound hr.le)
  linarith

theorem regular_half (ht : 0 < v.θ) : v.θ = 1/2 := by
  have h : v.Exact (x^2) (-1) := by
    refine (p.regular_norm ht).of_diff ?_
    rw [fG, show x^2 - (x^2+y^2) = -(y^2) by ring]
    exact ((p.regular_y ht).pow 2).neg.small (by norm_num)
  have := h.eq (p.hx.pow 2)
  push_cast at this
  linarith

end Pole

end
end QS.RankMixed.MixedArc
