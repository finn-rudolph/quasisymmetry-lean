module

public import QS.Proofs.MixedArcRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Simple and higher time poles. The shear cancellation leaves only a quadratic balance. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Pole

variable {v : Place K} {c : Profile} {w iw m f x y : K} (p : Pole v c w iw m f x y)

include p

theorem da_bound (ht : v.θ ≤ 0) {q : ℚ} (hy : v.Bound y q) (hq : q < 0) :
    v.Bound (fφ c w iw m x y) (q - 1 - 2*v.θ) := by
  have hx := p.hx.bound
  have dx := hx.deriv p.mx
  have dy := hy.deriv p.my
  have d2x := dx.deriv (v.power.closed _ p.mx)
  have d2y := dy.deriv (v.power.closed _ p.my)
  have ha : v.Bound (fa v.D c w m x y) (q-1-v.θ) := by
    rw [p.shear]
    have h : v.Bound (x*v.D (v.D y) - y*v.D (v.D x)) (q-1-v.θ) :=
      ((hx.mul d2y).mono (by linarith)).sub ((hy.mul d2x).mono (by linarith))
    refine ((((h.sub ?_).add ?_).sub ?_).add ?_).sub ?_
    · exact (((((v.num 2).bound.mul hx).mul dx).mul hy).mono (by linarith))
    · exact ((((v.num 2).bound.mul (hx.pow 2)).mul dy).mono (by push_cast; linarith))
    · exact (((p.hw.bound.mul hx).mul hy).mono (by linarith))
    · exact ((p.hw.bound.mul dy).div (v.num 4)).mono (by linarith)
    · exact ((((v.num 3).bound.mul p.he.bound).mul hx).div (v.num 2)).mono (by linarith)
  rw [← p.arc.da]
  exact (ha.deriv p.memA).mono (by linarith)

/-- The terms of the last equation which can compete at a higher pole. -/
theorem balance (ht : v.θ < 0) {q r k : ℚ} (hy : v.Bound y q) (hq : q < 0)
    (hm : v.Bound m r) (hk : k ≤ q-1) (hr : k < r-1) :
    v.Small (w * (algebraMap ℝ K (3 * c.higher 0 4) * m ^ 2) +
      algebraMap ℝ K c.e * (2*w*y + y^2)/4) k := by
  have h1 : v.Small (fφ c w iw m x y) k :=
    (p.da_bound ht.le hy hq).small (by linarith)
  have h2 : v.Small (w * (algebraMap ℝ K (c.higher 2 2 / 2) +
      algebraMap ℝ K (3 * c.higher 1 3) * m * algebraMap ℝ K 2⁻¹) +
      algebraMap ℝ K (3 * c.higher 0 4) * iw) k := by
    apply Place.Small.add
    · rw [mul_add]
      exact ((p.hw.bound.mul (v.real _)).small (by linarith)).add
        ((p.hw.bound.mul (((v.real _).mul hm).mul (v.real _))).small (by linarith))
    · exact (p.hv.bound.mul p.hiw.bound).small (by linarith)
  have h3 : v.Small (algebraMap ℝ K c.e *
      (w * algebraMap ℝ K (2*c.I + c.P/2 - 1/2) - algebraMap ℝ K (c.I^2) + x^2) / 4) k := by
    have hb : v.Bound (w * algebraMap ℝ K (2*c.I + c.P/2 - 1/2) -
        algebraMap ℝ K (c.I^2) + x^2) (-1) :=
      (((p.hw.bound.mul (v.real _)).mono (by norm_num)).sub
        ((v.real _).mono (by norm_num))).add ((p.hx.bound.pow 2).mono (by push_cast; linarith))
    exact ((p.he.bound.mul hb).div (v.num 4)).small (by linarith)
  convert h1.sub (h2.add h3) using 1
  simp only [fφ, fG, map_inv₀, map_ofNat]
  ring

theorem e4 : v.Exact (algebraMap ℝ K c.e / 4) 0 := by simpa using p.he.div (v.num 4)

theorem sq_y (ht : v.θ ≤ 0) {q : ℚ} (he : v.Exact (fE w x y) q) (hq : q < -1) :
    v.Exact y (q/2) := by
  have h : v.Exact (y^2) q := by
    apply he.of_diff
    rw [p.energy, show y^2 - (x^2+y^2+w/4) = -(x^2+w/4) by ring]
    exact (((p.hx.bound.pow 2).small (by push_cast; linarith)).add
      ((p.hw.bound.div (v.num 4)).small (by linarith))).neg
  have hy := v.exact_ord (show y ≠ 0 from fun h0 => h.ne (by rw [h0]; norm_num))
  have := h.eq (hy.pow 2)
  push_cast at this
  exact ⟨hy.ne, by linarith⟩

theorem slow_small (ht : v.θ ≤ 0) (hy : v.Small y (-1)) : False := by
  have hd := p.dm_exact hy
  rcases ht.eq_or_lt with ht|ht
  · exact v.no_residue p.mm (by simpa [ht] using hd)
  have hm : v.Exact m v.θ := by simpa using hd.primitive p.mm (by linarith)
  have he := (p.dE_exact hm).primitive p.memE (by linarith)
  have h := p.sq_y ht.le he (by linarith)
  have hl := h.lt hy
  have hb := p.balance ht h.bound (by linarith) hm.bound le_rfl (by linarith)
  have htop := p.e4.mul (((v.num 2).mul p.hw).mul h)
  have hm2 := p.hw.bound.mul (p.hv.bound.mul (hm.bound.pow 2))
  have hy2 := p.e4.bound.mul (h.bound.pow 2)
  rw [show 0+(0 + -1 + (v.θ-1+v.θ)/2) = (v.θ-1+v.θ)/2-1 by ring] at htop
  apply htop.absurd
  convert hb.sub ((hm2.small (q := (v.θ-1+v.θ)/2-1) (by push_cast; linarith)).add
    (hy2.small (by push_cast; linarith))) using 1
  ring

theorem slow_large (ht : v.θ ≤ 0) {q : ℚ} (hy : v.Exact y q) (hq : q < -1) : False := by
  have he := p.energy_y hy (by linarith) (by linarith)
  have hm := p.m_exact (he.deriv p.memE (by linarith))
  have hm' : v.Exact (v.D m) (q+1) := by
    rw [p.arc.dm, add_comm]
    have h : v.Exact (2*y*iw) (q+1) := by simpa using ((v.num 2).mul hy).mul p.hiw
    exact h.add (v.one.bound.small (by linarith))
  have hθ := hm.eq (hm'.primitive p.mm (by linarith))
  have ht' : v.θ < 0 := by linarith
  have htop := p.hw.mul (p.hv.mul (hm.pow 2))
  have hb := p.balance ht' hy.bound (by linarith) hm.bound
    (k := -1+(0+↑(2:ℕ)*(2*q-v.θ+1))) (by push_cast; linarith) (by push_cast; linarith)
  apply htop.absurd
  have hsum := ((((v.num 2).bound.mul p.hw.bound).mul hy.bound).mono
    (q := 2*q) (by linarith)).add ((hy.bound.pow 2).mono (by push_cast; linarith))
  simpa only [add_sub_cancel_right] using
    hb.sub (((p.he.bound.mul hsum).div (v.num 4)).small (by push_cast; linarith))

theorem slow_equal (ht : v.θ ≤ 0) (hy : v.Exact y (-1)) :
    v.θ = -1/2 ∧ v.Exact m (-1/2) := by
  have he := p.energy_y hy (by linarith) (by norm_num)
  have hm := p.m_exact (he.deriv p.memE (by norm_num))
  have hd := p.dm_bound hy.bound le_rfl (by norm_num)
  have hle := hm.le (hd.primitive p.mm (by linarith))
  suffices h : v.θ = -1/2 by
    exact ⟨h, by convert hm using 1; linarith⟩
  by_contra hne
  have ht' : v.θ < -1/2 := lt_of_le_of_ne (by linarith) hne
  have hdm : v.Small (v.D m) 0 := (hm.bound.deriv p.mm).small (by linarith)
  have hlin : v.Small (w + 2*y) (-1) := by
    convert p.hw.bound.mulS hdm using 1
    · rw [p.arc.dm]
      linear_combination -2*y * p.arc.inv
    · norm_num
  have htop : v.Exact (2*w*y+y^2) (-2) := by
    have h : v.Exact (-(3*y^2)) (-2) := by
      convert ((v.num 3).mul (hy.pow 2)).neg using 1
      norm_num
    apply h.of_diff
    convert (hlin.mul ((v.num 2).bound.mul hy.bound)) using 1
    · ring
    · norm_num
  have hb := p.balance (by linarith) hy.bound (by norm_num) hm.bound (k := -2)
    (by norm_num) (by linarith)
  have hlead : v.Exact (algebraMap ℝ K c.e * (2*w*y+y^2)/4) (-2) := by
    simpa using (p.he.mul htop).div (v.num 4)
  apply hlead.absurd
  simpa only [add_sub_cancel_left] using
    hb.sub ((p.hw.bound.mul (p.hv.bound.mul (hm.bound.pow 2))).small (by push_cast; linarith))

theorem slow (ht : v.θ ≤ 0) : v.θ = -1/2 ∧ v.Exact y (-1) ∧ v.Exact m (-1/2) := by
  rcases v.cases_small y (-1) with h|⟨q,hy,hq⟩
  · exact (p.slow_small ht h).elim
  rcases hq.eq_or_lt with rfl|h
  · exact ⟨(p.slow_equal ht hy).1, hy, (p.slow_equal ht hy).2⟩
  · exact (p.slow_large ht hy h).elim

end Pole

end
end QS.RankMixed.MixedArc
