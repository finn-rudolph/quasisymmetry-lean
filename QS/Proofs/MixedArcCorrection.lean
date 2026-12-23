module

public import QS.Proofs.MixedArcRegular
public import QS.Lib.MixedArcSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The first correction in regular time. We use t = 1/x. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Pole

variable {v : Place K} {c : Profile} {w iw m f x y : K} (p : Pole v c w iw m f x y)

include p

theorem reg_x (ht : v.θ = 1/2) : v.Exact x (-1/2) := by
  convert p.hx using 1
  linarith

theorem reg_t (ht : v.θ = 1/2) : v.Exact x⁻¹ (1/2) := by
  convert (p.reg_x ht).inv using 1
  norm_num

theorem reg_c (ht : v.θ = 1/2) : v.Exact (algebraMap ℝ K c.e * m) 0 := by
  have hp : 0 < v.θ := by linarith
  simpa using p.he.mul (p.m_reduced (p.regular_y hp) ht (p.regular_m hp))

theorem reg_E (ht : v.θ = 1/2) : v.Bound (fE w x y) (-1/2) := by
  have hd := p.dE_bound (p.regular_m (by linarith))
  exact (hd.primitive p.memE (by linarith)).mono (by linarith)

theorem reg_rough (ht : v.θ = 1/2) : v.Bound (w+4*x^2) (-1/2) := by
  have h := (p.reg_E ht).sub (((p.regular_y (by linarith)).pow 2).mono (by norm_num))
  rw [p.energy] at h
  convert (v.num 4).bound.mul h using 1
  · ring
  · norm_num

theorem reg_E_next (ht : v.θ = 1/2) :
    v.Small (fE w x y - 2 * (algebraMap ℝ K c.e * m)*x) (-1/2) := by
  have h := p.lead (p.reg_E ht) p.memE
  rw [p.dE, ht] at h
  push_cast at h
  have h' := (((p.reg_c ht).bound.mul (p.reg_rough ht)).div (v.num 2)).small
    (q := -1/2-1/2) (by norm_num)
  have h'' : v.Small (x*(fE w x y - 2 * (algebraMap ℝ K c.e * m)*x)) (-1/2-1/2) := by
    convert (h.add h').neg using 1
    ring
  exact (h''.cancel (p.reg_x ht)).mono (by norm_num)

theorem reg_w (ht : v.θ = 1/2) :
    v.Second x⁻¹ 2 w (-4) (8 * algebraMap ℝ K c.e * m) := by
  have hc : v.Bound (8 * algebraMap ℝ K c.e * m) 0 :=
    (((v.num 8).bound.mul p.he.bound).mul (p.regular_m (by linarith))).mono (by norm_num)
  refine ⟨p.reg_t ht, (v.num 4).neg.bound, hc, ?_⟩
  have h := (p.reg_E_next ht).sub (((p.regular_y (by linarith)).pow 2).small (by norm_num))
  rw [p.energy] at h
  have hx := p.hx.ne
  convert (((v.num 4).bound.mulS h).mul ((p.reg_t ht).bound.pow 2)).mono
    (q := 1/2) (by norm_num) using 1
  norm_num
  field_simp
  ring

theorem reg_iw (ht : v.θ = 1/2) :
    v.Second x⁻¹ (-2) iw (-1/4) (-(algebraMap ℝ K c.e * m)/2) := by
  have hc := p.reg_c ht
  have h1 : v.Bound ((1:K)/4) 0 := (v.one.bound.div (v.num 4)).mono (by norm_num)
  have h2 : v.Bound (algebraMap ℝ K c.e * m/2) 0 :=
    (hc.bound.div (v.num 2)).mono (by norm_num)
  refine ⟨p.reg_t ht, (v.one.neg.bound.div (v.num 4)).mono (by norm_num),
    (hc.neg.bound.div (v.num 2)).mono (by norm_num), ?_⟩
  have ht' := p.reg_t ht
  have h3 := (p.reg_w ht).err.mul (h1.add ((h2.mul ht'.bound).mono (by norm_num)))
  have h4 := ((v.num 4).bound.mul ((hc.bound.mul ht'.bound).pow 2)).small
    (q := 1/2+0) (by norm_num)
  have hw : v.Exact (w*(x⁻¹)^2) 0 := by
    convert p.hw.mul (ht'.pow 2) using 1
    norm_num
  have hx := p.hx.ne
  have hw' := p.hw.ne
  have h5 : v.Small (w*(x⁻¹)^2 * (iw*x⁻¹^(-2:ℤ) -
      (-1/4 + -(algebraMap ℝ K c.e*m)/2*x⁻¹))) (1/2+0) := by
    convert h3.add h4 using 1
    rw [p.inv]
    norm_num
    field_simp
    ring
  exact (h5.cancel hw).mono (by norm_num)

theorem reg_dx (ht : v.θ = 1/2) :
    v.Second x⁻¹ 2 (v.D x) 1 (-(algebraMap ℝ K c.e * m)) := by
  have ht' := p.reg_t ht
  have hc := p.reg_c ht
  refine ⟨ht', v.one.bound, hc.neg.bound, ?_⟩
  have h1 := (p.reg_w ht).err.neg.div (v.num 4)
  have h2 := ((((hc.bound.mul ht'.bound).mulS (p.reg_w ht).first.err).div
    (v.num 4)).mono (q := 1/2-0) (by norm_num))
  have hy := p.regular_y (by linarith)
  have h3 := ((hy.mul (hy.deriv p.my)).mul (ht'.bound.pow 3)).small
    (q := 1/2-0) (by push_cast; linarith)
  have h := p.dE
  simp only [p.energy, v.hd.add, v.hd.sq, v.hd.div_ofNat, p.arc.dw] at h
  have hx := p.hx.ne
  convert ((h1.sub h2).sub h3).mono (q := 1/2) (by norm_num) using 1
  norm_num
  linear_combination (norm := (field_simp; ring)) (1/(2*x^3))*h

theorem reg_dt (ht : v.θ = 1/2) :
    v.Small (v.D (x⁻¹) + 1 - (algebraMap ℝ K c.e * m)*x⁻¹) (1/2) := by
  rw [v.hd.inv p.hx.ne]
  convert (p.reg_dx ht).err.neg using 1
  norm_num
  ring

end Pole

/-- Differentiating two-term expansions with t' = -1 + A t + o(t).
The second coefficient need only be bounded and in the differential field. -/
theorem next_jet {v : Place K} {t A z b d : K} (ht : v.θ = 1/2)
    (htL : t ∈ v.L) (hA : v.Bound A 0)
    (hdt : v.Small (v.D t + 1 - A*t) (1/2)) {n : ℕ}
    (h : v.Second t (↑(n+1 : ℕ)) z b d) (hz : z ∈ v.L)
    (hb : b ∈ v.L) (hb' : v.D b = 0) (hd : d ∈ v.L) :
    v.Second t (↑(n+2 : ℕ)) (v.D z) (((n:K)+1)*b)
      ((n:K)*d-((n:K)+1)*A*b) := by
  have hn : v.Bound (n:K) 0 := by simpa using v.real (n:ℝ)
  have hn1 := hn.add v.one.bound
  refine ⟨h.ht, (hn1.mul h.hb).mono (by norm_num),
    ((hn.mul h.hc).mono (by norm_num)).sub
      (((hn1.mul hA).mul h.hb).mono (by norm_num)), ?_⟩
  have ht' : v.Bound (v.D t) 0 := (h.ht.bound.deriv htL).mono (by linarith)
  have ht2 := h.ht.bound.pow 2
  have hh := h.err
  rw [zpow_natCast] at hh
  have h1 := ((hh.deriv (sub_mem (mul_mem hz (pow_mem htL _))
    (add_mem hb (mul_mem hd htL)))).mul h.ht.bound).mono (q := 1/2) (by linarith)
  have h2 := ((hn1.mulS hh).mul ht').mono (q := 1/2) (by norm_num)
  have h3 := ((((hn1.mul h.hb).mono (q := 0) (by norm_num)).add
    (((hn.mul h.hc).mul h.ht.bound).mono (by norm_num))).mulS hdt).mono
      (q := 1/2) (by norm_num)
  have h4 := ((((hn.mul h.hc).mul hA).mul ht2)).small (q := 1/2) (by norm_num)
  have h5 := ((h.hc.deriv_unit hd).mul ht2).mono (q := 1/2) (by push_cast; linarith)
  simp only [v.hd.sub, v.hd.mul, v.hd.add, v.hd.pow, hb'] at h1
  rw [zpow_natCast]
  convert (((h1.sub h2).sub h3).sub h4).add h5 using 1
  ring

end
end QS.RankMixed.MixedArc
