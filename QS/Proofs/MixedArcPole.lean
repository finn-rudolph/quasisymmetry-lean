module

public import QS.Proofs.RankMixedFormal
public import QS.Lib.MixedArcOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A pole of `w` normalized to order `-1`. In particular the logarithmic derivative
`x` has order `-θ`. The sign of `θ` distinguishes the three cases of the pole comparison. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

/-- The hypotheses used locally. Only positivity of the quartic coefficient is needed. -/
structure Pole (v : Place K) (c : Profile) (w iw m f x y : K) : Prop where
  arc : IsMovingArc v.D c w iw m f x y
  e : c.e ≠ 0
  pos : 0 < c.higher 0 4
  hw : v.Exact w (-1)
  mw : w ∈ v.L
  mm : m ∈ v.L
  mf : f ∈ v.L
  mx : x ∈ v.L
  my : y ∈ v.L

namespace Pole

variable {v : Place K} {c : Profile} {w iw m f x y : K} (p : Pole v c w iw m f x y)

include p

theorem inv : iw = w⁻¹ := eq_inv_of_mul_eq_one_right p.arc.inv

theorem hiw : v.Exact iw 1 := by
  rw [p.inv]
  simpa using p.hw.inv

theorem hx : v.Exact x (-v.θ) := by
  have h := p.hw.deriv p.mw (by norm_num)
  rw [p.arc.dw] at h
  convert h.of_mul ((v.num 2).mul p.hw) using 1
  ring

theorem he : v.Exact (algebraMap ℝ K c.e) 0 := v.real_ne p.e

theorem hv : v.Exact (algebraMap ℝ K (3 * c.higher 0 4)) 0 :=
  v.real_ne (mul_ne_zero (by norm_num) p.pos.ne')

theorem memE : fE w x y ∈ v.L :=
  add_mem (add_mem (pow_mem p.mx 2) (pow_mem p.my 2))
    (mul_mem p.mw (v.L.algebraMap_mem _))

theorem memS : fS v.D w x y ∈ v.L := by
  have hm := v.power.closed
  exact add_mem (sub_mem (mul_mem p.mx (hm _ p.my)) (mul_mem p.my (hm _ p.mx)))
    (mul_mem (add_mem p.memE (add_mem (pow_mem p.mx 2) (pow_mem p.my 2))) p.my)

theorem memA : fa v.D c w m x y ∈ v.L :=
  add_mem (v.power.closed _ p.memS)
    (mul_mem (v.L.algebraMap_mem _) (sub_mem (mul_mem (mul_mem p.mw p.mm) p.my) p.mx))

theorem dE : v.D (fE w x y) = -(algebraMap ℝ K c.e * w * m) / 2 := by
  have h := p.arc.q
  simp only [fQ, map_mul, map_ofNat] at h
  linear_combination h / 4

theorem dE_bound {r : ℚ} (hm : v.Bound m r) : v.Bound (v.D (fE w x y)) (r-1) := by
  rw [p.dE]
  exact (((p.he.bound.mul p.hw.bound).mul hm).neg.div (v.num 2)).mono (by linarith)

theorem dE_exact {r : ℚ} (hm : v.Exact m r) : v.Exact (v.D (fE w x y)) (r-1) := by
  rw [p.dE]
  convert (((p.he.mul p.hw).mul hm).neg.div (v.num 2)) using 1
  ring

theorem m_exact {r : ℚ} (h : v.Exact (v.D (fE w x y)) r) : v.Exact m (r+1) := by
  have hm : m ≠ 0 := by
    intro hm
    apply h.ne
    rw [p.dE, hm]
    ring
  have hm' := v.exact_ord hm
  have := h.eq (p.dE_exact hm')
  exact ⟨hm, by linarith⟩

theorem dm_one (hy : v.Small y (-1)) : v.Small (v.D m - 1) 0 := by
  rw [p.arc.dm, add_sub_cancel_left]
  exact (((v.num 2).bound.mulS hy).mul p.hiw.bound).mono (by norm_num)

theorem dm_exact (hy : v.Small y (-1)) : v.Exact (v.D m) 0 :=
  v.one.of_diff (p.dm_one hy)

theorem dm_bound {r : ℚ} (hy : v.Bound y r) {q : ℚ} (hq : q ≤ 0) (hr : q ≤ r+1) :
    v.Bound (v.D m) q := by
  rw [p.arc.dm]
  exact (v.one.bound.mono hq).add
    ((((v.num 2).bound.mul hy).mul p.hiw.bound).mono (by linarith))

theorem energy : fE w x y = x^2 + y^2 + w / 4 := by
  simp only [fE, fG, map_inv₀, map_ofNat, div_eq_mul_inv]

theorem m_reduced (hy : v.Bound y 0) (ht : v.θ = 1/2) (hm : v.Bound m 0) :
    v.Exact m 0 := by
  rcases hm.cases with hm|hm
  · have hd := p.dm_exact (hy.small (by norm_num))
    have hm0 : m ≠ 0 := fun h => hd.ne (by rw [h, v.hd.zero])
    have hm' := v.exact_ord hm0
    have h := hd.eq (hm'.deriv p.mm (hm'.lt hm).ne')
    have he := p.dE_exact hm'
    rw [show v.ord m - 1 = -v.θ by linarith] at he
    exact (v.no_residue p.memE he).elim
  · exact hm

/-- Multiplication by `x` eliminates the radial derivative without dividing by `G`. -/
theorem spin :
    x * fS v.D w x y =
      fG x y * v.D y + 2*x*fE w x y*y + algebraMap ℝ K c.e*w*m*y/4 := by
  have h := p.dE
  simp only [p.energy, v.hd.add, v.hd.sq, v.hd.div_ofNat, p.arc.dw] at h
  simp only [fS, p.energy, fG]
  linear_combination -y/2 * h

/-- The large term from differentiating `2y³` cancels the shear in `a`. -/
theorem shear :
    fa v.D c w m x y =
      x * v.D (v.D y) - y * v.D (v.D x) - 2*x*v.D x*y +
        2*x^2*v.D y - w*x*y + w*v.D y/4 - 3*algebraMap ℝ K c.e*x/2 := by
  have h := p.dE
  simp only [p.energy, v.hd.add, v.hd.sq, v.hd.div_ofNat, p.arc.dw] at h
  simp only [fa, fS, p.energy, fG, v.hd.add, v.hd.sub, v.hd.mul, v.hd.sq,
    v.hd.div_ofNat, p.arc.dw, map_div₀, map_mul, map_ofNat]
  linear_combination 3*y * h

/-- Leading action of `D`, expressed using the logarithmic derivative of `w`.
Also applies to a coefficient which happens to vanish at the nominal order. -/
theorem lead {z : K} {r : ℚ} (hz : v.Bound z r) (hzL : z ∈ v.L) :
    v.Small (v.D z + 2 * (r : K) * x * z) (r - v.θ) := by
  have hw : v.Small (v.D w - (v.ord w : K)*v.u*w) (-1 - v.θ) :=
    (Place.Bound.small (v := v) (v.power.rule w p.mw p.hw.ne)
      (by rw [p.hw.ord_eq]; linarith [v.power.sigma_pos]))
  rw [p.hw.ord_eq, Rat.cast_neg, Rat.cast_one, p.arc.dw,
    show 2*w*x - -1*v.u*w = w*(2*x+v.u) by ring] at hw
  have hu : v.Small (2*x+v.u) (-v.θ) := (hw.cancel p.hw).mono (by linarith)
  rcases hz.cases with hz|hz
  · refine (hz.deriv hzL).add ?_
    exact ((((v.num 2).bound.mul (v.rat r)).mul p.hx.bound).mulS hz).mono (by linarith)
  · have h := Place.Bound.small (v := v) (v.power.rule z hzL hz.ne)
      (q := r - v.θ) (by rw [hz.ord_eq]; linarith [v.power.sigma_pos])
    rw [hz.ord_eq] at h
    rw [show v.D z + 2 * (r : K) * x * z =
      (v.D z - (r : K)*v.u*z) + (2*x+v.u)*((r : K)*z) by ring]
    exact h.add ((hu.mul ((v.rat _).mul hz.bound)).mono (by linarith))

end Pole

end
end QS.RankMixed.MixedArc
