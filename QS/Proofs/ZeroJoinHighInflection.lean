module

public import QS.Proofs.ZeroJoinHighConstants
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! If both ratios were constant, k would satisfy `(1+D²) T k = w k + 2 D t²` on the whole
meridian, with smooth coefficients even at the inflections. -/

@[expose] public section

namespace QS.Meridian.High

open Set
open scoped ContDiff
noncomputable section

/-- The two identities used at a maximum of the strength. -/
structure Inflection (j : Join 0) where
  D : E3 → ℝ
  w : E3 → ℝ
  hd : ContDiffOn ℝ ∞ D j.U
  hw : ContDiffOn ℝ ∞ w j.U
  nz : ∀ x ∈ j.S, D x ≠ 0
  slope : ∀ x ∈ j.S, j.f.g x = D x*j.f.k x
  ode : ∀ x ∈ j.S, (1+D x^2)*along j.f.T j.f.k x = w x*j.f.k x + 2*D x*j.f.t x^2

namespace Point.View

variable {b : Point 0} {K : Type} [Field K] (v : b.View K)

def D (c : ℝ) := v.num c * (v.p b.r)⁻¹

theorem D_track (c) : v.Track (v.D c) ((fun _ => c)*b.f.ρ⁻¹) :=
  (Track.num c).mul (v.inverse_track v.rho v.rho_ne (fun _ hx => (b.reg.rho_pos hx).ne'))

theorem Dr (c) : v.D c*v.p b.r = v.num c := by rw [D,mul_assoc,inv_mul_cancel₀ v.rho_ne,mul_one]

theorem TD (c) : v.T (v.D c) = -v.p b.t*v.D c := by
  have he := congrArg v.T (v.Dr c)
  rw [v.prod,v.Tr,v.Tnum] at he
  apply mul_right_cancel₀ v.rho_ne
  linear_combination he

theorem gD {c} (h : v.F = v.num c) : v.p b.g = v.D c*v.p b.k := by
  rw [F,v.H,v.J,div_eq_iff v.k_ne,← v.Dr c] at h
  apply mul_left_cancel₀ v.rho_ne
  linear_combination h

theorem qD {c} (h : v.F = v.num c) : v.p b.q = -(v.D c*v.p b.k)-v.p b.t := by
  linear_combination v.gt - v.gD h

theorem kD {c d} (h₁ : v.F₁ c = v.num d) :
    v.p b.n * v.p b.g +
      (v.T (v.p b.k)-v.p b.t*v.p b.k+2*v.p b.g*v.piTerm) -
      v.D c*(v.T (v.p b.q)+(v.p b.k)^2+(v.p b.q)^2) =
      v.p b.speed*v.num d*v.p b.k := by
  rw [F₁,v.J,div_eq_iff v.k_ne,v.XF,v.Xr,v.Xg,v.Xk,← v.Dr c] at h₁
  apply mul_left_cancel₀ (mul_ne_zero v.ell_ne v.rho_ne)
  linear_combination h₁ - v.num d * v.p b.k * v.inv_e

def W (c d : ℝ) :=
  (1+3*(v.D c)^2)*v.p b.t - 2*v.D c*v.p b.n + v.p b.speed*v.num d -
    2*v.D c*v.piTerm + v.D c*(1+(v.D c)^2)*v.p b.k

theorem k_eq {c d} (h : v.F = v.num c) (h₁ : v.F₁ c = v.num d) :
    (1+(v.D c)^2)*v.T (v.p b.k) = v.W c d*v.p b.k + 2*v.D c*(v.p b.t)^2 := by
  have he := v.kD h₁
  rw [v.gD h,v.qD h,map_sub,map_neg,v.prod,v.TD,v.Tt] at he
  unfold W
  linear_combination he

theorem an_W (c d) : v.Analytic (v.W c d) := by
  have a : v.Analytic (v.D c) := ⟨_,v.D_track c⟩
  have a₂ : v.Analytic ((v.D c)^2) := by rw [sq]; exact a.mul a
  have a₃ : v.Analytic 3 := by
    rw [show (3:K) = 2+1 by norm_num]
    exact Analytic.two.add Analytic.one
  have m := Analytic.two.mul a
  have f := ((Analytic.one.add (a₃.mul a₂)).mul ⟨_,v.radial⟩).sub (m.mul v.an_n)
  exact ((f.add ⟨_,v.speed.mul (Track.num d)⟩).sub (m.mul v.an_piTerm)).add
    ((a.mul (Analytic.one.add a₂)).mul ⟨_,v.curvature⟩)

theorem laws {c d} (hc : c ≠ 0) (h : v.F = v.num c) (h₁ : v.F₁ c = v.num d) :
    Nonempty (Inflection b.join) := by
  obtain ⟨w,hw⟩ := v.an_W c d
  have hd := v.D_track c
  have two : v.Track 2 (2:E3 → ℝ) := by
    have ht := (Track.one (v := v)).add Track.one
    simpa only [one_add_one_eq_two] using ht
  have he := ((Track.one.add (hd.mul hd)).mul v.curvature.T).equal
    ((hw.mul v.curvature).add ((two.mul hd).mul (v.radial.mul v.radial)))
    (by simpa only [sq] using v.k_eq h h₁)
  refine ⟨⟨_,w,hd.trace.smooth,hw.trace.smooth,fun _ hx =>
    mul_ne_zero hc (inv_ne_zero (b.reg.rho_pos (b.join.inside hx)).ne'),
    fun _ hx => v.slope.equal (hd.mul v.curvature) (v.gD h) hx,?_⟩⟩
  intro x hx
  simpa only [sq,Pi.mul_apply,Pi.add_apply,Pi.one_apply,Pi.ofNat_apply] using he hx

end Point.View
end
end QS.Meridian.High
