module

public import QS.Proofs.MixedArcOrbit
public import QS.Data.MixedArcWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Growth estimates on the shifted coefficient ef − 4v m³ − 3H₁₃m² and its derivative. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Orbit

variable {s : Scale K} {c : Profile} {w iw m f x y T J : K} (p : Orbit s c w iw m f x y T J)

include p

theorem W : s.Growth 2 0 w := fun k => (p.depth k).W
theorem V : s.Growth (-2) 0 iw := fun k => (p.depth k).V
theorem M : s.Growth 1 0 m := fun k => (p.depth k).M
theorem X : s.Growth 1 0 x := fun k => (p.depth k).X
theorem Y : s.Growth 1 0 y := fun k => (p.depth k).Y
theorem R : s.Growth (-2) 0 (x^2+y^2)⁻¹ := fun k => (p.depth k).R
theorem H : s.Growth 1 1 T := fun k => (p.depth k).H
theorem A : s.Growth 4 2 (fa s.v.D c w m x y) := fun k => (p.depth k).A

theorem inputs : WeightedInputs s w iw m (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y) :=
  ⟨p.W,p.V,p.M,
    p.X,
    p.X.deriv,
    p.X.deriv.deriv,
    p.X.deriv.deriv.deriv,
    p.X.deriv.deriv.deriv.deriv,
    p.X.deriv.deriv.deriv.deriv.deriv,
    p.Y,
    p.Y.deriv,
    p.Y.deriv.deriv,
    p.Y.deriv.deriv.deriv,
    p.Y.deriv.deriv.deriv.deriv,
    p.Y.deriv.deriv.deriv.deriv.deriv⟩

theorem dW : s.Growth 3 0 (s.v.D w) := by
  rw [p.h.dw]; exact ((s.num 2).mul p.W).mul p.X

theorem dM : s.Growth 0 0 (s.v.D m) := by
  rw [p.h.dm]
  exact s.one.add ((((s.num 2).mul p.Y).mul p.V).mono 0 0 (by decide) (by decide))

theorem dF : s.Growth 2 2 (s.v.D f) := by
  rw [p.h.df]
  simpa only [sub_zero] using (p.inputs.fd2_part c (f := f)).growth

theorem dB : s.Growth 2 2 (s.v.D (drift c m f)) := by
  simp only [drift,s.v.hd.sub,s.v.hd.mul,s.v.hd.ofNat,s.v.hd.const,s.v.hd.cube,
    s.v.hd.sq,zero_mul,mul_zero,add_zero,zero_add]
  have h3 := ((s.num 4).mul (s.real (c.higher 0 4))).mul
    (((s.num 3).mul (p.M.pow 2)).mul p.dM)
  have h2 := ((s.num 3).mul (s.real (c.higher 1 3))).mul
    (((s.num 2).mul p.M).mul p.dM)
  exact (((s.real _).mul p.dF).sub (h3.mono 2 2 (by decide) (by decide))).sub
    (h2.mono 2 2 (by decide) (by decide))

theorem hp : s.Growth 5 3 (p31 (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y)) := by
  have h := p.inputs
  unfold p31
  rw [div_eq_mul_inv]
  have h3 := s.real (3:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h3
  exact ((s.num 16).neg.mul ((h.hx1.mul h.hx2).add (h.hy1.mul h.hy2))).sub
    (((s.num 32).mul h3).mul ((h.hx0.mul h.hx3).add (h.hy0.mul h.hy3)))

theorem hh : s.Growth 3 2 (h31 iw (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y)) := by
  have h := p.inputs
  unfold h31
  rw [div_eq_mul_inv]
  have h3 := s.real (3:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h3
  have h1 := ((s.num 8).mul h3).neg.mul h.hx2
  have h2 := (((s.num 48).mul p.V).mul h.hx2).mul (p.Y.pow 2)
  have h4 := (((s.num 64).mul p.V).mul p.X).mul (h.hy1.pow 2)
  have h5 := ((((s.num 96).mul p.V).mul p.X).mul p.Y).mul h.hy2
  have h6 := (((s.num 64).mul p.V).mul p.X).mul (h.hx1.pow 2)
  have h7 := (((s.num 48).mul p.V).mul (p.X.pow 2)).mul h.hx2
  exact ((((h1.sub h2).add h4).add h5).add h6).add h7

theorem B : s.Growth 1 3 (drift c m f) := by
  have h := (p.inputs.r31_part c (f := f)).growth
  rw [p.h.r31] at h
  have h1 := (p.V.mul p.hp).add (p.hh.mono 3 3 (by decide) (by decide))
  have h2 := (h.mono 3 3 (by decide) (by decide)).add h1
  rw [show ∀ a b : K, 0-(a-b)+a = b by intros; ring] at h2
  have h6 := s.real (6:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h6
  have h3 := (h2.mul p.V).mul h6
  rwa [show 6*w*drift c m f*iw*(6:K)⁻¹ = drift c m f by
    linear_combination drift c m f * p.h.inv] at h3

theorem F (he : c.e ≠ 0) : s.Growth 3 3 f := by
  have he0 := (s.v.real_ne he).ne
  have hie := s.real c.e⁻¹
  rw [map_inv₀] at hie
  have h1 := ((s.num 3).mul (s.real (c.higher 1 3))).mul (p.M.pow 2)
  have h2 := ((s.num 4).mul (s.real (c.higher 0 4))).mul (p.M.pow 3)
  have h3 := (((p.B.mono 3 3 (by decide) (by decide)).add
    (h1.mono 3 3 (by decide) (by decide))).add
    (h2.mono 3 3 (by decide) (by decide))).mul hie
  unfold drift at h3
  rw [sub_add_cancel,sub_add_cancel,mul_comm _ f,mul_assoc,mul_inv_cancel₀ he0,mul_one] at h3
  exact h3

end Orbit

end
end QS.RankMixed.MixedArc
