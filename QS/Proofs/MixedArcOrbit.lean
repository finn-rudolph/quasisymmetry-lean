module

public import QS.Lib.MixedArcLead
public import QS.Proofs.RankMixedFormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Control of all state jets at a simultaneous pole. Work with a = S' +
the drift term, to keep the differential equations polynomial in the states
and the two reciprocal coordinates iw, 1/G. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

/-- The angular rate has weight (1,1), and the shifted momentum has
weight (4,2). The second weight is used to test for an excessive pole. -/
structure Orbit (s : Scale K) (c : Profile) (w iw m f x y T J : K) : Prop where
  h : IsMovingArc s.v.D c w iw m f x y
  flow : SixStateFlow s.v.D c w iw m x y T J
  hw : s.v.Exact w (-2)
  hg : s.v.Exact (x^2+y^2) (-2)
  hx : s.v.Bound x (-1)
  hy : s.v.Bound y (-1)
  hm : s.v.Bound m (-1)
  ht : s.v.Bound T (s.wt 1 1)
  ha : s.v.Bound (fa s.v.D c w m x y) (s.wt 4 2)

structure Depth (s : Scale K) (c : Profile) (w iw m x y T : K) (k : ℕ) : Prop where
  W : s.Chain k 2 0 w
  V : s.Chain k (-2) 0 iw
  M : s.Chain k 1 0 m
  X : s.Chain k 1 0 x
  Y : s.Chain k 1 0 y
  R : s.Chain k (-2) 0 (x^2+y^2)⁻¹
  H : s.Chain k 1 1 T
  A : s.Chain k 4 2 (fa s.v.D c w m x y)

namespace Orbit

variable {s : Scale K} {c : Profile} {w iw m f x y T J : K} (p : Orbit s c w iw m f x y T J)

include p

theorem dt :
    s.v.D T = (fa s.v.D c w m x y - algebraMap ℝ K (3*c.e/2)*(w*m*y-x) -
      J*(2*T+w*y*(x^2+y^2)⁻¹/2)) * (x^2+y^2)⁻¹ := by
  rw [p.flow.dT, fa, add_sub_cancel_right, mul_comm 2 (x^2+y^2)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem depth_zero : Depth s c w iw m x y T 0 := by
  have hiw := p.hw.inv.bound
  rw [← eq_inv_of_mul_eq_one_right p.h.inv] at hiw
  refine ⟨?_,?_,?_,?_,?_,?_,p.ht,p.ha⟩
  all_goals simp only [Scale.Chain,Scale.wt,Int.cast_neg,Int.cast_ofNat,Int.cast_one,
    Int.cast_zero,zero_mul,sub_zero,neg_neg]
  exacts [p.hw.bound,by simpa using hiw,p.hm,p.hx,p.hy,by simpa using p.hg.inv.bound]

theorem depth (k : ℕ) : Depth s c w iw m x y T k := by
  induction k with
  | zero => exact p.depth_zero
  | succ k ih =>
    have h2 := s.num 2 k
    have h4 := s.real (4:ℝ)⁻¹ k
    have hi2 := s.real (2:ℝ)⁻¹ k
    rw [map_inv₀, map_ofNat] at h4 hi2
    have hJ : s.Chain k 3 0 J := by
      rw [p.flow.J_def,div_eq_mul_inv]
      exact ((((s.real _ k).mul ih.W).mul ih.M).neg.mul h4)
    have hG : s.Chain k 2 0 (fG x y) := by
      simp only [fG,sq]
      exact (ih.X.mul ih.X).add (ih.Y.mul ih.Y)
    refine ⟨⟨p.depth_zero.W,?_⟩,⟨p.depth_zero.V,?_⟩,⟨p.depth_zero.M,?_⟩,
      ⟨p.depth_zero.X,?_⟩,⟨p.depth_zero.Y,?_⟩,⟨p.depth_zero.R,?_⟩,
      ⟨p.ht,?_⟩,⟨p.ha,?_⟩⟩
    · rw [p.h.dw]
      exact (((h2.mul ih.W).mul ih.X).mono 3 1 (by decide) (by decide))
    · have hv : s.v.D iw = -2*x*iw := by
        rw [eq_inv_of_mul_eq_one_right p.h.inv, s.v.hd.inv p.hw.ne, p.h.dw]
        have := p.hw.ne
        field_simp
      rw [hv]
      exact ((h2.neg.mul ih.X).mul ih.V).mono (-1) 1 (by decide) (by decide)
    · rw [p.h.dm]
      exact ((s.one k).mono 2 1 (by decide) (by decide)).add
        (((h2.mul ih.Y).mul ih.V).mono 2 1 (by decide) (by decide))
    · rw [p.flow.dx,div_eq_mul_inv,div_eq_mul_inv]
      have hy := (h2.mul ih.Y).mono 1 1 (by decide) (by decide)
      exact (((hy.sub ih.H).mul ih.Y).sub
        ((ih.W.mul h4).mono 2 1 (by decide) (by decide))).add
        (((hJ.mul ih.X).mul ih.R).mono 2 1 (by decide) (by decide))
    · rw [p.flow.dy,div_eq_mul_inv]
      have hy := (h2.mul ih.Y).mono 1 1 (by decide) (by decide)
      exact ((ih.H.sub hy).mul ih.X).add
        (((hJ.mul ih.Y).mul ih.R).mono 2 1 (by decide) (by decide))
    · rw [s.v.hd.inv p.hg.ne, p.flow.dG, div_eq_mul_inv, sq (x^2+y^2)⁻¹]
      have hdg := (h2.mul hJ).sub ((ih.W.mul ih.X).mul hi2)
      exact (hdg.neg.mul (ih.R.mul ih.R)).mono (-1) 1 (by decide) (by decide)
    · rw [p.dt, div_eq_mul_inv (w*y*(x^2+y^2)⁻¹)]
      have hL := ((ih.W.mul ih.M).mul ih.Y).sub (ih.X.mono 4 0 (by decide) (by decide))
      have hN := ((s.real (3*c.e/2) k).mul hL).mono 4 2 (by decide) (by decide)
      have hK := (((ih.W.mul ih.Y).mul ih.R).mul hi2).mono 1 1 (by decide) (by decide)
      have hF := (hJ.mul ((h2.mul ih.H).add hK)).mono 4 2 (by decide) (by decide)
      exact ((ih.A.sub hN).sub hF).mul ih.R
    · rw [p.h.da, fφ, sq m]
      have hr := (s.real (c.higher 2 2/2) k).mono 2 0 (by decide) (by decide)
      have hm := (((s.real (3*c.higher 1 3) k).mul ih.M).mul
        (s.real (2:ℝ)⁻¹ k)).mono 2 0 (by decide) (by decide)
      have hm' := (s.real (3*c.higher 0 4) k).mul (ih.M.mul ih.M)
      have hw := (ih.W.mul (s.real (2*c.I+c.P/2-1/2) k)).mono 3 0 (by decide) (by decide)
      have hu := (s.real (c.I^2) k).mono 3 0 (by decide) (by decide)
      have he := ((((h2.mul ih.W).mul ih.Y).add hw).sub hu).add
        (hG.mono 3 0 (by decide) (by decide))
      have hterm := ((s.real c.e k).mul he).mul (s.real (4:ℝ)⁻¹ k)
      exact (((ih.W.mul ((hr.add hm).add hm')).add
        (((s.real _ k).mul ih.V).mono 4 0 (by decide) (by decide))).add
        (hterm.mono 4 0 (by decide) (by decide))).mono 5 3 (by decide) (by decide)

end Orbit

end
end QS.RankMixed.MixedArc
