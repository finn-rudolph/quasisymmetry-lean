module

public import QS.Proofs.ZeroJoinHighStraight
public import QS.Proofs.ZeroJoinHighMax
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Exclude two constant ratios, proving nonflatness of the second
determinant at every joining point. -/

public section

namespace QS.Meridian.High

open Set
open scoped ContDiff

theorem Inflection.impossible {j : Join 0} (h : Inflection j)
    (hl : HasAngularLeaves j.V j.B j.s j.I) : False := by
  obtain ⟨z,hz,_⟩ := j.varying hl
  obtain ⟨x,hx,hm⟩ := j.compact.exists_isMaxOn ⟨z,hz⟩ (j.reg.smooth_b.continuousOn.mono j.inside)
  obtain ⟨hg,hn⟩ := Join.at_max hx hm
  have hd := h.nz x hx
  have hk := (mul_eq_zero.mp ((h.slope x hx).symm.trans hg)).resolve_left hd
  have he := Join.eq_tangent (b := j) (v := h.D*j.f.k) j.reg.smooth_g (h.hd.mul j.reg.smooth_k)
    (fun y hy => h.slope y hy) hx
  have hu := j.inside hx
  have ht : along j.f.T j.f.g x = h.D x * along j.f.T j.f.k x := by
    rw [he,along,fderiv_mul (j.reg.diff h.hd hu) (j.reg.diff j.reg.smooth_k hu)]
    simp only [add_apply,smul_apply,smul_eq_mul,hk,zero_mul,add_zero,along]
  have ho := h.ode x hx
  rw [hk,mul_zero,zero_add] at ho
  apply h.straight hx hk
  by_contra hne
  have hp : 0 < (1+(h.D x)^2)*along j.f.T j.f.g x := by
    rw [ht,mul_left_comm,ho]
    have : 0 < 2 * (h.D x)^2 * (j.f.t x)^2 := by positivity
    convert this using 1
    ring
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)) hp

namespace Point

theorem View.exclude {b : Point 0} {K : Type} [Field K] [CharZero K] (v : b.View K)
    (hl : HasAngularLeaves b.join.V b.join.B b.join.s b.join.I) :
    b.data.obs b.T ≠ 0 := by
  intro he
  obtain ⟨c,d,h,h₁⟩ := v.constants he
  have hc : c ≠ 0 := by
    intro hz
    apply b.join.varies hl
    have hs := v.slope.equal ((v.D_track c).mul v.curvature) (v.gD h)
    intro x hx
    simpa only [Pi.mul_apply,hz,zero_mul,Pi.zero_apply] using hs hx
  obtain ⟨law⟩ := v.laws hc h h₁
  exact law.impossible hl

theorem second (b : Point 0) (hl : HasAngularLeaves b.join.V b.join.B b.join.s b.join.I) :
    b.data.obs b.T ≠ 0 := by
  let hd := b.arc.domain
  let hc := b.arc.charZero
  let hk := charZero_of_injective_algebraMap (IsFractionRing.injective b.arc.Q (FractionRing b.arc.Q))
  obtain ⟨v⟩ := b.realize (K := FractionRing b.arc.Q)
  exact v.exclude hl

end Point

theorem Join.obs_visible {b : Join 0} {x : E3} (hx : x ∈ b.S)
    (hl : HasAngularLeaves b.V b.B b.s b.I) :
    Visible b.f x ((terms b.f).obs (along b.f.T)) :=
  let a : Point 0 := ⟨b,x,hx⟩
  a.pair.obs.visible.mp (a.second hl)

end QS.Meridian.High
