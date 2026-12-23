module

public import QS.Proofs.ZeroJoinHighCurve
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Strength variation and the sign of the second derivative at a
maximum on the joining meridian. -/

public section

namespace QS.Meridian.High.Join

open Set Filter Topology
open scoped ContDiff

private theorem second {f : ℝ → ℝ} {t : ℝ} (hm : IsLocalMax f t)
    (hc : ContinuousAt f t) (hd : deriv f t = 0) : deriv (deriv f) t ≤ 0 := by
  by_contra! hp
  have h := isLocalMin_of_deriv_deriv_pos hp hd hc
  have he : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hm,h] with x hx hx'
    exact le_antisymm hx hx'
  have hn := he.deriv.deriv_eq
  simp only [deriv_const',deriv_const] at hn
  exact hp.ne' hn

variable {b : Join 0} {x : E3}

theorem slope_value (hx : x ∈ b.S) : along b.f.T b.f.b x = b.f.g x*b.f.b x :=
  (div_mul_cancel₀ _ (b.reg.b_pos (b.inside hx)).ne').symm

theorem varies (b : Join 0) (hl : HasAngularLeaves b.V b.B b.s b.I) : ¬ EqOn b.f.g 0 b.S := by
  intro he
  obtain ⟨x,hx,y,hy,hn⟩ := b.varying hl
  obtain ⟨p,t,w,_,h₀,h₁⟩ := path hx hy
  have hd (r) : HasDerivAt (b.f.b ∘ p.γ) 0 r := by
    have h := p.scalar_zero b.reg.smooth_b r
    rw [slope_value (p.stays r),he (p.stays r),Pi.zero_apply,zero_mul,mul_zero] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) 0 t
  rw [Function.comp_apply,Function.comp_apply,h₀,h₁] at h
  exact hn (h.trans (b.reg.inv_b (b.inside hy) w))

theorem at_max (hx : x ∈ b.S) (hm : IsMaxOn b.f.b b.S x) :
    b.f.g x = 0 ∧ along b.f.T b.f.g x ≤ 0 := by
  have hz : b.f.g x = 0 := by
    have h := b.max_point b.reg.smooth_b hx hm
    rw [slope_value hx] at h
    exact (mul_eq_zero.mp h).resolve_right (b.reg.b_pos (b.inside hx)).ne'
  refine ⟨hz,?_⟩
  obtain ⟨p,_,_,_,h₀,_⟩ := path hx hx
  have hl : IsLocalMax (b.f.b ∘ p.γ) 0 := Eventually.of_forall fun t => by
    simp only [Function.comp_apply,h₀]
    exact hm (p.stays t)
  have hb := p.scalar_zero b.reg.smooth_b 0
  have he : deriv (b.f.b ∘ p.γ) = (b.f.b ∘ p.γ)*(b.f.b ∘ p.γ)*(b.f.g ∘ p.γ) := by
    funext t
    rw [(p.scalar_zero b.reg.smooth_b t).deriv,slope_value (p.stays t)]
    simp only [Pi.mul_apply,Function.comp_apply]
    ring
  have hd := second hl hb.continuousAt
    (by rw [he,Pi.mul_apply,Function.comp_apply,h₀,hz,mul_zero])
  have h' := ((hb.mul hb).mul (p.scalar_zero b.reg.smooth_g 0)).deriv
  rw [he,h'] at hd
  simp only [Function.comp_apply,Pi.mul_apply,h₀,hz,mul_zero,zero_add] at hd
  have hp := b.reg.b_pos (b.inside hx)
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hd (mul_pos hp hp)) hp

end QS.Meridian.High.Join
