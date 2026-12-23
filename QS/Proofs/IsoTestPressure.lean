module

public import QS.Proofs.ZeroJoinHighCurve
import QS.Proofs.ZeroJoinMeridianCalculus
import QS.Proofs.ZeroJoinMeridianPitch
import QS.Proofs.ZeroJoinMeridianEquiv
import QS.Proofs.ZeroJoinTorus
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.MeanValue

/-! The normal derivative `X p` of the pressure is constant on the join.

The Lorentz form `w ↦ ⟨D star [star], w⟩ - ⟨D star [w], star⟩` of the reference field
vanishes on `P` (algebra, `star = b P`) and on `R` (Grad–Shafranov: `⟨star, R⟩ = A` and
`P A = 0`) throughout `U`. On the join the balance identifies `Dp` with this form, and its
derivative there depends only on the 2-jet of the field, which is that of `star`; so
`X (P p) = X (R p) = 0` on the join. With `[X, P] = ℓ k P + m R` and `[R, X] = 0` this gives
`P (X p) = R (X p) = 0`, and `X p` is constant along the paths and the rotations. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Set Filter Topology VectorField
open scoped ContDiff
noncomputable section

/-- The Lorentz form `w ↦ ⟨DF[F], w⟩ - ⟨DF[w], F⟩` of a field `F`, evaluated on `W`. -/
def forceAlong (F W : E3 → E3) (z : E3) : ℝ :=
  inner ℝ (fderiv ℝ F z (F z)) (W z) - inner ℝ (fderiv ℝ F z (W z)) (F z)

/-- The derivative of the Lorentz form at a point depends only on the 2-jet of the field. -/
theorem fderiv_forceAlong {F G W : E3 → E3} {y : E3} (hF : ContDiffAt ℝ 2 F y)
    (hG : ContDiffAt ℝ 2 G y) (hW : DifferentiableAt ℝ W y) (h0 : F y = G y)
    (h1 : fderiv ℝ F y = fderiv ℝ G y)
    (h2 : fderiv ℝ (fderiv ℝ F) y = fderiv ℝ (fderiv ℝ G) y) :
    fderiv ℝ (forceAlong F W) y = fderiv ℝ (forceAlong G W) y := by
  have d0 : ∀ H : E3 → E3, ContDiffAt ℝ 2 H y → HasFDerivAt H (fderiv ℝ H y) y :=
    fun H hH => (hH.differentiableAt (by simp)).hasFDerivAt
  have d1 : ∀ H : E3 → E3, ContDiffAt ℝ 2 H y →
      HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) y) y :=
    fun H hH => ((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hw : HasFDerivAt W (fderiv ℝ W y) y := hW.hasFDerivAt
  have eF := (((d1 F hF).clm_apply (d0 F hF)).inner ℝ hw).sub
    (((d1 F hF).clm_apply hw).inner ℝ (d0 F hF))
  have eG := (((d1 G hG).clm_apply (d0 G hG)).inner ℝ hw).sub
    (((d1 G hG).clm_apply hw).inner ℝ (d0 G hG))
  rw [h2, h1, h0] at eF
  exact eF.fderiv.trans eG.fderiv.symm

namespace Join

variable {b : Join A₀} {x y z : E3}

/-- The balance `∇p = curl B × B` read along `w`, at a point of the band. -/
theorem balance (hx : x ∈ b.V) (w : E3) :
    fderiv ℝ b.p x w =
      inner ℝ (fderiv ℝ b.B x (b.B x)) w - inner ℝ (fderiv ℝ b.B x w) (b.B x) := by
  rw [inner_fderiv_sub_inner_fderiv, b.setting.band.equilibrium.balance x hx,
    fderiv_eq_inner_gradient]

theorem p_smooth : ContDiffOn ℝ ∞ b.p b.U :=
  b.setting.band.equilibrium.pressure_smooth.mono b.adapted.subset

theorem B_one (hy : y ∈ b.S) : fderiv ℝ b.B y = fderiv ℝ b.f.star y := by
  ext1 w
  have he := congrArg (fun L => L (fun _ => w)) (b.jets y hy 1).2
  simp only [iteratedFDeriv_one_apply] at he
  exact he

theorem B_two (hy : y ∈ b.S) :
    fderiv ℝ (fderiv ℝ b.B) y = fderiv ℝ (fderiv ℝ b.f.star) y := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have he := congrArg (fun L => L ![v, w]) (b.jets y hy 2).2
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  exact he

/-- `⟨star, R⟩ = A` on `U`. -/
theorem star_R (hz : z ∈ b.U) : inner ℝ (b.f.star z) (b.f.R z) = b.f.A z := by
  have hρ := (b.reg.rho_pos hz).ne'
  rw [star_eq hz]
  simp only [inner_add_left, inner_smul_left, b.reg.TR hz, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real, mul_zero, zero_add]
  rw [show ‖b.f.R z‖ = b.f.ρ z from rfl]
  field_simp

/-- The Lorentz form of the reference field vanishes on `P`. -/
theorem force_P (z : E3) : forceAlong b.f.star b.f.P z = 0 := by
  unfold forceAlong
  have hs : b.f.star z = b.f.b z • b.f.P z := rfl
  rw [hs, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, sub_self]

/-- Grad–Shafranov: the Lorentz form of the reference field vanishes on `R`. -/
theorem force_R (hz : z ∈ b.U) : forceAlong b.f.star b.f.R z = 0 := by
  unfold forceAlong
  have hs := b.reg.diff b.reg.smooth_star hz
  have hr : DifferentiableAt ℝ b.f.R z := b.reg.diff b.f.smooth_R.contDiffOn hz
  have hc : fderiv ℝ b.f.star z (b.f.R z) = fderiv ℝ b.f.R z (b.f.star z) := by
    have := commute_of_equiv b.reg.unit (b.reg.equiv_star hz) hs
    rw [VectorField.lieBracket, sub_eq_zero] at this
    exact this
  have hA : fderiv ℝ (fun w => inner ℝ (b.f.star w) (b.f.R w)) z (b.f.star z) = 0 := by
    have he : (fun w => inner ℝ (b.f.star w) (b.f.R w)) =ᶠ[𝓝 z] b.f.A :=
      eventually_of_mem (b.reg.isOpen.mem_nhds hz) fun w hw => star_R hw
    rw [he.fderiv_eq]
    have hs' : b.f.star z = b.f.b z • b.f.P z := rfl
    have hPA := b.reg.PA hz
    unfold along at hPA
    rw [hs', map_smul, hPA, smul_zero]
  rw [fderiv_inner_apply ℝ hs hr, R_deriv, real_inner_comm, inner_cross_self_right,
    zero_add] at hA
  rw [hA, hc, R_deriv, inner_cross_self_right, sub_zero]

/-- On the join the derivative of the pressure is the Lorentz form of the reference field. -/
theorem dp_eq (hy : y ∈ b.S) (w : E3) :
    fderiv ℝ b.p y w = inner ℝ (fderiv ℝ b.f.star y (b.f.star y)) w -
      inner ℝ (fderiv ℝ b.f.star y w) (b.f.star y) := by
  rw [balance hy.1, B_one hy, field hy]

/-- `X (W p) = 0` on the join for a field `W` on which the reference Lorentz form vanishes. -/
theorem X_along_p {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W b.U)
    (hL : ∀ z ∈ b.U, forceAlong b.f.star W z = 0) (hy : y ∈ b.S) :
    along b.f.X (along W b.p) y = 0 := by
  have hyU := b.inside hy
  have he := b.setting.band.equilibrium
  have hV : b.V ∈ 𝓝 y := he.isOpen.mem_nhds hy.1
  have hU : b.U ∈ 𝓝 y := b.reg.isOpen.mem_nhds hyU
  have h1 : along W b.p =ᶠ[𝓝 y] forceAlong b.B W :=
    eventually_of_mem hV fun z hz => balance hz (W z)
  have hBc : ContDiffAt ℝ 2 b.B y := (he.field_smooth.contDiffAt hV).of_le (by simp)
  have hsc : ContDiffAt ℝ 2 b.f.star y := (b.reg.smooth_star.contDiffAt hU).of_le (by simp)
  have hWd : DifferentiableAt ℝ W y := b.reg.diff hW hyU
  rw [along, h1.fderiv_eq, fderiv_forceAlong hBc hsc hWd (field hy) (B_one hy) (B_two hy),
    vanishing_deriv b.reg.isOpen hyU hL]
  rfl

theorem P_along_Xp (hy : y ∈ b.S) : along b.f.P (along b.f.X b.p) y = 0 := by
  have hyU := b.inside hy
  have hpc : ContDiffAt ℝ ∞ b.p y := p_smooth.contDiffAt (b.reg.isOpen.mem_nhds hyU)
  have hb := fderiv_apply_lieBracket hpc (by simp) (b.reg.diff b.reg.smooth_X hyU)
    (b.reg.diff b.reg.smooth_P hyU)
  have hP : fderiv ℝ b.p y (b.f.P y) = 0 := by rw [dp_eq hy]; exact force_P y
  have hR : fderiv ℝ b.p y (b.f.R y) = 0 := by rw [dp_eq hy]; exact force_R hyU
  rw [b.reg.bracket_XP hyU, map_add, map_smul, map_smul, hP, hR, smul_zero, smul_zero,
    add_zero] at hb
  have h0 := X_along_p b.reg.smooth_P (fun z _ => force_P z) hy
  unfold along at h0 ⊢
  linarith

theorem R_along_Xp (hy : y ∈ b.S) : along b.f.R (along b.f.X b.p) y = 0 := by
  have hyU := b.inside hy
  have hpc : ContDiffAt ℝ ∞ b.p y := p_smooth.contDiffAt (b.reg.isOpen.mem_nhds hyU)
  have hb := fderiv_apply_lieBracket hpc (by simp) (b.reg.diff b.reg.smooth_X hyU)
    (b.reg.diff b.f.smooth_R.contDiffOn hyU)
  rw [lieBracket_swap, b.reg.commute_RX hyU, neg_zero, map_zero] at hb
  have h0 := X_along_p b.f.smooth_R.contDiffOn (fun z hz => force_R hz) hy
  unfold along at h0 ⊢
  linarith

/-- The normal derivative of the pressure is constant on the join. -/
theorem pressure_X_const (b : Join A₀) : ∃ P₁ : ℝ, ∀ y ∈ b.S, along b.f.X b.p y = P₁ := by
  rcases b.S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact ⟨0, fun y hy => by simp [he] at hy⟩
  refine ⟨along b.f.X b.p x, fun y hy => ?_⟩
  have hu : ContDiffOn ℝ ∞ (along b.f.X b.p) b.U :=
    b.reg.smooth_along b.reg.smooth_X p_smooth
  -- constant along the rotation orbit of `y`
  have hd : ∀ φ, HasDerivAt (fun w => along b.f.X b.p (rotatePoint b.o b.e w y)) 0 φ := by
    intro φ
    have hφ := b.rotates y hy φ
    have h := rotation_deriv hu (b.inside hφ)
    rw [R_along_Xp hφ] at h
    have h2 : HasDerivAt (fun ψ => along b.f.X b.p
        (rotatePoint b.o b.e ψ (rotatePoint b.o b.e φ y))) 0 (φ - φ) := by
      rw [sub_self]; exact h
    refine (h2.comp_sub_const φ φ).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only
    rw [← rotatePoint_add b.setting.unit, sub_add_cancel]
  have hrot : ∀ w, along b.f.X b.p (rotatePoint b.o b.e w y) = along b.f.X b.p y := by
    intro w
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) w 0
    simpa only [rotatePoint_zero] using this
  -- constant along the field line from `x`
  obtain ⟨p, t, w, -, h₀, h₁⟩ := path hx hy
  have hp : ∀ s, HasDerivAt ((along b.f.X b.p) ∘ p.γ) 0 s := by
    intro s
    have h := p.scalar_any hu s
    rw [← along_P, P_along_Xp (p.stays s), mul_zero] at h
    exact h
  have he := is_const_of_deriv_eq_zero (fun s => (hp s).differentiableAt)
    (fun s => (hp s).deriv) t 0
  simp only [Function.comp_apply, h₀, h₁] at he
  rw [← hrot w]
  exact he

end Join
end
end QS.Meridian.High
