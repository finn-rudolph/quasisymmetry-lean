module

public import QS.Proofs.FlatFrontierFixedAxis
public import QS.Statements.IsodynamicJoinGeometry
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.ZeroJoinMeridianComponents
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! Trace all the hypotheses from `IsodynamicJoinGeometry` needed for the observation geometry to
the arclength meridian. The chart orientation may be either sign. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

structure Shell (d : FlatCollar) where
  F : ℝ
  A : ℝ
  K : ℝ
  P : ℝ
  a : ℝ
  b : ℝ
  strength_pos : 0 < F
  pressure_ne : P ≠ 0
  pairing_ne : A ≠ 0
  gap : 2*K*F - A^2*P ≠ 0
  left : 0 < a
  interval : a < b
  axis : A^2 < a*F
  range : Set.range (squareR d) = Icc a b
  strength : ∀ m, ‖d.frame.star (center d m)‖ ^ 2 = F
  pairing : ∀ m, d.frame.A (center d m) = A
  normal : ∀ m, radialN d m * d.frame.b (center d m) = K - P*squareR d m/2
  radial : ∀ m, radialT d m ^ 2 = d.frame.ℓ (center d m)^2 *
    (squareR d m*F - A^2 - squareR d m * (K - P*squareR d m/2)^2)
  simple : ∀ m, radialT d m = 0 → deriv (radialT d) m ≠ 0
  ends : ∀ m, radialT d m = 0 ↔ squareR d m = a ∨ squareR d m = b

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem square_range :
    Set.range (squareR d) = (fun x => ‖rotationField d.o d.e x‖ ^ 2) '' leaf d.V d.s d.t₀ := by
  ext r
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨_,join_mem hv m,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    rw [← hv.central] at hx
    obtain ⟨⟨ψ,m,φ⟩,h,rfl⟩ := hx
    have hψ : ψ = 0 := le_antisymm h.1.2 h.1.1
    subst ψ
    refine ⟨m,?_⟩
    change _ = d.frame.ρ (d.χ (0,m,φ)) ^ 2
    rw [hv.rotation _ (center_box hv)]
    exact congrArg (· ^ 2) (hv.regular.inv_rho (center d m) φ).symm

theorem shell_exists (hJ : IsodynamicJoinGeometry) (hC : FlatFrontierEstimates)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G) : Nonempty (Shell d) := by
  obtain ⟨w,p,a,f,k,-,hp,ha,hf,hgap,hgeom,-,l,r,-,hl,hlk,hkr,hlf,-,-,hrange,hturn,-⟩ :=
    hJ _ _ _ _ _ _ _ _ _ _ _ _ _ hv.frontier hv.below (hjet 1)
  let g (x) := cross (d.B x) (d.Z x)
  let T (x) := cross (d.frame.E x) (‖g x‖⁻¹ • g x)
  let q (x) := fderiv ℝ d.frame.ρ x (T x)
  have he (m) : gradient d.frame.ψ (center d m) = g (center d m) :=
    center_grad hv hC hjet m
  have ht (m) : d.frame.T (center d m) = T (center d m) := by
    rw [Meridian.T,Meridian.N,Meridian.ℓ,he]
  have hq (m) : radialT d m = q (center d m) :=
    congrArg (fderiv ℝ d.frame.ρ (center d m)) (ht m)
  have hz (m) : radialT d m = d.frame.ℓ (center d m) * inner ℝ (g (center d m)) d.e := by
    rw [radialT,along_ρ_T hv (center_reg hv m),real_inner_comm,Meridian.N,
      real_inner_smul_left,he]
    rfl
  have hz' (m) : radialT d m = 0 ↔ inner ℝ (g (center d m)) d.e = 0 := by
    rw [hz,mul_eq_zero,or_iff_right (hv.regular.ell_pos (center_reg hv m)).ne']
  refine ⟨⟨f,a,k,p,l,r,hf,hp,ha,right_ne_zero_of_mul hgap,hl,hlk.trans hkr,hlf,
    (square_range hv).trans hrange,?_,?_,?_,?_,?_,fun m =>
      (hz' m).trans (hturn _ (join_mem hv m)).1⟩⟩
  · intro m
    exact (join_strength hv hG m).trans (hgeom _ (join_mem hv m)).2.2.2.2.1
  · intro m
    have h := join_mem hv m
    have h₀ : d.mean (center d m) = 0 := (hv.chart (0,m,0) ⟨center_box hv,trivial⟩).2.2.2.1
    change d.A (d.mean (center d m)) = a
    rw [h₀,← hv.centered _ h,← hv.pairing _ h.1]
    exact (hgeom _ h).2.2.2.1
  · intro m
    have h := (hgeom _ (join_mem hv m)).2.2.2.2.2.1
    have h₁ : inner ℝ (g (center d m)) (gradient d.frame.ρ (center d m)) =
        radius d m * (k - p*squareR d m/2) := h
    have h₂ := hv.regular.ell_mul_b_rho (center_reg hv m)
    change _ * _ * radius d m = _ at h₂
    rw [radialN,along,Meridian.N,he,map_smul,smul_eq_mul,fderiv_eq_inner_gradient,
      real_inner_comm,h₁]
    linear_combination (k - p*squareR d m/2) * h₂
  · intro m
    rw [hz,mul_pow]
    exact congrArg (d.frame.ℓ (center d m)^2 * ·) (hgeom _ (join_mem hv m)).2.2.2.2.2.2
  · intro m hm
    have hd : fderiv ℝ q (center d m) (T (center d m)) ≠ 0 :=
      ((hturn _ (join_mem hv m)).2 ((hz' m).mp hm)).2
    have hd' : DifferentiableAt ℝ q (center d m) := by
      by_contra hn
      exact hd (by rw [fderiv_zero_of_not_differentiableAt hn]; rfl)
    have hsd := (hd'.hasFDerivAt.comp_hasDerivAt m (center_diff hv m)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hq)
    rw [hsd.deriv,map_smul,smul_eq_mul,ht]
    exact mul_ne_zero (hv.scaleT_ne (center_box hv)) hd

namespace Shell

variable (s : Shell d)

omit hv in
theorem mem (m : ℝ) : squareR d m ∈ Icc s.a s.b :=
  s.range ▸ mem_range_self m

omit hv in
theorem den_pos {x : ℝ} (hx : x ∈ Icc s.a s.b) : 0 < x*s.F - s.A^2 :=
  sub_pos.mpr (s.axis.trans_le (mul_le_mul_of_nonneg_right hx.1 s.strength_pos.le))

theorem den (m : ℝ) :
    squareR d m * s.F - s.A ^ 2 = (d.frame.b (center d m) * radius d m) ^ 2 := by
  have h := strength_product hv (center_reg hv m)
  rw [s.strength m,s.pairing m] at h
  change radius d m * radius d m * s.F = radius d m * radius d m * _ + _ at h
  rw [squareR]
  linear_combination h

theorem ell_sq (m : ℝ) : d.frame.ℓ (center d m) ^ 2 = (squareR d m*s.F - s.A^2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [s.den hv,← mul_pow,← mul_assoc]
  change (d.frame.ℓ (center d m) * _ * d.frame.ρ (center d m)) ^ 2 = _
  rw [hv.regular.ell_mul_b_rho (center_reg hv m),one_pow]

end Shell

end QS.FlatFixed
