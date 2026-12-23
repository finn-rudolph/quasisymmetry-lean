module

public import QS.Proofs.FlatFrontierPrincipal
import QS.Proofs.FlatFrontierDisplace
import QS.Proofs.FlatFrontierFrame
import QS.Proofs.ZeroJoinMeridianEquiv
import QS.Proofs.ZeroJoinMeridianCalculus
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! On the join, the frame is exact. The two radii used for the high
frequency observations can be any two distinct interior squared radii. -/

public section

namespace QS.FrontierShell

open Set FlatCollar FrontierRows FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem on_join (m : ℝ) : d.base (0,m) ∈ leaf d.V d.s d.t₀ := by
  rw [← hv.central]
  exact ⟨(0,m,0),⟨⟨le_rfl,le_rfl⟩,trivial⟩,rfl⟩

theorem regular (m : ℝ) : d.base (0,m) ∈ d.regularSet :=
  hv.regular_slab (a := 0) hv.width.le (by rw [hv.central]; exact on_join hv m)

theorem coordinate (m : ℝ) : d.mean (d.base (0,m)) = 0 :=
  (hv.chart (0,m,0) ⟨⟨neg_nonpos.mpr hv.width.le,hv.width.le⟩,trivial⟩).2.2.2.1

theorem vanishes {f : E3 → E3} (h : d.VectorBound 1 f) (m : ℝ) :
    f (d.base (0,m)) = 0 := by
  ext i
  have H := FlatFrontierLevel.bound_zero hv (h i) rfl (y := (0,m,0)) ⟨⟨le_rfl,le_rfl⟩,trivial⟩ 0
  rw [norm_iteratedFDeriv_zero,norm_eq_zero,Complex.ofReal_eq_zero] at H
  exact H

theorem central_frame (hC : FlatFrontierEstimates)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (m : ℝ) :
    d.Z (d.base (0,m)) = d.frame.R (d.base (0,m)) ∧
    d.B (d.base (0,m)) = d.frame.star (d.base (0,m)) := by
  obtain ⟨-,hv',-,hb,-⟩ := hC d hv hj
  rw [hv.frame_star (regular hv m)]
  exact ⟨sub_eq_zero.mp (vanishes hv hv' m),sub_eq_zero.mp (vanishes hv hb m)⟩

theorem cross_star {y : E3} (hy : y ∈ d.regularSet) :
    cross (d.frame.star y) (d.frame.R y) = gradient d.mean y := by
  rw [Meridian.star,Meridian.P,cross_smul_left',cross_add_left',cross_smul_left',
    cross_self_eq_zero,smul_zero,add_zero,hv.regular.R_eq hy,cross_smul_right',
    hv.regular.cross_TE hy,smul_smul,Meridian.b,div_mul_cancel₀ _ (hv.regular.rho_pos hy).ne']
  exact (hv.regular.grad_eq hy).symm

theorem off_turn (hC : FlatFrontierEstimates)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (m : ℝ)
    (hne : inner ℝ (cross (d.B (d.base (0,m))) (d.Z (d.base (0,m)))) d.e ≠ 0) :
    d.frame.t (d.base (0,m)) ≠ 0 := by
  obtain ⟨hZ,hB⟩ := central_frame hv hC hj m
  have hr := regular hv m
  rw [hZ,hB,cross_star hv hr,real_inner_comm] at hne
  have ht : inner ℝ d.frame.e (d.frame.N (d.base (0,m))) =
      d.frame.t (d.base (0,m)) * d.frame.ρ (d.base (0,m)) := by
    have hb := hv.regular.dR_T hr
    rw [Meridian.R_deriv] at hb
    rw [← hv.regular.cross_TE hr,← inner_cross_eq,hb,hv.regular.R_eq hr,smul_smul,
      real_inner_smul_left,real_inner_self_eq_norm_sq,hv.regular.norm_E hr,one_pow,mul_one]
  rw [Meridian.N,real_inner_smul_right] at ht
  intro h
  rw [h,zero_mul] at ht
  exact mul_ne_zero (hv.regular.ell_pos hr).ne' hne ht

theorem base_radius {r : ℝ} (h : r ∈ (fun y => d.frame.ρ y ^ 2) '' leaf d.V d.s d.t₀) :
    ∃ m : ℝ, d.frame.ρ (d.base (0,m)) ^ 2 = r := by
  rw [← hv.central] at h
  obtain ⟨_,⟨⟨x,m,φ⟩,hx,rfl⟩,rfl⟩ := h
  have h0 : x = 0 := le_antisymm hx.1.2 hx.1.1
  subst x
  refine ⟨m,?_⟩
  rw [hv.rotation _ ⟨neg_nonpos.mpr hv.width.le,hv.width.le⟩ m φ]
  exact congrArg (· ^ 2) (hv.regular.inv_rho (d.base (0,m)) φ).symm

theorem grad_sq (hC : FlatFrontierEstimates) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (m : ℝ) :
    ‖gradient d.mean (d.base (0,m))‖ ^ 2 =
      d.frame.ρ (d.base (0,m)) ^ 2 * ‖d.B (d.base (0,m))‖ ^ 2 - d.A 0 ^ 2 := by
  have hx := on_join hv m
  obtain ⟨hZ,hB⟩ := central_frame hv hC hj m
  have hA := hv.pairing _ hx.1
  rw [hv.centered _ hx,angularPairing] at hA
  have H := norm_cross_sq_eq (d.B (d.base (0,m))) (d.Z (d.base (0,m)))
  rw [hA,mul_comm (‖d.B _‖ ^ 2)] at H
  conv_lhs at H => rw [hZ,hB,cross_star hv (regular hv m)]
  rw [hZ] at H
  exact H

end QS.FrontierShell
