module

public import QS.Proofs.ZeroJoinMeridianComponents
public import QS.Proofs.ZeroJoinMeridianReference
import QS.Lib.Vector3

/-! Exact strain rows and the first solve. Error terms are scalar
projections of the strain covector, with their actual signs and scale factors.
There is no division by pitch, pairing or curvature. -/

@[expose] public section

namespace QS.Meridian

open Set
open scoped ContDiff

variable (f : Meridian) (v : E3 → E3) (H : E3 → ℝ)

noncomputable def errT (x : E3) :=
  (f.strain v H x (f.T x) - f.pitch x * f.strain v H x (f.R x)) / (2 * f.b x)

noncomputable def errU (x : E3) := f.strain v H x (f.R x) / (f.b x * f.ρ x ^ 2)
noncomputable def errX (x : E3) := f.ℓ x * f.strain v H x (f.N x) / f.b x
noncomputable def errD (x : E3) := -(f.ℓ x * f.errT v H x)
noncomputable def errY (x : E3) := f.errT v H x + f.L x * f.errU v H x
noncomputable def errH (x : E3) := f.transport H x / f.b x

namespace Regular

variable {f v} {U : Set E3} {x : E3} (h : f.Regular U)
include h

theorem pitch_rho (hx : x ∈ U) : f.pitch x * f.ρ x ^ 2 = f.L x := by
  rw [pitch, div_mul_cancel₀ _ (pow_ne_zero _ (h.rho_pos hx).ne')]

theorem N_flux (hx : x ∈ U) : fderiv ℝ f.ψ x (f.N x) = f.b x * f.ρ x := by
  apply mul_left_cancel₀ (h.ell_pos hx).ne'
  rw [← mul_assoc, h.ell_mul_b_rho hx]
  exact (along_X f f.ψ x).symm.trans (h.X_flux hx)

omit h in
theorem strain_expand (x w : E3) :
    f.strain v H x w = f.b x *
      (inner ℝ (fderiv ℝ v x (f.T x)) w + inner ℝ (fderiv ℝ v x w) (f.T x) +
        f.pitch x * (inner ℝ (fderiv ℝ v x (f.R x)) w + inner ℝ (fderiv ℝ v x w) (f.R x))) +
        H x * fderiv ℝ f.ψ x w := by
  rw [strain_apply, real_inner_comm _ (f.star x), star, P]
  simp only [map_smul, map_add, inner_smul_left, inner_add_left, inner_smul_right,
    inner_add_right, RCLike.conj_to_real]
  ring

theorem strain_T (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    f.strain v H x (f.T x) = f.b x *
      (2 * (along f.T (f.a v) x - f.k x * f.d v x) +
        f.pitch x * (f.ρ x ^ 2 * along f.T (f.u v) x + along f.R (f.a v) x)) := by
  rw [strain_expand, h.T_flux hx, h.dv_T hv hx, h.dv_R hv hx,
    h.proj_T hx, h.proj_T hx, h.proj_R hx]
  ring

theorem strain_R (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    f.strain v H x (f.R x) = f.b x *
      (f.ρ x ^ 2 * along f.T (f.u v) x + along f.R (f.a v) x +
        2 * f.pitch x * f.ρ x ^ 2 * f.Q v x) := by
  rw [strain_expand, h.R_flux hx, h.dv_T hv hx, h.dv_R hv hx,
    h.proj_T hx, h.proj_R hx, h.proj_R hx]
  ring

theorem strain_N (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    f.strain v H x (f.N x) = f.b x *
      (along f.P (f.d v) x + f.k x * f.a v x + along f.N (f.a v) x -
        f.q x * f.d v x + f.L x * along f.N (f.u v) x + f.ρ x * H x) := by
  rw [strain_expand, h.N_flux hx, h.dv_T hv hx, h.dv_N hv hx, h.dv_R hv hx,
    h.proj_N hx, h.proj_T hx, h.proj_N hx, h.proj_R hx, along_P, ← h.pitch_rho hx]
  ring

/-- The TT equation after eliminating the TR entry with the R row. -/
theorem Ta (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    along f.T (f.a v) x = f.k x * f.d v x + f.η x * f.Q v x + f.errT v H x := by
  rw [errT, h.strain_T H hv hx, h.strain_R H hv hx, η, ← h.pitch_rho hx]
  have hb := (h.b_pos hx).ne'
  field_simp
  ring

theorem Tu (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    along f.T (f.u v) x = -along f.R (f.a v) x / f.ρ x ^ 2 -
      2 * f.pitch x * f.Q v x + f.errU v H x := by
  rw [errU, h.strain_R H hv hx]
  have hb := (h.b_pos hx).ne'
  have hr := (h.rho_pos hx).ne'
  field_simp
  ring

theorem Xd (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) (hdiv : divergence v x = 0) :
    along f.X (f.d v) x =
      -f.ℓ x * (f.q x * f.a v x + (1 + f.η x) * f.Q v x) + f.errD v H x := by
  rw [h.divergence_components hv hx, h.Ta H hv hx] at hdiv
  rw [along_X, errD]
  linear_combination f.ℓ x * hdiv

theorem Xa (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    along f.X (f.a v) x = f.ℓ x * (-along f.P (f.d v) x - f.k x * f.a v x +
      f.q x * f.d v x - f.ρ x * H x) - f.L x * along f.X (f.u v) x + f.errX v H x := by
  rw [along_X, along_X, errX, h.strain_N H hv hx]
  have hb := (h.b_pos hx).ne'
  field_simp
  ring

theorem PH (hx : x ∈ U) : along f.P H x = f.errH H x := by
  rw [errH, transport, star, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (h.b_pos hx).ne']
  rfl

theorem along_y (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) (W : E3 → E3) :
    along W (f.y v) x = along W (f.a v) x + f.L x * along W (f.u v) x +
      along W f.L x * f.u v x := by
  have ha := h.diff (h.smooth_a hv) hx
  have hu := h.diff (h.smooth_u hv) hx
  have hL := h.diff h.smooth_L hx
  change fderiv ℝ (f.a v + f.L * f.u v) x (W x) = _
  rw [fderiv_add ha (hL.mul hu), fderiv_mul hL hu]
  simp only [add_apply, smul_apply, smul_eq_mul, along]
  ring

/-- The transformed T row, with the term from T L. -/
theorem Py (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    along f.P (f.y v) x = f.k x * f.d v x -
      f.η x * (f.t x * f.a v x + f.z x * f.d v x) +
      along f.T f.L x * f.u v x + f.errY v H x := by
  rw [h.along_y hv hx, along_P, along_P, along_P, h.R_L hx, h.Ta H hv hx, h.Tu H hv hx,
    Q, η, errY]
  have hρ := (h.rho_pos hx).ne'
  rw [← h.pitch_rho hx]
  field_simp
  ring

theorem Pu (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    along f.P (f.u v) x = -along f.R (f.y v) x / f.ρ x ^ 2 -
      2 * f.pitch x * (f.t x * f.a v x + f.z x * f.d v x) + f.errU v H x := by
  rw [along_P, h.Tu H hv hx, h.along_y hv hx, h.R_L hx, Q, ← h.pitch_rho hx]
  have hρ := (h.rho_pos hx).ne'
  field_simp
  ring

/-- Xu cancels in the transverse row for y. -/
theorem Xy (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    along f.X (f.y v) x = f.ℓ x * (-along f.P (f.d v) x - f.k x * f.a v x +
      f.q x * f.d v x - f.ρ x * H x) + along f.X f.L x * f.u v x + f.errX v H x := by
  rw [h.along_y hv hx, h.Xa H hv hx]
  ring

end Regular
end QS.Meridian
