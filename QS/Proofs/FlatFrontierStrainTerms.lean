module

public import QS.Proofs.FlatFrontierHarmonic
import QS.Proofs.FlatFrontierPrincipalTerms
import QS.Proofs.ZeroJoinMeridianComponents
import Mathlib.Tactic.LinearCombination

/-! Basic fields and coefficients for the four physical strain rows. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) (n : ℤ)

noncomputable section

def rawSigma := s.harmonic (s.valid.sigma_smooth.mono (reg_sub s.valid)) n
def rawH := s.harmonic (s.valid.source_smooth.mono (reg_sub s.valid)) n

theorem project_sigma : s.Harmonic n d.sigmaA (s.rawSigma n) :=
  s.project (s.valid.sigma_smooth.mono (reg_sub s.valid)) n

theorem project_h : s.Harmonic n d.source (s.rawH n) :=
  s.project (s.valid.source_smooth.mono (reg_sub s.valid)) n

theorem project_y : s.Harmonic n (d.frame.y d.departure) (s.y0 n) :=
  s.project (s.valid.regular.smooth_y (smooth_v s.valid)) n

theorem project_u : s.Harmonic n (d.frame.u d.departure) (s.u0 n) :=
  s.project (s.valid.regular.smooth_u (smooth_v s.valid)) n

theorem project_d : s.Harmonic n (d.frame.d d.departure) (s.d0 n) :=
  s.project (s.valid.regular.smooth_d (smooth_v s.valid)) n

theorem project_a : s.Harmonic n (d.frame.a d.departure) (s.y0 n-(s.geo 0).L*s.u0 n) := by
  have hu := (s.project_u n).scale (inv_L s.valid) (v := (s.geo 0).L) (fun _ h => s.read_L h)
  simpa only [Meridian.y,add_sub_cancel_right] using (s.project_y n).sub hu

theorem project_tz : s.Harmonic n
    (fun x => d.frame.t x * d.frame.a d.departure x + d.frame.z x * d.frame.d d.departure x)
    (s.t*(s.y0 n-(s.geo 0).L*s.u0 n)+s.z*s.d0 n) :=
  ((s.project_a n).mul (inv_t s.valid)).add ((s.project_d n).mul (inv_z s.valid))

theorem project_TL : s.Harmonic n
    (fun x => Meridian.along d.frame.T d.frame.L x * d.frame.u d.departure x)
    (s.T (s.geo 0).L * s.u0 n) := by
  apply (s.project_u n).scale (inv_TL s.valid)
  intro y hy
  rw [s.L_eq,s.atom_T]

theorem project_XL : s.Harmonic n
    (fun x => Meridian.along d.frame.X d.frame.L x * d.frame.u d.departure x)
    (s.X (s.geo 0).L * s.u0 n) := by
  apply (s.project_u n).scale (inv_XL s.valid)
  intro y hy
  rw [s.L_eq,s.atom_X]

theorem eta_eq : (s.geo 0).η = s.omega * (s.geo 0).L := by
  change s.A^2*s.bi^2*s.ρi^2 = s.A*s.bi*s.ρi^2*(s.A*s.bi)
  ring

theorem delta_eq : s.g.δ = -(s.bi*s.ρi)*s.ρ := by
  have hr : s.ρ*s.ρi = 1 := (s.geo 0).ρinv
  change -s.bi = _
  linear_combination s.bi * hr

theorem TL_eq : s.T (s.geo 0).L = (s.q+s.t)*(s.geo 0).L := by
  have hb : s.T s.bi = (s.q+s.t)*s.bi := (s.geo 0).Tbi
  change s.T (s.A*s.bi) = _*(s.A*s.bi)
  rw [s.Tmul,s.TA,hb]
  ring

theorem ga_eq : s.g.ga = s.T (s.geo 0).L + (s.geo 0).η*s.t*(s.geo 0).L := by
  rw [s.TL_eq]
  have hr : s.ρ*s.ρi = 1 := (s.geo 0).ρinv
  change s.A*(-s.ρ*(s.q+(1+(s.geo 0).η)*s.t))*(-(s.bi*s.ρi)) =
    (s.q+s.t)*(s.A*s.bi)+(s.geo 0).η*s.t*(s.A*s.bi)
  linear_combination s.A*s.bi*(s.q+(1+(s.geo 0).η)*s.t) * hr

theorem halfF_eq : s.halfF = s.bi*s.ρi*s.Q := by
  refine s.ext fun _ hy => ?_
  rw [s.read_halfF,map_mul,s.ell,s.read_Q]
  ring

end
end QS.FrontierRows.Strip
