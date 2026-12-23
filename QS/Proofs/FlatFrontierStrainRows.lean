module

public import QS.Proofs.FlatFrontierStrainTerms
import QS.Proofs.ZeroJoinMeridianStrain
import Mathlib.Tactic.Ring

/-! The four physical strain rows, before pulling the sources along G.
The right hand sides retain the actual quadratic remainders. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {n : ℤ} (hn : n ≠ 0)
    {G : E3 → E3} (hG : d.IsLevelMap ε G)

include hn

theorem py_eq (h : Quad d (remY d)) :
    s.P n (s.y0 n) = s.k*s.d0 n - (s.geo 0).η*
      (s.t*(s.y0 n-(s.geo 0).L*s.u0 n)+s.z*s.d0 n) +
      s.T (s.geo 0).L*s.u0 n + (s.Q*s.rawSigma n+s.harmonic h.smooth n) := by
  have ht := (s.project_tz n).scale (inv_η s.valid) (v := (s.geo 0).η) (fun _ h => s.read_eta h)
  have he := ((s.project_sigma n).mul (inv_qY s.valid)).add (s.project h.smooth n)
  have hd := (s.project_d n).mul (inv_k s.valid)
  apply ((s.project_y n).P hn).eq (((hd.sub ht).add (s.project_TL n)).add he)
  intro x hx
  dsimp only
  rw [s.valid.regular.Py d.source (smooth_v s.valid) hx,split_Y s.valid hx]

theorem pu_eq (h : Quad d (remU d)) :
    s.P n (s.u0 n) = s.g.B*(s.iz n*s.y0 n) - (2*s.omega)*
      (s.t*(s.y0 n-(s.geo 0).L*s.u0 n)+s.z*s.d0 n) +
      (s.harmonic h.smooth n-s.omega*s.rawSigma n) := by
  have hB := ((s.project_y n).R hn).scale (inv_rho_sq s.valid).neg (v := s.g.B)
    (fun _ hy => s.read_B hy)
  have ht := (s.project_tz n).scale ((Invariant.const 2).mul (inv_ω s.valid)) (v := 2*s.omega)
    (fun _ hy => by rw [map_mul,map_ofNat,s.read_ω,Complex.ofReal_mul,Complex.ofReal_ofNat])
  have hs := (s.project_sigma n).scale (inv_ω s.valid) (v := s.omega) (fun _ hy => s.read_ω hy)
  apply ((s.project_u n).P hn).eq ((hB.sub ht).add ((s.project h.smooth n).sub hs))
  intro x hx
  dsimp only
  rw [s.valid.regular.Pu d.source (smooth_v s.valid) hx,split_U s.valid hx,div_eq_mul_inv]
  ring

theorem xy_eq (h : Quad d (remX d)) :
    s.X (s.y0 n) = s.bi*s.ρi*
      (-s.e0 n - s.k*(s.y0 n-(s.geo 0).L*s.u0 n)+s.q*s.d0 n-s.ρ*s.rawH n) +
      s.X (s.geo 0).L*s.u0 n + s.harmonic h.smooth n := by
  have hk := ((s.project_d n).P hn).neg.sub ((s.project_a n).mul (inv_k s.valid))
  have hq := (hk.add ((s.project_d n).mul (inv_q s.valid))).sub
    ((s.project_h n).mul (inv_rho s.valid))
  have hl := hq.scale (inv_ell s.valid) (v := s.bi*s.ρi) (fun _ hy => s.ell hy)
  apply (s.project_y n).X.eq ((hl.add (s.project_XL n)).add (s.project h.smooth n))
  intro x hx
  dsimp only
  rw [s.valid.regular.Xy d.source (smooth_v s.valid) hx,split_X s.valid hx]

theorem xd_eq (h : Quad d (remT d)) :
    s.X (s.d0 n) = s.g.c*
      (s.q*(s.y0 n-(s.geo 0).L*s.u0 n) +
        (1+(s.geo 0).η)*(s.t*(s.y0 n-(s.geo 0).L*s.u0 n)+s.z*s.d0 n+s.iz n*s.u0 n) -
        s.Q*s.rawSigma n + s.harmonic h.smooth n) := by
  have ht := ((s.project_tz n).add ((s.project_u n).R hn)).scale
    ((Invariant.const 1).add (inv_η s.valid)) (v := 1+(s.geo 0).η)
      (fun _ hy => by rw [map_add,map_one,s.read_eta,Complex.ofReal_add,Complex.ofReal_one])
  have hq := ((s.project_a n).mul (inv_q s.valid)).add ht
  have hs := (hq.sub ((s.project_sigma n).mul (inv_qY s.valid))).add (s.project h.smooth n)
  apply (s.project_d n).X.eq (hs.scale (inv_ell s.valid).neg (v := s.g.c)
    (fun _ hy => by rw [s.read_c,Complex.ofReal_neg]))
  intro x hx
  dsimp only
  rw [normal_D s.valid hx,Meridian.Q,qY,qT]
  ring

theorem phi1_eq (h : Quad d (remY d)) :
    s.phi1 n = s.harmonic h.smooth n + s.Q*s.rawSigma n := by
  rw [phi1,s.py_eq hn h,s.ga_eq]
  rw [show s.g.α = -(s.geo 0).η*s.t from rfl,show s.g.β = s.k-(s.geo 0).η*s.z from rfl]
  ring

theorem phi2_eq (h : Quad d (remU d)) :
    s.phi2 n = s.harmonic h.smooth n - s.omega*s.rawSigma n := by
  rw [phi2,s.pu_eq hn h,show s.g.pd = -2*s.omega*s.z from rfl,
    show s.g.pu = 2*(s.geo 0).η*s.t from rfl,show s.g.py = -2*s.omega*s.t from rfl,s.eta_eq]
  ring

theorem phi3_eq (h : Quad d (remX d)) :
    s.phi3 hG n = s.harmonic h.smooth n - s.g.δ*(s.h0 hG n-s.rawH n) := by
  rw [phi3,s.xy_eq hn h,s.delta_eq,show s.g.c = -(s.bi*s.ρi) from rfl,
    show s.g.jd = s.bi*s.ρi*s.q from rfl,show s.g.jy = -(s.bi*s.ρi)*s.k from rfl,
    show s.g.ju = s.X (s.geo 0).L+s.bi*s.ρi*s.k*(s.geo 0).L from rfl]
  ring

theorem phi4_eq (h : Quad d (remT d)) :
    s.phi4 n = s.g.c*s.harmonic h.smooth n + s.halfF*s.rawSigma n := by
  rw [phi4,s.xd_eq hn h,s.halfF_eq,show s.g.c = -(s.bi*s.ρi) from rfl,
    show s.g.ld = -(s.bi*s.ρi)*(1+(s.geo 0).η)*s.z from rfl,
    show s.g.lu = s.bi*s.ρi*(s.q+(1+(s.geo 0).η)*s.t)*(s.geo 0).L from rfl,
    show s.g.ly = -(s.bi*s.ρi)*(s.q+(1+(s.geo 0).η)*s.t) from rfl,
    show s.g.f = -(s.bi*s.ρi)*(1+(s.geo 0).η) from rfl]
  ring

end QS.FrontierRows.Strip
