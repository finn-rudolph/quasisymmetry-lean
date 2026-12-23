module

public import QS.Proofs.FlatFrontierReadSigma
public import QS.Proofs.FlatFrontierPrincipalTerms
import QS.Proofs.FlatFrontierRowElim
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the exact constraint on each open component and identify its normalized remainder,
including the T derivative of the pole. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {r : ℝ} {J : Set ℝ} (hJ : d.IsSlopeComponent ε k J r)
    {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ J)

private theorem normalize (μ t b q g d u w x h v z f j l : ℂ)
    (hm : μ ≠ 0) (he : t^2*b=μ⁻¹) :
    μ^2*((q*g+t*b*(t*(d*b+u*w+ -(h*v)+t^2*b*z)))*f +
      (t*b*(t*x)*(j/μ) + q*(l/μ^2))) =
    q*g*μ^2*f + q*l + x*j + μ*(d*b+u*w-h*v)*f + z*f := by
  rw [he,show t*b*(t*(d*b+u*w+ -(h*v)+μ⁻¹*z)) =
      t^2*b*(d*b+u*w+ -(h*v)+μ⁻¹*z) by ring,
      show t*b*(t*x) = t^2*b*x by ring,he]
  field_simp
  ring

include hn

theorem srcB_eq (r : ℝ) (θ γ : Plane → ℝ) (hx : y.1 ∈ Icc 0 ε) :
    let a := s.ev y hx
    let z := (param r n,y)
    let f := d.sigmaMode G n
    let μ := modeMu r n
    let q := (slopeQ d y:ℂ)
    powV r n 0 * ((s.input hG θ γ).B s.system d θ γ 0 z ⬝ᵥ d.obsV G r n y) =
      q*slopeG d θ γ (direction r) y*μ^2*f y + q*chartX (chartX f) y +
      a (s.lowerX1 hG)*chartX f y +
      μ*(a s.lowerD1*(direction r).2+a s.lowerP1*pole d θ γ z-
        a s.halfF*meriv d (pole d θ γ) z)*f y + a (s.lower0 hG)*f y := by
  simp [powV,Input.B,blend,leadN,Input.rem,input,srcB,paramCf,s.read _ hx,obsV,
    dotProduct,Fin.sum_univ_succ,param]
  exact normalize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mu_ne _ hn)
    (eq_inv_of_mul_eq_one_left (freq_mu r hn))

omit hn in
theorem iz_mu (r : ℝ) (hx : y.1 ∈ Icc 0 ε) :
    s.ev y hx (s.iz n) = modeMu r n * (direction r).2 := by
  have hb := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  simp [s.read_iz,modeMu,direction]
  field_simp

include hk hθ hJ hy

theorem pure_constraint :
    powV r n 0 * ((s.input hG θ γ).B s.system d θ γ 0 (param r n,y) ⬝ᵥ d.obsV G r n y) =
      s.ev y (hJ.mem_strip hy) (s.cSrc n (s.pure hG)) := by
  have hx := hJ.mem_strip hy
  rw [s.srcB_eq hG hn r θ γ hx,s.pureC]
  simp only [map_add,map_sub,map_mul,map_pow,s.iz_mu r hx,s.read_sigma,s.read_Xsig,
    s.read_XXsig,s.read_Psig hG hk hθ hJ hy,s.read_PPsig hG hk hθ hJ hn hy,s.principal_E]
  have hg := s.principal_G hx θ γ (param r n)
  simp only [map_mul,param] at hg
  simp only [param]
  rw [← hg]
  ring

end QS.FrontierRows.Strip
