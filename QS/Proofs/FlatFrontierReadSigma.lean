module

public import QS.Proofs.FlatFrontierInputMatrix
import Mathlib.Tactic.Ring

/-! Evaluate Xσ, X²σ, Pσ and P²σ in the algebra. Only the latter two formulas need the actual
slope. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {r : ℝ} {J : Set ℝ} (hJ : d.IsSlopeComponent ε k J r)
    {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ J)

theorem read_Xsig (n : ℤ) (hx : y.1 ∈ Icc 0 ε) :
    s.ev y hx (s.X (s.sig hG n)) = chartX (d.sigmaMode G n) y :=
  s.read_X _ _

theorem read_XXsig (n : ℤ) (hx : y.1 ∈ Icc 0 ε) :
    s.ev y hx (s.X (s.X (s.sig hG n))) = chartX (chartX (d.sigmaMode G n)) y := by
  rw [sig,s.X_name,s.read_X]
  rfl

include hk hθ

theorem read_Psig (n : ℤ) :
    s.ev y (hJ.mem_strip hy) (s.P n (s.sig hG n)) =
      modeMu r n * pole d θ γ (param r n,y) * d.sigmaMode G n y := by
  rw [sig,s.read_P]
  exact P_sigma s.valid hG hk hθ hJ hy n

include hn

theorem read_PPsig :
    let z := (param r n,y)
    s.ev y (hJ.mem_strip hy) (s.P n (s.P n (s.sig hG n))) =
      (modeMu r n * meriv d (pole d θ γ) z +
        modeMu r n^2 * pole d θ γ z^2) * d.sigmaMode G n y := by
  let f := d.sigmaMode G n
  let b := fun u => pole d θ γ (param r n,u)
  have he (m : ℝ) : adv d n f (y.1,m) = modeMu r n * (b (y.1,m)*f (y.1,m)) := by
    rw [P_sigma s.valid hG hk hθ hJ (y := (y.1,m)) hy n,mul_assoc]
  have hh : adv d n (adv d n f) y = adv d n (fun u => modeMu r n * (b u*f u)) y := by
    change (FlatFixed.scale d y)⁻¹ * dm (adv d n f) y + rot d n y*adv d n f (y.1,y.2) = _
    rw [he y.2,dm,show (fun m => adv d n f (y.1,m)) = _ from funext he]
    rfl
  have hb := (s.symPole hG hk hθ).slice (param_mem r hn) (hJ.mem_strip hy)
  have hf : SmoothPeriod ε d.L f := pulled_period s.valid hG s.valid.sigma_smooth _
  rw [P_const,P_times d n hb (hf.smooth _ (hJ.mem_strip hy)),P_sigma s.valid hG hk hθ hJ hy n] at hh
  dsimp only
  rw [sig,s.P_name,s.read_P]
  change adv d n (adv d n f) y = _
  rw [hh]
  simp only [meriv,f]
  ring

end QS.FrontierRows.Strip
