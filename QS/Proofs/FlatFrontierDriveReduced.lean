module

public import QS.Proofs.FlatFrontierDriveFast
public import QS.Proofs.FlatFrontierDriveConstraint
import Mathlib.Tactic.LinearCombination

/-! Drop Hw on matching components and apply the exact pure source
constraint. This proves both quadratic bounds required before iteration. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hk hθ

theorem drive_reduced (h : s.Driving hG) (hC : FlatFrontierEstimates)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (hJ2 : IsodynamicJoinShear) :
    ReducedBase (s.input hG θ γ) s.system d ε G k θ γ := by
  refine ⟨s.drive_fast hG hk hθ h hC hj,?_⟩
  have hp := positive_slopes d ε k
  have hf := s.reduced_forces hG hk hθ hC hj h
  have hs : Err d (slopes d ε k) 2
      (fun _ n => s.rep (s.cSrc n (s.measured hG-s.pure hG))) := smallC hp hf
  apply (hs.neg.sub (err_HW s.valid hG hC hj hJ2)).congr
  refine Eventually.of_forall fun _ r n hn y hy _ => ?_
  obtain ⟨J,hJ,hx⟩ := hy
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hJ.open'.mem_nhds hx)] with z hz
  have hz' : z.1 ∈ J := hz
  have hu := hJ.mem_strip hz'
  have he := congrArg (s.ev z hu) (s.C_eq hG n)
  rw [map_add,map_add,map_mul,s.read_w,s.read_H,map_zero] at he
  change modeRoot n ^ 5 * (s.system.C (freq n,z) ⬝ᵥ d.obsU G n z) +
    powV r n 0 * ((s.input hG θ γ).B s.system d θ γ 0 (param r n,z) ⬝ᵥ d.obsV G r n z) =
    -(s.rep _ z) - HField d z * wField d G n z
  rw [s.pure_constraint hG hk hθ hJ hn hz',s.constr hG hn hu,s.read _ hu,
    s.cSrc_sub,s.measuredC,map_sub]
  change HField d z * wField d G n z + _ + _ = 0 at he
  linear_combination he

end QS.FrontierRows.Strip
