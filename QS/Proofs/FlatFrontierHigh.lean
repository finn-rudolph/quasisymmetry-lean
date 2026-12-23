module

public import QS.Proofs.FlatFrontierSum
public import QS.Statements.IsodynamicJoinGeometry
public import QS.Statements.IsodynamicJoinShear
public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierFullInput
import QS.Proofs.FlatFrontierFullTests
import QS.Proofs.FlatFrontierSourceGain
import QS.Proofs.FlatFrontierRowInput

/-! High modes at a flat frontier.

* The level map and the phase construction give a common strip, a marking and lifts of both
  angles.
* `FrontierRows.primitive_rows` gives the initial transport and constraint
  for both systems. Iteration with the slow column dropped gives seven rows.
  At two meridian points off the turns, the eliminated equations and their
  transverse derivatives control the sources (`FrontierSeq.sources_gain`).
* Iteration with the slow column retained gives six rows. A dominant slow
  mode would contradict the shear at a periodic critical point
  (`FrontierOrbit.rotation`).
* `FrontierSeq.high_sum` restores arbitrary decay in the mode number and
  passes from the frame components to all Cartesian components on each level. -/

public section

namespace QS.FlatFrontierProof

open FlatCollar FlatFrontierComponents FlatFrontierLevel FrontierOrbit FrontierRows FrontierSeq

theorem high (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (d : FlatCollar) (hv : d.Valid)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) : d.HighModes := by
  obtain ⟨ε,G,hG⟩ := exists_levelMap hC d hv hj
  obtain ⟨k,hk⟩ := exists_complement hv
  obtain ⟨θ,γ,hθ⟩ := exists_angleLift hv hG hk
  obtain ⟨c⟩ := FlatFixed.shell_exists hv hJ1 hC hj hG
  obtain ⟨η,U,hu,hp,hj'⟩ := exists_model hC hJ2 hv hj hG hk hθ
  obtain ⟨hσ,hh⟩ := sources_gain hJ1 hJ2 hC hv hj hG hk hθ hu hp (hj' hJ1)
  obtain ⟨W,s,M,hw,hb,hf⟩ := exists_full hC hJ2 hv hj hG hk hθ hσ hh
  have ha := prepare (S := alignment d k θ γ) hv c hC hj ⟨hG.width,hG.le_width⟩
    (fun n _ => U_period hv hG n) (W_period hv hG) hb (driven hv hG hw hC hj hh hf)
  exact high_sum hC hv hj (rotation hv ha (aligned hv hG hk hθ) hG.width
    (shear_bound hv hG hk hθ hJ2 hj))

end QS.FlatFrontierProof
