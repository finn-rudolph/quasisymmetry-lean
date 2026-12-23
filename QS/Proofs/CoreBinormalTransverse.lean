module

public import QS.Proofs.CoreBinormalTransport
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Lib.Vector3

/-! The transverse estimate with variable directions. The lower order commutator terms are bounded
with no sixth derivative of U. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

theorem Regime.L_bound (H : Regime U Γ s I W B K p Ψ o e r c) :
    H.tube.Controlled (dirB (rawL B p) (mainCoeff o e r (varU B K o e))) := by
  intro x hx P ht
  have j := H.jet hx ht
  have hS := H.setting
  have hW := hS.isOpen
  have hX := hS.varU_smooth o e
  have hY := hS.varV_smooth o e
  have hL := rawL_smooth hS
  refine word_bound (j.X.proj hX e) hL (normal_reg o r 5) (List.length_replicate ..)
    (projected_jet hX hL e ?_)
  intro i
  let A := fun z => cross (unitVec i) (B z)
  have hA : ContDiffOn ℝ ∞ A W := contDiffOn_cross contDiffOn_const hS.field_smooth
  have hu := j.u.dir_jet hA
  have hs := contDiffOn_dirB hW hL (j.X i).smooth
  have hf := ht.jet j.u.mem hW hX hY (hs.add hu.smooth) (cross_order hS o e i)
  exact (hf.sub hu).congr hs (.of_forall fun _ => add_sub_cancel_right _ _)

end QS.CoreBinormal
