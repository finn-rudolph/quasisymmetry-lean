module

public import QS.Proofs.CoreZeroGainCorners
public import QS.Proofs.CoreZeroGainColumn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The fifth pressure equation, uniformly in the fixed fit and phase, including the two real
slots. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {n m : ℕ} {f : Field}

theorem stressColumn (p : r.Order 0 f) (q : r.Harm f (n+2)) (l : m ≤ n) :
    r.Column n m (r.stress f) (r.strain (r.top f (n+2)) m) := by
  have h := (((((Column.xx p l).mul r.sα).add ((Column.xy p l).mul r.sβ)).add
    ((Column.yx p l).mul r.sδ)).add ((Column.yy p l).mul r.sε))
  apply h.alter
  have v := times (q m (by omega)) r.boundedLL
  change Modulo _ (r.nn*r.top f (n+2) m+r.nl*r.top f (n+2) (m+1)+
    r.ln*r.top f (n+2) (m+1)+r.ll*r.top f (n+2) (m+2)) _
  unfold Modulo strain ar ai
  exact (Modulo.of_eq (by ring)).merge v

theorem four_bound : (4:Sig) =O[sweep] (1:Sig) := by
  apply IsBigO.of_bound 4
  exact Eventually.of_forall fun _ => by change ‖(4:ℝ)‖ ≤ 4*‖(1:ℝ)‖; norm_num

theorem four_smooth : r.Sm (4:Field) := contDiffOn_const (c := (4:ℝ))

theorem fifth (j) : r.Fifth j := by
  intro m e
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  have l : m ≤ n := by omega
  have h := r.stressColumn r.ordU (r.harmonicU _) l
  have k := r.lapRate.modulo (r.smLap r.ordDU.sm) (h.ord.mul r.four_smooth).sm l
  have a := top_mul l (h.ord.below n) r.four_smooth
  exact (lap_top r.ordDU l).symm.trans (k.trans (a.trans (h.value.mul four_bound)))

end Run


end
end QS.CoreZero.Orbit
