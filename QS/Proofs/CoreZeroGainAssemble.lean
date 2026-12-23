module

public import QS.Proofs.CoreZeroGainBridge
public import QS.Proofs.CoreZeroGainReal
public import QS.Proofs.CoreZeroGainSecond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Complete the gain from the local pressure equations in degrees
5 through 17. Everything else, including the traced transport of W,
is independent of how those equations are proved. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Pressure (r : Run) : Prop where
  lap : ∀ j, 5 ≤ j → j ≤ 17 → r.Harm (r.d r.phi) j
  pair : ∀ j, 5 ≤ j → j ≤ 17 → r.Harmonic j → r.Response j
  real : ∀ j, 5 ≤ j → j ≤ 17 → r.Complete j → r.RealRows j
  next : ∀ j, 5 ≤ j → j ≤ 16 → r.Complete j → r.Complete (j+1) →
    Soft (r.pairV j) (r.orderCost j) (r.J j)

namespace Pressure

variable {r : Run} (p : r.Pressure) {j : ℕ}

include p

theorem build (l : 5 ≤ j) (u : j ≤ 17) : r.Complete j := by
  have h : r.Harmonic j := ⟨r.harmonicU j,p.lap j l u⟩
  exact ⟨l,h,p.pair j l u h⟩

theorem rows (l : 5 ≤ j) (u : j ≤ 17) : r.Local j := by
  have h := p.build l u
  have a := p.real _ l u h
  exact ⟨h.full,r.square (by omega) h.h.cycle h.response,
    a.trace (by omega),a.sequence (by omega),r.first (r.harmonicU _) (by omega)⟩

theorem extra (l : 5 ≤ j) (u : j ≤ 16) : r.Extra j := by
  have h := p.build l (by omega)
  have k := p.build (j := j+1) (by omega) (by omega)
  exact ⟨h.second k.h,r.lifting (by omega) h.h.cycle h.response k.response (p.next _ l u h k)⟩

end Pressure

theorem gain {b : Background} {W} (hw : b.Ready W) (hs : b.SmallFit W)
    (p : ∀ r : Run, r.Pressure) : b.HighModes W := by
  intro z hz
  let r : Run := ⟨b,W,hw,hs,z,hz⟩
  exact finish (r := r) (fun _ => (p r).rows) (fun _ => (p r).extra)

end Run

end
end QS.CoreZero.Orbit
