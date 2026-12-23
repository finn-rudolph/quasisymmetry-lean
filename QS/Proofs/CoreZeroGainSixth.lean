module

public import QS.Proofs.CoreZeroGainSixthTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The sixth pressure identity at all four needed slots. The
diagonal is shared between the slots and bounded away from zero. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {a b : RF} {n m : ℕ}

theorem twice_symbol (j m : ℕ) (a b : RF) :
    2*r.traceSum j m - 0 + 2*(r.here r.c*r.contraction j m) -
      6*r.strain (r.top (r.d r.phi) j) m + 2*(r.here r.pivot*r.top r.phi j m) -
      (r.here a*r.top r.phi j m + r.here b*r.top r.phi j (m+1)) =
    2*r.symbol j (r.corrected a) (r.correction b) r.Qv m := by
  unfold symbol traceSum C u' d' corrected correction
  have h (x y : Sig) : 2*(half*x*y) = x*y := by rw [← mul_assoc,← mul_assoc,doubleHalf,one_mul]
  rw [show (r.here r.pivot-half*r.here a)*r.top r.phi j m +
    -(half*r.here b)*r.top r.phi j (m+1) =
    r.here r.pivot*r.top r.phi j m - (half*r.here a*r.top r.phi j m +
      half*r.here b*r.top r.phi j (m+1)) by ring]
  have u := h (r.here a) (r.top r.phi j m)
  have v := h (r.here b) (r.top r.phi j (m+1))
  rw [← u,← v] -- isolate the two subtracted terms
  ring

theorem columnSix (p : r.Vanish a) (q : r.Vanish b) (l : m ≤ n) (t : r.Harmonic (n+2)) :
    r.Column n m (r.coreRow-r.diag a b)
      (2*r.symbol (n+2) (r.corrected a) (r.correction b) r.Qv m) := by
  have i := (r.accelColumn l).sub (r.exColumn l)
  have v := ((r.velColumn l).mul r.sC).two
  have d := (r.stressColumn r.ordDU t.magnetic l).six
  have k := ((Column.xx r.ordU l).mul r.sPivot).two
  have h := ((Column.xx r.ordU l).mul p.sm).add ((Column.xy r.ordU l).mul q.sm)
  exact ((((i.add v).sub d).add k).sub h).eq (r.twice_symbol _ _ _ _)

variable {r}

theorem Relation.sixth (e : r.Relation) (j) (l : 5 ≤ j) : r.Sixth j := by
  obtain ⟨a,b,p,q,h⟩ := e
  intro u
  refine ⟨_,_,r.Qv,diagUnit p q,r.costC,?_⟩
  intro m k
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  have t := (r.columnSix p q (m := m) (by omega) u).use h
  have w := times t half_bound
  rw [← mul_assoc,mul_comm half, doubleHalf,one_mul] at w
  exact w

end Run


end
end QS.CoreZero.Orbit
