module

public import QS.Proofs.CoreZeroGainContract
public import QS.Proofs.CoreZeroGainDiagonal
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Extract the principal harmonic equation and the two real
conditions from the same second-order pressure symbol. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {j m : ℕ} {a b q : Sig}

theorem readReal (s : r.Symbol j a b q) (h : r.Harmonic j) (u : 5 ≤ j) :
    r.RealRows j := by
  have e := s.real₀ h u
  have w : r.ar =O[sweep] r.S := r.smallNN.sub r.smallLL
  have k := over_sum s.small ((times w r.force_unit.1).trans (left r.pS r.pM))
  have z := r.bZ (j := j) (by omega)
  have t := prod k (prod (isBigO_refl r.κ sweep) z)
  rw [add_mul r.S r.M₄,← mul_assoc r.S r.κ,mul_comm r.S r.κ] at t
  have d := (times' (r.M_real j) (times (r.bJ j) r.bκ))
  exact ⟨s.real₁ h u, parts (e.trans (r.I_real _)) (extend_sum (r.κ_real _) d t)⟩

theorem contraction_eq (h : r.Harmonic j) (p : 2 ≤ m) (l : m+1 ≤ j) :
    Modulo (r.I j) (r.contraction j m) (r.strain (r.v' j) m) := by
  obtain _|m := m
  · omega
  have d := h.zeroV (m := m) (by omega) l
  have e : Modulo (r.I j) (r.w' j (m+1)) (r.v' j (m+1+1)) := by
    have k := r.divV_top (m := m) (j := j) (by omega)
    have z : (r.v' j m+r.w' j (m+1)-(r.v' j m+r.v' j (m+2))) =O[sweep] r.I j :=
      IsBigO.sub k d
    rwa [add_sub_add_left_eq_sub] at z
  have f : (r.w' j (m+1+1)+r.v' j (m+1)) =O[sweep] r.I j := by
    rw [add_comm]
    exact r.divV_top l
  unfold Modulo
  exact (Modulo.of_eq (by unfold contraction strain ar ai; ring)).merge
    (over_sum (times e r.boundedNL) (times f r.boundedLL))

theorem Symbol.pair (s : r.Symbol j a b q) (h : r.Harmonic j) (t : r.Tested j)
    (p : 2 ≤ m) (l : m ≤ 3) :
    (a*r.u' j m+b*r.u' j (m+1)-2*r.C*r.strain (r.v' j) m) =O[sweep] r.I j := by
  have e : m+2 ≤ j := by have := t.high; omega
  have z := times (zeroZ h.pressure (by omega) e) r.boundedG
  have v := times (h.zeroV (by omega) e) s.boundQ
  have w := times (h.zeroW p e) r.boundedRw
  have c := (contraction_eq h p (by omega)).mul r.force_unit.1
  have d := (t.sd (by omega : 1 ≤ m) (by omega)).mul three_bound
  have k := (((Modulo.zero (over_sum (over_sum z v) w)).add c).sub d).add
    (Modulo.refl (a*r.u' j m+b*r.u' j (m+1)))
  exact (k.symm.shift (by unfold C; ring)).merge (s.row m l)

end Run

end
end QS.CoreZero.Orbit
