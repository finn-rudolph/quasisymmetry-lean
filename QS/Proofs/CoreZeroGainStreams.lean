module

public import QS.Proofs.CoreZeroGainSymbol
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Identify the principal real traces of v and w before taking two
traces of the pressure equation. The w correction has positive sign. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

theorem three_bound : (3:Sig) =O[sweep] (1:Sig) := by
  apply IsBigO.of_bound 3
  exact Eventually.of_forall fun x => by
    change ‖(3:ℝ)‖ ≤ 3*‖(1:ℝ)‖
    norm_num

namespace Run

variable (r : Run)

theorem bM₄ : r.M₄ =O[sweep] (1:Sig) := by
  obtain ⟨C,k⟩ := r.jets_bound 4
  apply IsBigO.of_bound (length (fun _ => C))
  apply Cylinder.whole_period.mpr
  filter_upwards [k] with i hi t _
  change ‖r.mass 4 i‖ ≤ _ * ‖(1:ℝ)‖
  rw [Real.norm_of_nonneg (r.positive _ _),norm_one,mul_one]
  exact Orbit.mono (r.cJets 4 i) continuousOn_const fun v _ => by
    change |r.jets 4 i v| ≤ C
    rw [abs_of_nonneg (r.jets_pos _ _ _)]
    exact hi _

variable {r} {j m : ℕ}

theorem zeroZ (u : r.Harm r.phi j) (l : 1 ≤ m) (e : m+2 ≤ j) :
    Δ (r.z' j) m =O[sweep] r.I j := by
  obtain _|m := m
  · omega
  exact r.div_harm u e

namespace Harmonic

theorem zeroV (h : r.Harmonic j) (l : 1 ≤ m) (e : m+2 ≤ j) :
    Δ (r.v' j) m =O[sweep] r.I j := h.velocity l e

theorem zeroW (h : r.Harmonic j) (l : 2 ≤ m) (e : m+2 ≤ j) :
    Δ (r.w' j) m =O[sweep] r.I j := by
  obtain _|m := m
  · omega
  have a := r.divV_top (j := j) (m := m) (by omega)
  have b := r.divV_top (j := j) (m := m+2) (by omega)
  have p := over_sum a b
  rw [add_add_add_comm] at p
  exact remove_cost (h.velocity (by omega) (by omega)) p

theorem traceV (h : r.Harmonic j) (e : 2 ≤ j) :
    Modulo (r.I j) (Δ (r.v' j) 0) (-(r.κ*r.Z j)) := by
  apply cancel_cost r.force_unit
  rw [sub_neg_eq_add,mul_add,← mul_assoc]
  exact (h.stream e).congr' (by
    filter_upwards [r.A₂_eq] with v hv
    simp only [Pi.mul_apply,Pi.add_apply,hv]
    rfl) (EventuallyEq.refl _ _)

theorem traceW (h : r.Harmonic j) (e : 3 ≤ j) :
    Modulo (r.I j) (Δ (r.w' j) 1) (r.κ*r.Z j) := by
  have q := over_sum (r.divV_top (j := j) (by omega : 0+1 ≤ j))
    (r.divV_top (j := j) (by omega : 2+1 ≤ j))
  rw [add_add_add_comm] at q
  have d := h.traceV (by omega)
  have p : (Δ (r.v' j) 0 + Δ (r.w' j) 1 - (Δ (r.v' j) 0 - -(r.κ*r.Z j))) =O[sweep] r.I j :=
    IsBigO.sub q d
  unfold Modulo
  rwa [show Δ (r.v' j) 0 + Δ (r.w' j) 1 - (Δ (r.v' j) 0 - -(r.κ*r.Z j)) =
    Δ (r.w' j) 1 - r.κ*r.Z j by ring] at p

theorem strain_cycle (h : r.Harmonic j) (e : m+3 ≤ j) :
    (r.strain (r.d' j) m+r.strain (r.d' j) (m+2)) =O[sweep] r.I j := by
  unfold strain
  rw [add_add_add_comm,← mul_add,← mul_add]
  exact (times (h.magnetic m (by omega)) r.boundedAr).add
    (times (h.magnetic (m+1) (by omega)) r.boundedAi)

end Harmonic
end Run

end
end QS.CoreZero.Orbit
