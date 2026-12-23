module

public import QS.Proofs.CoreZeroGainStreams
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Trace the pressure symbol in each of the first two positions.
Harmonic inputs cancel. These tests use only five transverse slots. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {j m : ℕ} {a b q : Sig}

def reduced (r : Run) (j) (q : Sig) (m) :=
  r.G*Δ (r.z' j) m + q*Δ (r.v' j) m + r.Rw*Δ (r.w' j) m +
    r.C*(r.nn*Δ (r.v' j) m+r.nl*Δ (r.w' j) m+r.ln*Δ (r.v' j) (m+1)+
      r.ll*Δ (r.w' j) (m+1))

namespace Symbol

theorem boundQ (s : r.Symbol j a b q) : q =O[sweep] (1:Sig) :=
  s.small.trans (over_sum r.bS r.bM₄)

theorem boundA (s : r.Symbol j a b q) : a =O[sweep] (1:Sig) :=
  (fstW a (-b)).trans ((pack_size _ _).2.trans s.diag.1)

theorem boundB (s : r.Symbol j a b q) : b =O[sweep] (1:Sig) := by
  apply cost_neg
  rw [zero_sub]
  exact (sndW a (-b)).trans ((pack_size _ _).2.trans s.diag.1)

theorem reduce (s : r.Symbol j a b q) (h : r.Harmonic j) (u : 5 ≤ j) (l : m ≤ 1) :
    r.reduced j q m =O[sweep] r.I j := by
  have p := over_sum (s.row m (by omega)) (s.row (m+2) (by omega))
  have q₁ := times (zeroZ h.pressure (m := m+2) (by omega) (by omega)) r.boundedG
  have q₂ := times (h.zeroV (m := m+2) (by omega) (by omega)) s.boundQ
  have q₃ := times (h.zeroW (m := m+2) (by omega) (by omega)) r.boundedRw
  have q₄ := times (h.strain_cycle (m := m) (by omega)) three_bound
  have q₅ := times (h.pressure m (by omega)) s.boundA
  have q₆ := times (h.pressure (m+1) (by omega)) s.boundB
  have e := over_sum (over_sum (over_sum q₁ q₂) q₃)
    (over_sum q₅ q₆)
  refine (Modulo.of_eq ?_).merge (show _ from IsBigO.sub (over_sum p q₄) e)
  funext v
  simp only [reduced,symbol,contraction,Δ,u',v',w',z',Pi.add_apply,Pi.mul_apply,
    Pi.sub_apply,Nat.add_assoc,Nat.reduceAdd]
  ring

theorem real₁ (s : r.Symbol j a b q) (h : r.Harmonic j) (u : 5 ≤ j) :
    (r.κ^2*r.Z j) =O[sweep] r.I j := by
  have a := Modulo.zero (zeroZ h.pressure (m := 1) (by decide) (by omega))
  have b := Modulo.zero (h.zeroV (m := 1) (by decide) (by omega))
  have c := h.traceW (by omega)
  have d := Modulo.zero (h.zeroV (m := 2) (by decide) (by omega))
  have e := Modulo.zero (h.zeroW (m := 2) (by decide) (by omega))
  have t := (((a.mul r.boundedG).add (b.mul s.boundQ)).add (c.mul r.boundedRw)).add
    (((((b.mul r.boundedNN).add (c.mul r.boundedNL)).add (d.mul r.boundedLN)).add
      (e.mul r.boundedLL)).mul r.force_unit.1)
  apply cancel_cost r.force_unit
  exact (t.symm.shift (by unfold Rw C; ring)).merge (s.reduce h u le_rfl)

theorem real₀ (s : r.Symbol j a b q) (h : r.Harmonic j) (u : 5 ≤ j) :
    (r.C*r.κ*r.raw j + r.G*r.Z j - (q + r.C*r.ar)*(r.κ*r.Z j)) =O[sweep] r.I j := by
  have a : Modulo (r.I j) (Δ (r.z' j) 0) (r.Z j) :=
    Modulo.of_eq (r.traceZ j).symm
  have b := h.traceV (by omega)
  have c : Modulo (r.I j) (Δ (r.w' j) 0) (r.raw j) := Modulo.refl _
  have d := Modulo.zero (h.zeroV (m := 1) (by decide) (by omega))
  have e := h.traceW (by omega)
  have t := (((a.mul r.boundedG).add (b.mul s.boundQ)).add (c.mul r.boundedRw)).add
    (((((b.mul r.boundedNN).add (c.mul r.boundedNL)).add (d.mul r.boundedLN)).add
      (e.mul r.boundedLL)).mul r.force_unit.1)
  exact (t.symm.shift (by unfold Rw C ar; ring)).merge (s.reduce h u (Nat.zero_le 1))

end Symbol
end Run

end
end QS.CoreZero.Orbit
