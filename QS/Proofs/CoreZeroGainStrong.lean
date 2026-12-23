module

public import QS.Proofs.CoreZeroGainMild
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Closure under smooth coefficients of the bounds for two
successive magnetic derivatives. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

structure Strong (r : Run) (n : ℕ) (f : Field) : Prop extends r.Mild n f where
  first : r.Mild 1 (r.d f)

structure Basic (r : Run) (f : Field) : Prop extends r.Strong 0 f where
  second : r.Mild 1 (r.d (r.d f))

variable {r : Run} {f g : Field} {n : ℕ} {X : VF}

namespace Strong

theorem eq (h : r.Strong n f) (s : r.Sm g) (e : r.same f g) : r.Strong n g :=
  ⟨h.toMild.eq s e,h.first.eq (smAct r.frame.sB s) (eq_act e _)⟩

theorem add (h : r.Strong n f) (k : r.Strong n g) : r.Strong n (f+g) :=
  ⟨h.toMild.add k.toMild,(h.first.add k.first).eq (smAct r.frame.sB
    (f := f+g) (h.sm.add k.sm)) fun _ hz => (r.act_add _ h.sm k.sm _ hz).symm⟩

theorem sub (h : r.Strong n f) (k : r.Strong n g) : r.Strong n (f-g) :=
  ⟨h.toMild.sub k.toMild,(h.first.sub k.first).eq (smAct r.frame.sB
    (f := f-g) (h.sm.sub k.sm)) fun _ hz => (r.act_sub _ h.sm k.sm _ hz).symm⟩

theorem asOne (h : r.Strong 0 f) : r.Strong 1 f :=
  ⟨h.toMild.raise (by decide),h.first⟩

theorem mul (h : r.Strong 1 f) (p : r.Sm g) : r.Strong 1 (g*f) :=
  ⟨h.toMild.mul p, ((h.first.mul p).add (h.toMild.mul (smAct r.frame.sB p))).eq
    (smAct r.frame.sB (f := g*f) (p.mul h.sm)) fun _ hz => (r.act_mul _ p h.sm _ hz).symm⟩

theorem times (h : r.Strong 0 f) (p : r.Sm g) : r.Strong 0 (g*f) :=
  ⟨h.toMild.mul p,(h.asOne.mul p).first⟩

end Strong

theorem Mild.strong (h : r.Mild 0 f) : r.Strong 0 f := ⟨h,h.step r.frame.sB⟩

theorem Mild.transport (h : r.Mild 0 f) (k : r.Mild 0 (r.d f)) (s : r.frame.Smooth X) :
    r.Strong 1 (act X f) := by
  refine ⟨h.step s, ((k.step s).add (h.step (r.frame.sBracket r.frame.sB s))).eq
    (smAct r.frame.sB (smAct s h.sm)) ?_⟩
  intro z hz x hx
  exact (sub_eq_iff_eq_add'.mp
    (r.frame.commute r.frame.sB s (r.section_sm h.sm hz) hx)).symm

namespace Basic

theorem firstStrong (h : r.Basic f) : r.Strong 1 (r.d f) := ⟨h.first,h.second⟩

theorem eq (h : r.Basic f) (s : r.Sm g) (e : r.same f g) : r.Basic g :=
  ⟨h.toStrong.eq s e, (h.firstStrong.eq (smAct r.frame.sB s) (eq_act e _)).first⟩

theorem add (h : r.Basic f) (k : r.Basic g) : r.Basic (f+g) :=
  ⟨h.toStrong.add k.toStrong,((h.firstStrong.add k.firstStrong).eq (smAct r.frame.sB
    (f := f+g) (h.sm.add k.sm)) fun _ hz => (r.act_add _ h.sm k.sm _ hz).symm).first⟩

theorem sub (h : r.Basic f) (k : r.Basic g) : r.Basic (f-g) :=
  ⟨h.toStrong.sub k.toStrong,((h.firstStrong.sub k.firstStrong).eq (smAct r.frame.sB
    (f := f-g) (h.sm.sub k.sm)) fun _ hz => (r.act_sub _ h.sm k.sm _ hz).symm).first⟩

theorem mul (h : r.Basic f) (p : r.Sm g) : r.Basic (g*f) :=
  ⟨h.toStrong.times p,(((h.firstStrong.mul p).add (h.asOne.mul (smAct r.frame.sB p))).eq
    (smAct r.frame.sB (f := g*f) (p.mul h.sm)) fun _ hz => (r.act_mul _ p h.sm _ hz).symm).first⟩

end Basic

end Run


end
end QS.CoreZero.Orbit
