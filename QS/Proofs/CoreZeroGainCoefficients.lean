module

public import QS.Proofs.CoreZeroGainFrameRows
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Transverse derivatives of B and connection coefficients. The
antisymmetric frame rotation cancels in the divergence identity. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {X Y : VF}

def α := dot r.N (D r.N r.b.B)
def β := dot r.N (D r.L r.b.B)
def δ := dot r.L (D r.N r.b.B)
def ε := dot r.L (D r.L r.b.B)
def BN := bracket r.b.B r.N
def BL := bracket r.b.B r.L
def SX := r.flow r.frame.T r.N*r.p₁-r.timePart r.BN-r.sourceX
def SY := -r.timePart r.BL-r.sourceY
def SZ := r.flow r.frame.T r.N*r.p₂

theorem sα : r.frame.Smooth r.α := r.frame.prod r.frame.sN (r.frame.dir r.frame.sB r.frame.sN)
theorem sβ : r.frame.Smooth r.β := r.frame.prod r.frame.sN (r.frame.dir r.frame.sB r.frame.sL)
theorem sδ : r.frame.Smooth r.δ := r.frame.prod r.frame.sL (r.frame.dir r.frame.sB r.frame.sN)
theorem sε : r.frame.Smooth r.ε := r.frame.prod r.frame.sL (r.frame.dir r.frame.sB r.frame.sL)
theorem sBN : r.frame.Smooth r.BN := r.frame.sBracket r.frame.sB r.frame.sN
theorem sBL : r.frame.Smooth r.BL := r.frame.sBracket r.frame.sB r.frame.sL

theorem sSX : r.frame.Smooth r.SX :=
  (((r.sFlow r.frame.sT r.frame.sN).mul r.sP₁).sub (r.sTime r.sBN)).sub r.sSourceX
theorem sSY : r.frame.Smooth r.SY := (r.sTime r.sBL).neg.sub r.sSourceY
theorem sSZ : r.frame.Smooth r.SZ := (r.sFlow r.frame.sT r.frame.sN).mul r.sP₂

theorem joint {x : E3} (hx : x ∈ r.frame.patch) {a : ℝ}
    (s : r.frame.Smooth X) (t : r.frame.Smooth Y)
    (e : ∀ y ∈ r.frame.patch, dot Y X y = a) :
    r.flow Y X x + dot (bracket r.b.B Y) X x = -2*dot X (D Y r.b.B) x := by
  have k := r.frame.constant_dot t s e hx
  simp only [flow,Pi.sub_apply,bracket,dot,inner_sub_left] at k ⊢
  rw [real_inner_comm (X x)]
  change inner ℝ (Y x) (D r.b.B X x) + inner ℝ (D r.b.B Y x) (X x) = 0 at k
  linarith only [k]

theorem jointN {x : E3} (hx : x ∈ r.frame.patch) :
    r.flow r.N r.N x + r.horizontal r.BN x = -2*r.α x :=
  r.joint hx r.frame.sN r.frame.sN (fun _ h => r.frame.NN h)

theorem jointL {x : E3} (hx : x ∈ r.frame.patch) :
    r.flow r.L r.L x + r.verticalPart r.BL x = -2*r.ε x :=
  r.joint hx r.frame.sL r.frame.sL (fun _ h => r.frame.unitL h)

theorem jointNL {x : E3} (hx : x ∈ r.frame.patch) :
    r.flow r.L r.N x + r.horizontal r.BL x = -2*r.β x :=
  r.joint hx r.frame.sN r.frame.sL (fun _ _ => r.frame.orth _)

theorem jointLN {x : E3} (hx : x ∈ r.frame.patch) :
    r.flow r.N r.L x + r.verticalPart r.BN x = -2*r.δ x :=
  r.joint hx r.frame.sL r.frame.sN (fun _ _ => (real_inner_comm _ _).trans (r.frame.orth _))

theorem noTL {x : E3} (hx : x ∈ r.frame.patch) : r.flow r.frame.T r.L x = 0 :=
  sub_eq_zero.mpr ((r.frame.no_turn hx).1.trans (r.frame.no_turn hx).2.symm)

end Run


end
end QS.CoreZero.Orbit
