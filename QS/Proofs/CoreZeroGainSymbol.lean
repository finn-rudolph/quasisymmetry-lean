module

public import QS.Proofs.CoreZeroGainReal
public import QS.Proofs.CoreZeroGainReconstruct
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The order-two pressure symbol before separation of the columns.
The equation is divided by two, and traces use the leading recurrence
for the two pressure fields. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def nn := r.here (dot r.N (D r.N r.b.B))
def nl := r.here (dot r.N (D r.L r.b.B))
def ln := r.here (dot r.L (D r.N r.b.B))
def ll := r.here (dot r.L (D r.L r.b.B))
def ar := r.nn-r.ll
def ai := r.nl+r.ln
def C := r.here r.c
def G := half*r.here r.frame.line₂
def Rw := r.C*(r.κ-r.nl)

def Δ (v : ℕ → Sig) (m : ℕ) := v m + v (m+2)
def strain (v : ℕ → Sig) (m : ℕ) := r.ar*v m+r.ai*v (m+1)

def u' (j) := r.top r.phi j
def z' (j) := r.top r.psi j
def v' (j) := r.top r.chi j
def w' (j) := r.top r.eta j
def d' (j) := r.top (r.d r.phi) j

def contraction (j m : ℕ) :=
  r.nn*r.v' j m + r.nl*r.w' j m + r.ln*r.v' j (m+1) + r.ll*r.w' j (m+1)

def symbol (j : ℕ) (a b q : Sig) (m : ℕ) :=
  r.G*Δ (r.z' j) m + q*Δ (r.v' j) m + r.Rw*Δ (r.w' j) m +
    r.C*r.contraction j m - 3*r.strain (r.d' j) m +
      (a*r.u' j m+b*r.u' j (m+1))

/-- The diagonal is uniformly nonzero. The coefficient on Δv can
also have an O(M₄) contribution from the fitted rotation. -/
structure Symbol (j : ℕ) (a b q : Sig) : Prop where
  diag : pack a (-b) =Θ[sweep] (1:Sig)
  small : q =O[sweep] (r.S+r.M₄)
  row : ∀ m, m ≤ 3 → r.symbol j a b q m =O[sweep] r.I j

theorem boundedNN : r.nn =O[sweep] (1:Sig) := r.smallNN.trans r.bS
theorem boundedNL : r.nl =O[sweep] (1:Sig) := r.smallNL.trans r.bS
theorem boundedLN : r.ln =O[sweep] (1:Sig) := r.smallLN.trans r.bS
theorem boundedLL : r.ll =O[sweep] (1:Sig) := r.smallLL.trans r.bS
theorem boundedAr : r.ar =O[sweep] (1:Sig) := r.boundedNN.sub r.boundedLL
theorem boundedAi : r.ai =O[sweep] (1:Sig) := r.boundedNL.add r.boundedLN
theorem boundedG : r.G =O[sweep] (1:Sig) := times (r.here_bound r.frame.sLine₂) half_bound
theorem boundedRw : r.Rw =O[sweep] (1:Sig) := times (r.bκ.sub r.boundedNL) r.force_unit.1

theorem shear_pack : r.localShear = pack r.ar (-r.ai) := by
  funext x
  change (r.ar x : ℂ) + Complex.I * (r.ai x : ℂ) =
    (r.ar x : ℂ) - Complex.I * ((-r.ai x : ℝ) : ℂ)
  rw [Complex.ofReal_neg,mul_neg,sub_neg_eq_add]

theorem small_column {j} (l : 3 ≤ j) (h : (r.localShear*r.input j) =O[sweep] r.I j) :
    (r.A*r.pairU j) =O[sweep] r.I j := by
  · apply (prodC r.lambda_size (r.input_size j)).2.trans
    rw [show r.lambda*r.input j = r.localShear*r.input j -
      (r.localShear-r.lambda)*r.input j by ring]
    exact h.sub (r.replace ((r.input_size _).1.trans (r.bInput l)))

end Run

end
end QS.CoreZero.Orbit
