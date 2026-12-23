module

public import QS.Proofs.CoreZeroGainHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The commutator of B with a vector field parallel to B on the
core is again parallel there. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {X Y : VF} {x : E3}

theorem Parallel.at_core (p : r.Parallel X) (h : x ∈ r.b.Γ) :
    X x = r.timePart X x • r.b.B x := by
  have hx := r.frame.core h
  have n : inner ℝ (X x) (r.frame.N x) = 0 := p.n.onCore h
  have l : inner ℝ (X x) (r.frame.L x) = 0 := p.l.onCore h
  have k := r.frame.resolve hx (X x)
  rw [n,l,zero_smul,zero_smul,add_zero,add_zero] at k
  refine k.trans ?_
  change _ = (inner ℝ (X x) (r.frame.T x) / r.frame.speed x) • r.frame.b.B x
  rw [← r.frame.speed_smul hx,smul_smul,div_mul_cancel₀ _ (r.frame.speed_ne hx)]

theorem Parallel.component (p : r.Parallel X) (t : r.frame.Smooth Y)
    (o : ∀ x ∈ r.frame.patch, dot r.b.B Y x = 0) (q : r.Vanish (dot X Y)) :
    r.Vanish (dot (bracket r.b.B X) Y) := by
  apply Vanish.of_core (r.frame.prod (r.frame.sBracket r.frame.sB p.sm) t)
  intro x h
  have hx := r.frame.core h
  have k := q.magnetic.onCore h
  rw [r.frame.d_dot r.b.B p.sm t hx] at k
  have v : dot r.b.B (D r.b.B Y) x + dot (D r.b.B r.b.B) Y x = 0 :=
    r.frame.constant_dot r.frame.sB t o hx
  change inner ℝ (X x) (D r.b.B Y x) + inner ℝ (D r.b.B X x) (Y x) = 0 at k
  rw [p.at_core h,real_inner_smul_left] at k
  simp only [bracket,dot,D,Pi.sub_apply,inner_sub_left] at v k ⊢
  rw [p.at_core h,map_smul,real_inner_smul_left]
  rw [eq_neg_of_add_eq_zero_left v] at k
  rw [show r.frame.b = r.b from rfl]
  linarith only [k]

theorem Parallel.bracketB (p : r.Parallel X) : r.Parallel (bracket r.b.B X) :=
  ⟨r.frame.sBracket r.frame.sB p.sm,
    p.component r.frame.sN (fun _ h => r.frame.normal_orth h) p.n,
    p.component r.frame.sL (fun _ h => r.frame.binormal_orth h) p.l⟩

theorem parN (r : Run) : r.Parallel r.BN := r.sideN.parallel
theorem parL (r : Run) : r.Parallel r.BL := r.sideL.parallel

theorem vanα (r : Run) : r.Vanish r.α := Vanish.small r.sα r.smallNN
theorem vanβ (r : Run) : r.Vanish r.β := Vanish.small r.sβ r.smallNL
theorem vanδ (r : Run) : r.Vanish r.δ := Vanish.small r.sδ r.smallLN
theorem vanε (r : Run) : r.Vanish r.ε := Vanish.small r.sε r.smallLL
theorem vanP (r : Run) : r.Vanish r.p₂ := Vanish.from_signal r.sP₂ r.p₂_zero
theorem vanSZ (r : Run) : r.Vanish r.SZ := r.vanP.mul (r.sFlow r.frame.sT r.frame.sN)

end Run


end
end QS.CoreZero.Orbit
