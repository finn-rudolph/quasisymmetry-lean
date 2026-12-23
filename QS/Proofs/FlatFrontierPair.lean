module

public import QS.Proofs.FlatFrontierSeqDetect
public import QS.Proofs.FlatFrontierFiniteJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! Two-point observation. Adjoin the first transverse derivative, divided by μ,
at each point. The resulting four equations use σ through order three. -/

@[expose] public section

namespace QS.FrontierPair

open Set Filter Topology Matrix FrontierRows FrontierSeq FrontierSeq.Scale
open scoped ContDiff

abbrev Test := Param × ℝ → RowV
abbrev Row := Fin 4 → ℂ

noncomputable section

/-- Reciprocal of μ on actual frequencies and slopes. -/
def u (p : Param) : ℂ := p.1 ^ 2 * p.2.2

def pad (v : RowV) : Row := ![v 0,v 1,v 2,0]

def next (A : Test) (z : Param × ℝ) : Row :=
  ![u z.1 * dx (fun w => A w 0) z,
    A z 0 + u z.1 * dx (fun w => A w 1) z,
    A z 1 + u z.1 * dx (fun w => A w 2) z,A z 2]

def mat (A B : Test) (z : Param × ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![pad (A z), next A z, pad (B z), next B z]

def jets (p : Param) (g : ℝ → ℂ) (z : ℝ) : Row :=
  ![g z,u p * deriv g z,u p ^ 2 * deriv (deriv g) z,
    u p ^ 3 * deriv (deriv (deriv g)) z]

def eval (A : Test) (p : Param) (g : ℝ → ℂ) (z : ℝ) : ℂ :=
  pad (A (p,z)) ⬝ᵥ jets p g z

end

theorem u_smooth : ContDiff ℝ ∞ u :=
  (contDiff_fst.pow 2).mul (Complex.ofRealCLM.contDiff.comp contDiff_snd.snd)

variable {A B : Test}

theorem smooth_mat {z : Param × ℝ} (ha : ContDiffAt ℝ ∞ A z) (hb : ContDiffAt ℝ ∞ B z)
    (i j) : ContDiffAt ℝ ∞ (fun w => mat A B w i j) z := by
  have hp (A : Test) (h : ContDiffAt ℝ ∞ A z) (j) :
      ContDiffAt ℝ ∞ (fun w => pad (A w) j) z := by
    fin_cases j
    · exact contDiffAt_pi.mp h 0
    · exact contDiffAt_pi.mp h 1
    · exact contDiffAt_pi.mp h 2
    · exact contDiffAt_const
  have hn (A : Test) (h : ContDiffAt ℝ ∞ A z) (j) :
      ContDiffAt ℝ ∞ (fun w => next A w j) z := by
    have hu : ContDiffAt ℝ ∞ (fun w : Param × ℝ => u w.1) z := u_smooth.contDiffAt.comp z
      contDiffAt_fst
    have hc := contDiffAt_pi.mp h
    fin_cases j
    · exact hu.mul (smooth_dx (hc 0))
    · exact (hc 0).add (hu.mul (smooth_dx (hc 1)))
    · exact (hc 1).add (hu.mul (smooth_dx (hc 2)))
    · exact hc 2
  fin_cases i
  · exact hp A ha j
  · exact hn A ha j
  · exact hp B hb j
  · exact hn B hb j

theorem next_eval {p : Param} {x : ℝ} {g : ℝ → ℂ}
    (ha : ContDiffAt ℝ ∞ A (p,x)) (h : ContDiffAt ℝ ∞ g x) :
    (fun z => u p * deriv (eval A p g) z) =ᶠ[𝓝 x]
      fun z => next A (p,z) ⬝ᵥ jets p g z := by
  have hh (i : Fin 3) : ContDiffAt ℝ ∞ (fun y => A (p,y) i) x :=
    (contDiffAt_pi.mp ha i).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have he {f : ℝ → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
      ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono fun _ hz => hz.differentiableAt_one
  filter_upwards [he (hh 0),he (hh 1),he (hh 2),he h,he (smooth_deriv h),
    he (smooth_deriv (smooth_deriv h))] with z h0 h1 h2 hg hg' hg''
  have heq : eval A p g = fun y => A (p,y) 0 * g y + A (p,y) 1 * (u p * deriv g y) +
      A (p,y) 2 * (u p ^ 2 * deriv (deriv g) y) := by
    funext y
    simp [eval,pad,jets,dotProduct,Fin.sum_univ_succ]
    ring
  have h₀ := h0.hasDerivAt.mul hg.hasDerivAt
  have h₁ := h1.hasDerivAt.mul (hg'.hasDerivAt.const_mul (u p))
  have h₂ := h2.hasDerivAt.mul (hg''.hasDerivAt.const_mul (u p ^ 2))
  erw [heq,((h₀.add h₁).add h₂).deriv]
  simp [next,dx,jets,dotProduct,Fin.sum_univ_succ]
  ring

end QS.FrontierPair
