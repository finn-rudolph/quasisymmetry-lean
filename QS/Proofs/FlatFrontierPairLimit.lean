module

public import QS.Proofs.FlatFrontierSeqPair
public import QS.Proofs.FlatFrontierSeparation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! A finite transverse jet detects every limiting dephased observation.
No regularity of a choice of reflected points is required. -/

@[expose] public section

namespace QS.FrontierPair

open Set Filter Topology Matrix FlatCollar FrontierRows FrontierStrip FrontierSeq FrontierShell
open scoped ContDiff

variable {W : Model} {d : FlatCollar} {ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ} {m m₀ : ℝ} {p : Plane}

noncomputable def factor (d : FlatCollar) (θ γ : Plane → ℝ) (p : Plane) (m x : ℝ) : ℂ :=
  (slopeC d θ γ p (x,m) : ℂ) ^ 6 * slopeQ d (x,m)

theorem at_zero (hl : W.lead = principal d θ γ) (p : Plane) (m m₀ x : ℝ) :
    let a := factor d θ γ p m x
    let j := Complex.ofReal (dx (diff θ γ m m₀) (((0 : ℂ),p),x))
    test W θ γ m m₀ ((0,p),x) =
      ![a*((slopeG d θ γ p (x,m) : ℂ)+j^2),a*(-2*j),a] := by
  ext i
  fin_cases i <;>
    simp [test,Model.elim,hl,fac,FrontierRows.principal,shift,vecMul,dotProduct,Fin.sum_univ_succ,u,factor] <;>
    ring_nf <;> simp

theorem limit_formula (hl : W.lead = principal d θ γ) (p : Plane) (m m₀ x : ℝ) :
    let g := (slopeG d θ γ p (x,m₀) : ℂ)
    let h := (slopeG d θ γ p (x,m) : ℂ)
    let j := Complex.ofReal (dx (diff θ γ m m₀) (((0 : ℂ),p),x))
    (mat (test W θ γ m₀ m₀) (test W θ γ m m₀) ((0,p),x)).det =
      (factor d θ γ p m₀ x)^2 * (factor d θ γ p m x)^2 * ((h-g+j^2)^2 + 4*j^2*g) := by
  refine limit_det p x _ _ _ _ _ ?_ (at_zero hl p m m₀ x)
  rw [at_zero hl]
  simp [dx,diff]

theorem visible (hv : d.Valid) (hG : d.IsLevelMap ε G) (hk : d.IsComplement k)
    (hθ : d.IsAngleLift ε G k θ γ) (hC : FlatFrontierEstimates) (hJ2 : IsodynamicJoinShear)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (hl : W.lead = principal d θ γ)
    (hp : Direction p) (hg : 0 < slopeG d θ γ p (0,m₀))
    (hne : slopeG d θ γ p (0,m) ≠ slopeG d θ γ p (0,m₀)) :
    Visible (fun z => (mat (test W θ γ m₀ m₀) (test W θ γ m m₀) ((0,p),z)).det) := by
  have ha (m : ℝ) : Visible (factor d θ γ p m) :=
    ((slopeC_visible hv hG hk hθ hC hJ2 hj hp m).pow 6).mul
      (Visible.of_ne (f := fun z => (slopeQ d (z,m) : ℂ))
        (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (slopeQ_smooth hv m))
        (Complex.ofReal_ne_zero.mpr (slopeQ_pos hv m).ne'))
  have h (m : ℝ) : ContDiffAt ℝ ∞ (fun z => (slopeG d θ γ p (z,m) : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (slopeG_smooth hv hG hk hθ p m)
  have hj' : ContDiffAt ℝ ∞ (fun z => Complex.ofReal (dx (diff θ γ m m₀) (((0 : ℂ),p),z))) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      ((smooth_dx (diff_smooth hθ (0,p) ⟨le_rfl,hG.width.le⟩ m m₀)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id))
  simp only [limit_formula hl]
  exact (((ha m₀).pow 2).mul ((ha m).pow 2)).mul (Visible.of_ne
    (((((h m).sub (h m₀)).add (hj'.pow 2)).pow 2).add
      ((contDiffAt_const.mul (hj'.pow 2)).mul (h m₀))) (gap hg hne))

end QS.FrontierPair
