module

public import QS.Proofs.FlatFrontierPair
public import QS.Proofs.FlatFrontierRowApply
public import QS.Proofs.FlatFrontierRowInput
import QS.Proofs.FlatFrontierObservations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The dephased observation is a smooth symbol on the full compactified
direction space near the chosen point. The base point need not be a turn. -/

@[expose] public section

namespace QS.FrontierPair

open Set Filter Topology Matrix FlatCollar FrontierRows FrontierStrip FrontierSeq
open scoped ContDiff

noncomputable section

def diff (θ γ : Plane → ℝ) (m m₀ : ℝ) (z : Param × ℝ) : ℝ :=
  z.1.2.1 * (θ (z.2,m) - θ (z.2,m₀)) - z.1.2.2 * (γ (z.2,m) - γ (z.2,m₀))

def shift (θ γ : Plane → ℝ) (m m₀ : ℝ) (z : Param × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let j : ℂ := Complex.ofReal (dx (diff θ γ m m₀) z)
  let e : ℂ := u z.1 * Complex.ofReal (dx (dx (diff θ γ m m₀)) z)
  !![1, 0, 0; -j, 1, 0; j^2-e, -2*j, 1]

def test (W : Model) (θ γ : Plane → ℝ) (m m₀ : ℝ) : Test :=
  fun z => W.elim (z.1,z.2,m) ᵥ* shift θ γ m m₀ z

def phaseUnit (θ γ : Plane → ℝ) (r : ℝ) (n : ℤ) (m m₀ ψ : ℝ) :=
  Complex.exp (Complex.I * n * (phaseDiff θ γ r m m₀ ψ : ℂ))

end

theorem u_param (r : ℝ) {n : ℤ} (hn : n ≠ 0) : u (param r n) = (modeMu r n)⁻¹ :=
  eq_inv_of_mul_eq_one_left (freq_mu r hn)

theorem shift_eq (θ γ : Plane → ℝ) (r : ℝ) {n : ℤ} (hn : n ≠ 0) (m m₀ x : ℝ) :
    shift θ γ m m₀ (param r n,x) = obsR θ γ r n m m₀ x := by
  have hd : (fun y => diff θ γ m m₀ (param r n,y)) =
      (fun y => phaseDiff θ γ r m m₀ y / slopeNorm r) := by
    funext y
    simp only [diff,param,direction,phaseDiff,phase]
    ring
  have hd' : (fun y => dx (diff θ γ m m₀) (param r n,y)) =
      fun y => deriv (phaseDiff θ γ r m m₀) y / slopeNorm r := by
    funext y
    rw [dx,hd,deriv_div_const]
  have h₁ := congrFun hd' x
  have h₂ : dx (dx (diff θ γ m m₀)) (param r n,x) =
      deriv (deriv (phaseDiff θ γ r m m₀)) x / slopeNorm r := by
    rw [dx,hd',deriv_div_const]
  unfold shift obsR phaseShift
  simp only [h₁,h₂,u_param r hn,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_inv]
  ring_nf

variable {W : Model} {d : FlatCollar} {ε₀ ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ} {m m₀ : ℝ} {p : Param} {x : ℝ}

theorem eval_eq (hv : d.Valid) (hG : d.IsLevelMap ε₀ G) (hk : d.IsComplement k)
    (hθ : d.IsAngleLift ε₀ G k θ γ) {J : Set ℝ} {r : ℝ} (hJ : d.IsSlopeComponent ε₀ k J r)
    {n : ℤ} (hn : n ≠ 0) (hx : x ∈ J) :
    eval (test W θ γ m m₀) (param r n) (fun z => d.sigmaMode G n (z,m₀)) x =
      phaseUnit θ γ r n m m₀ x * (W.elim (param r n,x,m) ⬝ᵥ d.obsV G r n (x,m)) := by
  have he := FlatFrontierObservations.transfer hv hG hk hθ hJ hn hx m m₀
  change phaseUnit θ γ r n m m₀ x • _ = _ at he
  rw [← smul_eq_mul,← dotProduct_smul,he,Matrix.dotProduct_mulVec]
  unfold eval test
  rw [shift_eq _ _ _ hn]
  simp [obsV,chartX,jets,pad,dotProduct,Fin.sum_univ_succ,u_param r hn,
    div_eq_mul_inv,mul_comm]

theorem diff_smooth (hθ : d.IsAngleLift ε₀ G k θ γ) (p : Param)
    (hx : x ∈ Icc 0 ε₀) (m m₀ : ℝ) : ContDiffAt ℝ ∞ (diff θ γ m m₀) (p,x) := by
  have hs (m : ℝ) : ContDiffAt ℝ ∞ (fun z : Param × ℝ => (z.2,m)) (p,x) :=
    contDiffAt_snd.prodMk contDiffAt_const
  have ht (m) := (hθ.smooth_θ (x,m) hx).comp (p,x) (hs m)
  have hg (m) := (hθ.smooth_γ (x,m) hx).comp (p,x) (hs m)
  exact (contDiffAt_fst.snd.fst.mul ((ht m).sub (ht m₀))).sub
    (contDiffAt_fst.snd.snd.mul ((hg m).sub (hg m₀)))

theorem shift_smooth (hθ : d.IsAngleLift ε₀ G k θ γ) (p : Param)
    (hx : x ∈ Icc 0 ε₀) (m m₀ : ℝ) (i j) :
    ContDiffAt ℝ ∞ (fun z => shift θ γ m m₀ z i j) (p,x) := by
  have h := smooth_dx (diff_smooth hθ p hx m m₀)
  have hh : ContDiffAt ℝ ∞ (fun z => Complex.ofReal (dx (diff θ γ m m₀) z)) (p,x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ h
  have he : ContDiffAt ℝ ∞ (fun z => u z.1 * Complex.ofReal (dx (dx (diff θ γ m m₀)) z)) (p,x) :=
    (u_smooth.contDiffAt.comp (p,x) contDiffAt_fst).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (smooth_dx h))
  fin_cases i <;> fin_cases j
  all_goals first | exact hh.neg | exact (hh.pow 2).sub he |
    exact (contDiffAt_const (c := (-2:ℂ))).mul hh | exact contDiffAt_const

theorem test_smooth (hw : FrontierRows.Valid W d ε₀ ε G k θ γ) (hθ : d.IsAngleLift ε₀ G k θ γ)
    (hp : p ∈ boxP) (hx : x ∈ Icc 0 ε) (he : (W.corner (p.1,x,m)).det ≠ 0) (m₀ : ℝ) :
    ContDiffAt ℝ ∞ (test W θ γ m m₀) (p,x) := by
  have ha : ContDiffAt ℝ ∞ (fun z : Param × ℝ => W.elim (z.1,z.2,m)) (p,x) :=
    (hw.elim_smooth hp (y := (x,m)) hx he).comp (p,x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  apply contDiffAt_pi.mpr
  intro i
  simp only [test,Matrix.vecMul,dotProduct]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp ha j).mul
    (shift_smooth hθ p ⟨hx.1,hx.2.trans hw.width.2⟩ m m₀ j i)

end QS.FrontierPair
