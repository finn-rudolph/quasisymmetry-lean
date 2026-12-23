module

public import QS.Proofs.FlatFrontierFixedRank
public import QS.Proofs.FlatFrontierFixedProfile
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! The observation at three angles. After transfer to one base the coefficients are continuous in
the compactified slope. At an end they give the three samples for the rank test, up to a
nonzero diagonal factor. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierSeq
open scoped Matrix ContDiff

noncomputable section

def raw (d : FlatCollar) (θ γ : Plane → ℝ) (a : Fin 3 → ℝ) (w : Param × ℝ) : Three :=
  Matrix.of fun i => fixedRow d θ γ w.1 (w.2,a i) ᵥ* FrontierPair.shift θ γ (a i) (a 0) w

end

theorem tau_cont {ε L : ℝ} (hε : 0 < ε) {θ γ : Plane → ℝ}
    (ht : Lift ε L θ) (hg : Lift ε L γ) (p : Param) (m : ℝ) :
    ContinuousAt (fun z : Param × ℝ => (tau θ γ z.1.2 (z.2,m) : ℂ)) (p,0) := by
  have hx : (0,m).1 ∈ Icc 0 ε := ⟨le_rfl,hε.le⟩
  have hy : ContinuousAt (fun z : Param × ℝ => (z.2,m)) (p,0) :=
    continuousAt_snd.prodMk continuousAt_const
  have hu := ((ht.partialM hε).smooth _ hx).continuousAt.comp (x := (p,0)) hy
  have hv := ((hg.partialM hε).smooth _ hx).continuousAt.comp (x := (p,0)) hy
  exact Complex.continuous_ofReal.continuousAt.comp (x := (p,0))
    ((continuousAt_fst.snd.fst.mul hu).sub (continuousAt_fst.snd.snd.mul hv))

theorem row_cont {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3}
    {k : ℤ × ℤ} {θ γ : Plane → ℝ} (hG : d.IsLevelMap ε G) (hk : d.IsComplement k)
    (hθ : d.IsAngleLift ε G k θ γ) (p : Param) (m : ℝ) (i : Fin 3) :
    ContinuousAt (fun z : Param × ℝ => fixedRow d θ γ z.1 (z.2,m) i) (p,0) := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have h := hG.width
  have h₁ := tau_cont h ht hg p m
  have h₂ := tau_cont h (ht.partialM h).lift (hg.partialM h).lift p m
  have ha : ContinuousAt (fun z : Param × ℝ => profile θ γ z.1 (z.2,m)) (p,0) :=
    (h₁.pow 2).sub ((FrontierPair.u_smooth.continuous.continuousAt.comp
      (x := (p,0)) continuousAt_fst).mul h₂)
  have hc : ContinuousAt (fun z : Param × ℝ => normalC d (z.2,m)) (p,0) :=
    ((reg_normalC hv h hG.le_width).smooth (0,m) ⟨le_rfl,h.le⟩).continuousAt.comp
      (x := (p,0)) (f := fun z : Param × ℝ => (z.2,m))
      (continuousAt_snd.prodMk continuousAt_const)
  fin_cases i
  · exact ha.mul ((hc.pow 2).mul ha)
  · exact continuousAt_const
  · exact ha

theorem raw_smooth {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3}
    {k : ℤ × ℤ} {θ γ : Plane → ℝ} (hG : d.IsLevelMap ε G) (hk : d.IsComplement k)
    (hθ : d.IsAngleLift ε G k θ γ) (a : Fin 3 → ℝ) (p : Param) :
    ContinuousAt (raw d θ γ a) (p,0) := by
  have hx : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [raw,Matrix.of_apply,Matrix.vecMul,dotProduct]
  unfold ContinuousAt
  exact tendsto_finsetSum _ fun l _ => (row_cont hv hG hk hθ p (a i) l).mul
    (FrontierPair.shift_smooth hθ p hx (a i) (a 0) l j).continuousAt

variable {d : FlatCollar} {ε : ℝ} {G : E3 → E3} {k : ℤ × ℤ} {θ γ : Plane → ℝ}
    (hθ : d.IsAngleLift ε G k θ γ) (hε : 0 < ε)
include hθ hε

theorem shift_signal (t : ℂ) (p : Plane) (m m₀ : ℝ) :
    dx (FrontierPair.diff θ γ m m₀) ((t,p),0) =
      signal θ γ p m - signal θ γ p m₀ := by
  have hd {f : Plane → ℝ} (hf : ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ f y) (m : ℝ) :
      HasDerivAt (fun z => f (z,m)) (chartX f (0,m)) 0 :=
    (((hf (0,m) ⟨le_rfl,hε.le⟩).comp 0 (f := fun z => (z,m))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
  have H := (((hd hθ.smooth_θ m).sub (hd hθ.smooth_θ m₀)).const_mul p.1).sub
    (((hd hθ.smooth_γ m).sub (hd hθ.smooth_γ m₀)).const_mul p.2)
  exact H.deriv.trans (by unfold signal; ring)

theorem raw_end {p : Plane} (he : p.2 = 0)
    (a : Fin 3 → ℝ) (t : ℂ) :
    raw d θ γ a ((t,p),0) =
      Matrix.diagonal (fun i => weight θ γ p (a i)) * samples d θ γ p a := by
  ext i j
  rw [Matrix.diagonal_mul]
  change (fixedRow d θ γ (t,p) (0,a i) ᵥ* FrontierPair.shift θ γ (a i) (a 0) ((t,p),0)) j = _
  rw [fixedRow_end d θ γ he]
  fin_cases j
  all_goals
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,FrontierPair.shift,
      shift_signal hθ hε,FrontierPair.u,he,samples,sampleRow]
  ring

end QS.FlatFixed
