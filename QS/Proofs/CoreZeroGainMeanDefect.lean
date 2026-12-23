module

public import QS.Proofs.CoreZeroGainImprove
public import QS.Proofs.CoreZeroGainShift
import QS.Proofs.CoreZeroPhaseCost
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.AngularDefectFlow
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Recover n dΨ by integrating its pulled back angular derivative.
Vanishing of the mean uses the current defect alone, and dΨ is
invariant under pullback by the action. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

variable (c : Patch)

def currentN := currentDefect c.b.B c.b.Φ
def currentRate (x : E3) := fderiv ℝ c.currentN x (c.b.K x)

theorem rate_eq {p : Pair} (hp : p ∈ c.U) : c.rate p = c.currentRate p.2 :=
  frozen (c.df c.sdefect hp) _

theorem cart_eq (i : Fin 3) {p : Pair} (hp : p ∈ c.U) :
    cart i c.ψ p = pd i c.b.Ψ p.2 :=
  frozen (c.df c.sψ hp) _

def array : ArrayField c.b (Fin 3) where
  val i _ x := c.currentRate x * pd i c.b.Ψ x
  sm i z := by
    have s := c.b.fill.equilibrium.isOpen
    have h : ContDiffOn ℝ ∞ c.currentRate c.b.U :=
      (c.hw.identity.defect_smooth.fderiv_of_isOpen s (by simp)).clm_apply
        c.b.core.extended.action.generator_smooth
    have d : ContDiffOn ℝ ∞ (pd i c.b.Ψ) c.b.U :=
      (c.b.core.extended.primitive.smooth.fderiv_of_isOpen s (by simp)).clm_apply contDiffOn_const
    exact (h.mul d).mono inter_subset_left

def pullVec (i : Fin 3) (p : Args) :=
  fderiv ℝ (c.b.Φ (p.2.2 * period)) p.2.1 (EuclideanSpace.single i 1)

def basisRow (i : Fin 3) (p : Args) :=
  (p.2.2 * period) * ∑ j, c.pullVec i p j * c.array.slot j [] p

theorem pulls (i : Fin 3) : c.array.Pull c.W 0 (c.basisRow i) := by
  have ht : ContDiffOn ℝ ∞ (fun p : Args => p.2.2 * period) (domain c.W) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.mul contDiffOn_const
  have hs : ContDiffOn ℝ ∞ (c.pullVec i) (domain c.W) :=
    ((smooth_second c.b.fill.equilibrium.isOpen c.b.core.extended.action.smooth).comp
      (ht.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn)
      (fun _ hp => ⟨trivial,(c.hw.within hp.2.1).1⟩)).clm_apply contDiffOn_const
  exact .mul ht (ArrayField.Pull.sum3 (f := fun j p => c.pullVec i p j * c.array.slot j [] p)
    fun j => .mul (contDiffOn_euclidean.mp hs j) (.input j [] le_rfl))

theorem row_eq (i : Fin 3) (z : E3) {x : E3} (h : x ∈ c.b.U) (t : ℝ) :
    c.basisRow i (z,x,t) =
      t * period * (c.currentRate (c.b.path x t) * pd i c.b.Ψ x) := by
  let v := c.pullVec i (z,x,t)
  let y := c.b.path x t
  have op := c.b.fill.equilibrium.isOpen
  have ht := c.b.core.extended.action.mem h (t * period)
  have d : fderiv ℝ c.b.Ψ y v = pd i c.b.Ψ x :=
    c.b.core.extended.action.fderiv_invariant op
      (fun _ hy => PrimitiveRank.primitive_invariant c.b.fill c.b.core hy (t * period)) h
      ((c.b.core.extended.primitive.smooth.contDiffAt (op.mem_nhds ht)).differentiableAt
        (by simp)) _
  rw [← d,fderiv_eq_sum_pd]
  change t * period * (∑ j, v j * (c.currentRate y * pd j c.b.Ψ y)) = _
  rw [Finset.mul_sum (a := c.currentRate _)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem along_mean {x : E3} (h : x ∈ c.b.U) :
    (∫ t in (0:ℝ)..1, c.currentN (c.b.path x t)) = 0 := by
  have m := c.hw.identity.defect_mean _ h
  change (∫ t in (0:ℝ)..period, c.currentN (c.b.Φ t x)) / period = 0 at m
  have a := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun t => c.currentN (c.b.Φ t x)) period
  rw [smul_eq_mul,zero_mul,one_mul,(div_eq_zero_iff.mp m).resolve_right period_pos.ne'] at a
  exact (mul_eq_zero.mp a).resolve_left period_pos.ne'


theorem reconstruct (i : Fin 3) (z : E3) (hz : z ∈ c.W) :
    EqOn (fun x => c.currentN x * pd i c.b.Ψ x) (averaged (c.basisRow i) z) c.W := by
  intro x hx
  have hu := (c.hw.within hx).1
  let g := fun t => c.currentN (c.b.path x t) * pd i c.b.Ψ x
  have d (t) : HasDerivAt g (period * (c.currentRate (c.b.path x t) * pd i c.b.Ψ x)) t := by
    have s : DifferentiableAt ℝ c.currentN (c.b.path x t) :=
      (c.hw.identity.defect_smooth.contDiffAt (c.b.fill.equilibrium.isOpen.mem_nhds
        (c.b.core.extended.action.mem hu (t*period)))).differentiableAt (by simp)
    have e := (s.hasFDerivAt.comp_hasDerivAt t (path_deriv hu t)).mul_const (pd i c.b.Ψ x)
    rw [map_smul,smul_eq_mul,mul_assoc] at e
    exact e
  have u (t) : HasDerivAt (fun t => t*g t) (g t + c.basisRow i (z,x,t)) t := by
    rw [c.row_eq i z hu t,mul_assoc t period]
    simpa only [one_mul] using! (hasDerivAt_id' t).mul (d t)
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun _ => (d _).continuousAt
  have a := cg.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have b := ((c.pulls i).cont_time c.hw hz hx).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => u t) (a.add b)
  have j : (∫ t in (0:ℝ)..1, g t) = 0 := by
    unfold g
    rw [intervalIntegral.integral_mul_const,c.along_mean hu,zero_mul]
  rw [intervalIntegral.integral_add a b,j,zero_add,one_mul,zero_mul,sub_zero] at r
  exact (show g 1 = c.currentN x * pd i c.b.Ψ x by unfold g; rw [path_one hu]).symm.trans r.symm

theorem Travel.relative {c : Patch} (a : c.Travel) (h : a.Fitted 13) :
    a.Defect 11 := by
  suffices w : ∀ n, n ≤ 11 → a.Defect n from w _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l
    have z (i) : a.tiny.Jets n (fun p => c.array.val i p.1 p.2) := by
      have s := a.small_source h l (fun m hm => ih m hm (by omega)) i
      refine s.eq ((c.array.sm i 0).comp contDiffOn_snd (fun _ hp => hp.1.2)) ?_
      intro p hp
      rw [source,Pi.mul_apply,c.rate_eq hp,c.cart_eq i hp]
      rfl
    intro i
    have r := a.transmit z (c.pulls i)
      (g := fun p => c.currentN p.2 * pd i c.b.Ψ p.2)
      (c.sdefect.mul (((c.b.core.extended.primitive.smooth.fderiv_of_isOpen
        c.b.fill.equilibrium.isOpen (by simp)).clm_apply contDiffOn_const).comp
          contDiffOn_snd (fun _ hp => hp.1.2.1))) (c.reconstruct i)
    refine r.eq (c.sAlpha i) ?_
    intro p hp
    rw [Pi.mul_apply,c.cart_eq i hp]
    rfl

end
end QS.CoreZero.Cylinder.Patch
