module

public import QS.Proofs.FlatFrontierErrScale
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform estimates for transported mode errors and row products. -/

public section

namespace QS.FrontierRows.Err

open Set Filter Topology FlatCollar FrontierStrip FlatFixed
open scoped ContDiff

variable {d : FlatCollar} {Ω : Zone} {k : ℝ} {f : Family} {ε : ℝ}
    (hv : d.Valid) (hf : Err d Ω k f)

include hv

theorem zero : Err d Ω k (fun _ _ _ => 0) := by
  refine ⟨Eventually.of_forall fun _ _ _ _ _ _ _ => contDiffAt_const,?_⟩
  intro a j γ hγ
  refine ⟨1,one_pos,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hv.width] with τ hτ r n hn y hy hx i hi
  have hp := Real.rpow_nonneg (d.F_nonneg_of_valid hv _ hτ) (k-γ)
  cases i with
  | zero => simpa [norm_iteratedFDeriv_zero] using hp
  | succ i => simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)] using hp

theorem sum {ι : Type} (s : Finset ι) {a : ι → Family} (h : ∀ i, Err d Ω k (a i)) :
    Err d Ω k (fun r n y => ∑ i ∈ s, a i r n y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (Ω := Ω) (k := k) hv
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _).add ih

theorem dot {g : Z → RowU} {a : ℝ → ℤ → Plane → RowU}
    (he : 0 < ε) (hg : Symbol ε d.L disk g)
    (h : ∀ i, Err d Ω k (fun r n y => a r n y i)) :
    Err d Ω k (fun r n y => g (freq n,y) ⬝ᵥ a r n y) := by
  apply sum hv (a := fun i r n y => g (freq n,y) i * a r n y i)
  intro i
  exact (h i).symbol he hv.length (isCompact_closedBall _ _) (hg.eval i)
    (p := fun _ n => freq n) (fun _ _ hn => freq_disk hn)

include hf

theorem P : Err d Ω k (fun r n => adv d n (f r n)) := by
  have hs := (reg_scale hv hv.width le_rfl).inv (fun _ => scale_ne hv le_rfl)
  have hc := reg_value hv le_rfl hv.regular.smooth_omega
  have hd := hf.scalar (b := 1) (c := fun _ n => Complex.I * n) (by
    intro r n _
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,pow_one])
  refine ((hf.m.period hv.width hv.length hs).add (hd.period hv.width hv.length hc)).congr ?_
  refine Eventually.of_forall fun _ _ _ _ _ _ _ => Eventually.of_forall fun z => ?_
  simp only [adv,rot,D,Pi.add_apply,Pi.mul_apply,mul_assoc]

omit hv in
theorem freq_pow (i : ℕ) :
    Err d Ω k (fun r n y => powU n i * f r n y) := by
  apply hf.scalar (b := max 5 (i+4)) (c := fun _ n => powU n i)
  intro r n hn
  rw [powU,norm_pow,norm_root]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨abs_nonneg _,by nlinarith [one_le hn]⟩) _

omit hv in
theorem factor_inv (i : ℕ) :
    Err d Ω k (fun r n y => (factor n i)⁻¹ * f r n y) := by
  apply hf.scalar (b := 0) (c := fun _ n => (factor n i)⁻¹)
  intro r n hn
  rw [pow_zero,norm_inv]
  apply inv_le_one_of_one_le₀
  unfold factor
  split
  · simp
  · exact root_ge hn

end QS.FrontierRows.Err
