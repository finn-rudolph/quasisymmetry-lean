module

public import QS.Proofs.DefiniteChartProfile
import QS.Proofs.DefiniteDiskScale
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrated Hessian in two variables. Only its quadratic form enters
the construction, so there is no need to diagonalize a family of matrices. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set BoozerDisk
open scoped ContDiff Topology

abbrev Form := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ

variable {f : ℝ × ℝ → ℝ} {r : ℝ}

theorem ray_mem {v : ℝ × ℝ} (hv : v ∈ disc r) {t : ℝ} (ht : t ∈ uIcc 0 1) :
    t • v ∈ disc r := by
  rw [uIcc_of_le zero_le_one] at ht
  change ψ _ < r
  rw [psi_smul]
  exact (mul_le_of_le_one_left (psi_nn v) (by nlinarith [ht.1, ht.2])).trans_lt hv

/-- For each ray use the antiderivative f(tv) + (1-t) df(tv)v. -/
private theorem diff_ray (hf : ContDiffOn ℝ ∞ f (disc r)) {v : ℝ × ℝ} {t : ℝ}
    (ht : t • v ∈ disc r) :
    HasDerivAt (fun u : ℝ => f (u • v) + (1-u) * fderiv ℝ f (u • v) v)
      ((1-t) * fderiv ℝ (fderiv ℝ f) (t • v) v v) t := by
  have hs := hf.contDiffAt ((open_disc _).mem_nhds ht)
  have h1 : HasDerivAt (fun u : ℝ => u • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  have hd : HasDerivAt (fun u : ℝ => f (u • v)) (fderiv ℝ f (t • v) v) t :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h1
  have hdd : HasDerivAt (fun u : ℝ => fderiv ℝ f (u • v)) (fderiv ℝ (fderiv ℝ f) (t • v) v) t :=
    ((hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h1
  have h2 := hdd.clm_apply (hasDerivAt_const t v)
  have h3 := hd.add (((hasDerivAt_id' t).const_sub 1).mul h2)
  convert h3 using 1
  simp

theorem quadratic_form (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (disc r))
    (hz : f 0 = 0) (hd : fderiv ℝ f 0 = 0)
    (hp : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) :
    ∃ C : ℝ × ℝ → Form, ContDiffOn ℝ ∞ C (disc r) ∧
      (∀ v ∈ disc r, f v = C v v v) ∧ ∀ v, v ≠ 0 → 0 < C 0 v v := by
  let D := fderiv ℝ (fderiv ℝ f)
  let k := fun (z : ℝ × ℝ) (t : ℝ) => (1 - t) • D (t • z)
  have hs : ContDiffOn ℝ ∞ D (disc r) :=
    (hf.fderiv_of_isOpen (m := ∞) (open_disc _) (by simp)).fderiv_of_isOpen (open_disc _) (by simp)
  have hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (disc r ×ˢ uIcc 0 1) :=
    by
      have hcomp : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => D (p.2 • p.1))
          (disc r ×ˢ uIcc 0 1) :=
        hs.comp (contDiffOn_snd.smul contDiffOn_fst) (fun _ h => ray_mem h.1 h.2)
      exact ((contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hcomp).clm_apply
        (contDiffOn_const.sub contDiffOn_snd)
  let C := fun z => ∫ t in (0 : ℝ)..1, k z t
  have heval : ∀ z ∈ disc r, ∀ v, C z v v =
      ∫ t in (0 : ℝ)..1, (1-t) * D (t • z) v v := by
    intro z hm v
    have hkz : ContinuousOn (k z) (uIcc 0 1) :=
      hk.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hm, ht⟩)
    have hkv : ContinuousOn (fun t => k z t v) (uIcc 0 1) := hkz.clm_apply continuousOn_const
    unfold C
    rw [ContinuousLinearMap.intervalIntegral_apply hkz.intervalIntegrable,
      ContinuousLinearMap.intervalIntegral_apply hkv.intervalIntegrable]
    rfl
  refine ⟨C, hk.parametric_intervalIntegral (open_disc _), ?_, ?_⟩
  · intro v hv
    have hcont : ContinuousOn (fun t : ℝ => (1-t) * D (t • v) v v) (uIcc 0 1) :=
      ((hk.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ ht => ⟨hv, ht⟩)).clm_apply continuousOn_const).clm_apply continuousOn_const
    rw [heval v hv, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => diff_ray hf (ray_mem hv ht)) hcont.intervalIntegrable]
    simp [hz, hd]
  · intro v hv
    rw [heval 0 (zero_disc hr)]
    simp only [smul_zero]
    refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) ?_ ?_
    · intro t ht
      exact mul_nonneg (sub_nonneg.mpr ht.2) (hp v hv).le
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [D] using hp v hv⟩

end QS.DefiniteDisk.Chart
