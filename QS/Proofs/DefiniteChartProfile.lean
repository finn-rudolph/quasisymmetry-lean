module

public import QS.Proofs.DefiniteDiskLevels
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.DefiniteDiskTopology
import QS.Proofs.PrimitiveRankProfile
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Smooth radial profiles on the whole half-open interval, using the even-function
lemma of `PrimitiveRanks` only at zero. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open BoozerDisk Set Filter
open scoped ContDiff Topology

noncomputable section

def disc (δ : ℝ) : Set (ℝ × ℝ) := {z | ψ z < δ}
def tube (δ : ℝ) : Set (ℝ × ℝ × ℝ) := univ ×ˢ disc δ
def R (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, z.1)

theorem smooth_psi : ContDiff ℝ ∞ ψ := by unfold ψ q; fun_prop
theorem psi_nn (z : ℝ × ℝ) : 0 ≤ ψ z := by unfold ψ q; positivity
@[simp] theorem psi_zero : ψ 0 = 0 := by simp [ψ, q]
theorem open_disc (δ : ℝ) : IsOpen (disc δ) := isOpen_lt smooth_psi.continuous continuous_const
theorem open_tube (δ : ℝ) : IsOpen (tube δ) := isOpen_univ.prod (open_disc δ)
theorem zero_disc {δ : ℝ} (h : 0 < δ) : (0 : ℝ × ℝ) ∈ disc δ := by
  change ψ 0 < δ
  rwa [psi_zero]
theorem mem_flux {δ : ℝ} {z : ℝ × ℝ} (hz : z ∈ disc δ) : ψ z ∈ Ico 0 δ := ⟨psi_nn _, hz⟩
theorem small_disc {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ disc δ, P z := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r ^ 2 / 2, by positivity, fun _ hz => hsub (mem_ball_of_psi hr hz)⟩

def profile (f : ℝ × ℝ → ℝ) (h : ℝ) : ℝ := f (Real.sqrt (2 * h), 0)

variable {δ : ℝ} {f : ℝ × ℝ → ℝ}

def Radial (δ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ disc δ, ∀ w ∈ disc δ, ψ z = ψ w → f z = f w

theorem axis_mem {h : ℝ} (hh : h ∈ Ico 0 δ) :
    (Real.sqrt (2 * h), (0 : ℝ)) ∈ disc δ := by
  change ψ _ < δ
  rw [psi_sqrt hh.1]
  exact hh.2

theorem Radial.eq_profile (h : Radial δ f) {z : ℝ × ℝ} (hz : z ∈ disc δ) :
    f z = profile f (ψ z) :=
  h z hz _ (axis_mem (mem_flux hz)) (psi_sqrt (psi_nn _)).symm

theorem smooth_profile (hf : ContDiffOn ℝ ∞ f (disc δ)) (hr : Radial δ f) :
    ContDiffOn ℝ ∞ (profile f) (Ico 0 δ) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hp
  · subst x
    have hδ := hx.2
    let r := Real.sqrt (2 * δ)
    have hpos : 0 < r := by unfold r; positivity
    have hsq : r ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
    have hm : ∀ t ∈ Ioo (-r) r, (t, (0 : ℝ)) ∈ disc δ := by
      intro t ht
      change ψ _ < δ
      simp only [ψ, q]
      nlinarith [ht.1, ht.2]
    have heq (t : ℝ) : ψ (t, 0) = t * t / 2 := by simp only [ψ, q]; ring
    obtain ⟨G, η, b, hη, hb, -, hG, hmatch⟩ :=
      PrimitiveRank.even_profile (fun t => f (t, 0)) (fun t => t * t / 2) id r 1 hpos
        one_pos (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn hm)
        (by fun_prop) (by simp)
        (fun t _ => by
          convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2 using 1
          simp) rfl (hasDerivAt_id 0)
        (fun t ht t' ht' e => hr _ (hm _ ht) _ (hm _ ht') (by rw [heq, heq]; exact e))
    have hy : Ico (0 : ℝ) δ ∩ Iio (min η (b ^ 2 / 2)) ∈ 𝓝[Ico 0 δ] 0 :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (lt_min hη (by positivity))))
    have hsmall : Ico (0 : ℝ) δ ∩ Iio (min η (b ^ 2 / 2)) ⊆ Ico 0 η :=
      fun _ hu => ⟨hu.1.1, (lt_min_iff.mp hu.2).1⟩
    refine ((hG 0 ⟨le_rfl, hη⟩).mono_of_mem_nhdsWithin
      (mem_of_superset hy hsmall)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hy] with u hu
    have h0 := hu.1.1
    have hlt := (lt_min_iff.mp hu.2).2
    have hs := Real.sq_sqrt (show 0 ≤ 2 * u by positivity)
    have hle : Real.sqrt (2 * u) ≤ b := by nlinarith
    have h1 := (hmatch _ ⟨Real.sqrt_nonneg _, hle⟩).2
    rw [← sq, hs, mul_div_cancel_left₀ _ two_ne_zero] at h1
    exact h1
  · have hs : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.sqrt (2 * t), (0 : ℝ))) x :=
      ((contDiffAt_const.mul contDiffAt_id).sqrt (show 2 * x ≠ 0 by positivity)).prodMk contDiffAt_const
    exact ((hf.contDiffAt ((open_disc _).mem_nhds (axis_mem hx))).comp x hs).contDiffWithinAt

end

end QS.DefiniteDisk.Chart
