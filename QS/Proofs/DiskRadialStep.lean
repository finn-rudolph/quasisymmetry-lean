module

public import QS.Defs.DiskTransport
public import QS.Proofs.DiskRadialGauge
public import QS.Proofs.DiskRadialChart
import QS.Proofs.DiskRadialBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The second conclusion of `RadialTransport`: the gauge `c03 = 0`, `⟨β⟩ = 0` is reached
by the translated disk `shiftDisk d (-c03) V δ'` of `QS.Proofs.DiskRadialGauge`. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set Filter Topology
open scoped ContDiff

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}

/-- Rotating the unit vertical by the inverse change of phase. -/
private noncomputable def unitV (c v : ℝ) : ℝ × ℝ :=
  (sin (c * v * v), cos (c * v * v))

private theorem unitV_data (c : ℝ) :
    deriv (unitV c) 0 = 0 ∧ iteratedDeriv 2 (unitV c) 0 = (2 * c, 0) := by
  have hu (v : ℝ) : HasDerivAt (fun x => c * x * x) (2 * c * v) v := by
    convert ((hasDerivAt_id' v).const_mul c).fun_mul (hasDerivAt_id' v) using 1
    ring
  have he : deriv (unitV c) =
      fun v => (cos (c * v * v) * (2 * c * v), -sin (c * v * v) * (2 * c * v)) :=
    funext fun v => ((hu v).sin.prodMk (hu v).cos).deriv
  have ht := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)
  rw [iteratedDeriv_succ, iteratedDeriv_one, he]
  have h := (((hu 0).cos.fun_mul ht).prodMk ((hu 0).sin.neg.fun_mul ht)).deriv
  exact ⟨by simp, by simpa using h⟩

private theorem vertical_smul (c : ℝ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun v => v • unitV c v) 0 =
      (k + 1) • iteratedDeriv k (unitV c) 0 := by
  have hu : ContDiff ℝ (↑(k + 1)) (unitV c) := by unfold unitV; fun_prop
  have h := iteratedDerivWithin_smul (n := k + 1) (f := id)
    (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ contDiffAt_id.contDiffWithinAt
    (hu.contDiffAt.contDiffWithinAt)
  simp only [iteratedDerivWithin_univ] at h
  rw [Finset.sum_eq_single_of_mem 1 (by simp) (by
    intro i _ hi
    simp [iteratedDeriv_id, hi])] at h
  simpa [iteratedDeriv_id] using! h

private theorem vertical_third (hd : IsBoozerDisk U B p d) (c : ℝ) :
    iteratedDeriv 3 (fun v => d.b (v • unitV c v)) 0 =
      iteratedFDeriv ℝ 3 d.b 0 (fun _ => (0, 1)) + 6 * c := by
  let γ := fun v => v • unitV c v
  have hg : ContDiffAt ℝ 3 γ 0 := by unfold γ unitV; fun_prop
  have h0 : γ 0 = 0 := zero_smul _ _
  have h1 : deriv γ 0 = (0, 1) := by
    simpa [unitV, γ] using vertical_smul c 0
  have h2 : iteratedDeriv 2 γ 0 = 0 := by
    simpa [γ, (unitV_data c).1] using vertical_smul c 1
  have h3 : iteratedDeriv 3 γ 0 = (6 * c, 0) := by
    change iteratedDeriv (2 + 1) (fun v => v • unitV c v) 0 = _
    rw [vertical_smul, (unitV_data c).2]
    ext <;> simp; ring
  have hb : ContDiffAt ℝ 3 d.b (γ 0) := by
    rw [h0]
    have hz : (0 : ℝ × ℝ) ∈ d.disk := by simpa [disk, ψ, q] using hd.flux_pos
    exact (hd.smooth_strength.contDiffAt ((isOpen_disk d).mem_nhds hz)).of_le (by simp)
  change iteratedDeriv 3 (d.b ∘ γ) 0 = _
  rw [iteratedDeriv_vcomp_three hb hg, h0, h1, h2, h3, hd.linear_strength,
    ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) (by simp),
    ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) (by simp)]
  simp

/-- The old linear strength contributes `+ c q v` at degree three. -/
public theorem shift_c03 (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ} :
    (shiftDisk d c V δ').c03 = d.c03 + c := by
  have he (a v : ℝ) : turn (-a * q (0, v)) (0, v) = v • unitV a v := by
    simp [turn, q, unitV, pow_two, ← mul_assoc, mul_comm v]
  have hz (v : ℝ) : ((0, v) : ℝ × ℝ) = v • unitV 0 v := by simp [unitV]
  unfold c03
  simp only [shiftDisk, he, show (fun v : ℝ => d.b (0, v)) =
    (fun v => d.b (v • unitV 0 v)) from funext fun v => congrArg d.b (hz v), vertical_third hd]
  ring


/-- The second conclusion of `RadialTransport`. -/
public theorem gauge_step (hd : IsBoozerDisk U B p d) (hF : d.HasRadialForce) :
    ∃ (e : BoozerDisk) (V : ℝ → ℝ), IsBoozerDisk U B p e ∧ d.IsGaugeChange e V ∧ e.InGauge := by
  obtain ⟨f, hf, hfeq⟩ := hF.mean_profile
  set c := -d.c03 with hc
  -- shrink so that `G > 1/2`
  have hGc : ContinuousWithinAt d.G (Ico 0 d.δ) 0 :=
    hd.smooth_G.continuousOn.continuousWithinAt ⟨le_rfl, hd.flux_pos⟩
  have hev : ∀ᶠ h in 𝓝[Ico 0 d.δ] (0 : ℝ), 1 / 2 < d.G h :=
    hGc.eventually (lt_mem_nhds (by rw [hd.longitudinal_unit]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ' := min d.δ ε with hδ'
  have hδ'pos : 0 < δ' := lt_min hd.flux_pos hε
  have hδδ : δ' ≤ d.δ := min_le_left _ _
  have hGpos : ∀ h ∈ Ico 0 δ', 1 / 2 < d.G h := by
    intro h hh
    apply hball
    refine ⟨?_, hh.1, lt_of_lt_of_le hh.2 hδδ⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
    exact lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hsub : Ico 0 δ' ⊆ Ico 0 d.δ := Ico_subset_Ico_right hδδ
  -- the translation profile
  set g : ℝ → ℝ := fun h => (f h - 2 * c * d.I h) / d.G h with hgdef
  have hg : ContDiffOn ℝ ∞ g (Ico 0 δ') :=
    ((hf.mono hsub).sub (contDiffOn_const.mul (hd.smooth_I.mono hsub))).div
      (hd.smooth_G.mono hsub) (fun h hh => by linarith [hGpos h hh])
  obtain ⟨V, hV0, hV, hVd⟩ := exists_primitive hδ'pos hg
  refine ⟨shiftDisk d c V δ', V,
    shift_isBoozerDisk hd hδ'pos hδδ hV0 hV (fun h hh => (hVd h hh).differentiableAt),
    shift_isGaugeChange hδδ hV0 hV, ?_, ?_⟩
  · rw [shift_c03 hd, hc]; ring
  · intro y hy
    have hy' : ψ y.2 < δ' := mem_domain.1 hy
    have hh : ψ y.2 ∈ Ico 0 δ' := ⟨ψ_nonneg _, hy'⟩
    have hud : unshift c V y ∈ d.domain := by
      rw [mem_domain, ψ_unshift]; exact lt_of_lt_of_le hy' hδδ
    rw [shift_mean hd hδδ hy', hfeq _ hud, ψ_unshift, slope_of_hasDerivAt (ψ_nonneg _) (hVd _ hh),
      hgdef]
    have := hGpos _ hh
    field_simp
    ring

end DiskRadial
end QS
