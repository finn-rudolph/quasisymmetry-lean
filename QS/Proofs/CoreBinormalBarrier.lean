module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! A one-sided maximum principle for short excursions in a sublevel.
Only a local integral curve is used. The bound depends on the oscillation
of the test coordinate on the full compact set. -/

public section
namespace QS.CoreBinormal
open Filter Set
open scoped Topology

variable {S : Set E3} {Z : E3 → E3} {h b g : E3 → ℝ} {δ : ℝ}

/-- At each point one can follow Z locally, staying in S whenever h does not increase. -/
@[expose] def CanDescend (S : Set E3) (h : E3 → ℝ) (Z : E3 → E3) : Prop :=
  ∀ y ∈ S, ∃ α : ℝ → E3, α 0 = y ∧ HasDerivAt α (Z y) 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), h (α t) ≤ h y → α t ∈ S

private theorem increases {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
    self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  simp only [zero_add, smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_pos.mpr ht0).le)

private theorem at_barrier_max {y : E3} (hy : y ∈ S)
    (hc : CanDescend S h Z)
    (ha : ContinuousAt (fun z => fderiv ℝ h z (Z z)) y)
    (hh : DifferentiableAt ℝ h y) (hg : DifferentiableAt ℝ g y)
    {σ : ℝ} (hp : 0 ≤ σ * fderiv ℝ h y (Z y)) (hd : σ * fderiv ℝ g y (Z y) < 0)
    (hm : ∀ z ∈ S, 0 ≤ σ * fderiv ℝ h z (Z z) → g z ≤ g y) :
    σ * fderiv ℝ h y (Z y) = 0 := by
  by_contra hne
  have hp' := lt_of_le_of_ne hp (Ne.symm hne)
  obtain ⟨α, h0, hα, hmα⟩ := hc y hy
  let γ := fun t : ℝ => α (-σ * t)
  have he : γ 0 = y := by simp [γ, h0]
  have hdγ : HasDerivAt γ ((-σ) • Z y) 0 := by
    have hd' : HasDerivAt (fun t : ℝ => -σ * t) (-σ) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-σ)
    exact (show HasDerivAt α (Z y) (-σ * 0) by simpa using hα).scomp 0 hd'
  have hdec : ∀ᶠ t in 𝓝[>] (0:ℝ), h (γ t) ≤ h y := by
    have h1 := (show DifferentiableAt ℝ h (γ 0) by rwa [he]).hasFDerivAt.comp_hasDerivAt 0 hdγ
    have h2 := increases h1.neg (by
      rw [he, map_smul, smul_eq_mul, neg_mul, neg_neg]
      exact hp')
    filter_upwards [h2] with t ht
    simpa [Function.comp_apply, he] using ht.le
  have hinc : ∀ᶠ t in 𝓝[>] (0:ℝ), g y < g (γ t) := by
    have h1 := (show DifferentiableAt ℝ g (γ 0) by rwa [he]).hasFDerivAt.comp_hasDerivAt 0 hdγ
    have h2 := increases h1 (by rw [he, map_smul, smul_eq_mul, neg_mul]; exact neg_pos.mpr hd)
    simpa only [Function.comp_apply, he] using h2
  have hpa : ∀ᶠ t in 𝓝 (0:ℝ), 0 < σ * fderiv ℝ h (γ t) (Z (γ t)) := by
    have hγ : Tendsto γ (𝓝 0) (𝓝 y) := by rw [← he]; exact hdγ.continuousAt
    exact hγ.eventually ((continuousAt_const.mul ha).eventually (lt_mem_nhds hp'))
  have hm' : ∀ᶠ t in 𝓝 (0:ℝ), h (γ t) ≤ h y → γ t ∈ S := by
    have h0' : Tendsto (fun t : ℝ => -σ * t) (𝓝 0) (𝓝 0) := by
      have ht : Continuous (fun t : ℝ => -σ * t) := continuous_const.mul continuous_id
      have ht0 := ht.tendsto 0
      rw [mul_zero] at ht0
      exact ht0
    exact h0'.eventually hmα
  obtain ⟨t, ht, hi, hp'', hm''⟩ := (hdec.and (hinc.and ((hpa.and hm').filter_mono
    nhdsWithin_le_nhds))).exists
  exact hi.not_ge (hm _ (hm'' ht) hp''.le)

private theorem pick_sign (a : ℝ) : ∃ σ : ℝ, |σ| = 1 ∧ σ * a = |a| := by
  rcases le_total 0 a with ha | ha
  · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg ha]⟩
  · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos ha]⟩

theorem barrier (hs : IsCompact S) (hc : CanDescend S h Z)
    (ha : ∀ y ∈ S, ContinuousAt (fun z => fderiv ℝ h z (Z z)) y)
    (hh : ∀ y ∈ S, DifferentiableAt ℝ h y) (hg : ∀ y ∈ S, DifferentiableAt ℝ g y)
    (hb : ∀ y ∈ S, DifferentiableAt ℝ b y)
    (hd : ∀ y ∈ S, |fderiv ℝ g y (Z y)| < fderiv ℝ b y (Z y))
    (hbδ : ∀ y ∈ S, |b y| ≤ δ) {x : E3} (hx : x ∈ S) :
    ∃ y ∈ S, fderiv ℝ h y (Z y) = 0 ∧ |g x| ≤ |g y| + 2 * δ := by
  obtain ⟨σ, hσ, hsx⟩ := pick_sign (fderiv ℝ h x (Z x))
  obtain ⟨τ, hτ, htx⟩ := pick_sign (g x)
  let Q := fun z => σ * fderiv ℝ h z (Z z)
  let G := fun z => τ * g z - σ * b z
  have dG (z) (hz : z ∈ S) : DifferentiableAt ℝ G z :=
    ((hg z hz).const_mul _).sub ((hb z hz).const_mul _)
  have hq : ContinuousOn Q S := fun y hy =>
    (continuousAt_const.mul (ha y hy)).continuousWithinAt
  have hs' : IsCompact (S ∩ Q ⁻¹' Ici 0) :=
    hs.of_isClosed_subset (hq.preimage_isClosed_of_isClosed hs.isClosed isClosed_Ici)
      inter_subset_left
  have hx' : x ∈ S ∩ Q ⁻¹' Ici 0 := ⟨hx, by change 0 ≤ _ * _; rw [hsx]; exact abs_nonneg _⟩
  obtain ⟨y, hy, hm⟩ := hs'.exists_isMaxOn ⟨x, hx'⟩
    (fun z hz => (dG z hz.1).continuousAt.continuousWithinAt)
  have hσ2 : σ * σ = 1 := by rw [← sq, ← sq_abs, hσ, one_pow]
  have hD : σ * fderiv ℝ G y (Z y) < 0 := by
    unfold G
    rw [fderiv_fun_sub ((hg y hy.1).const_mul _) ((hb y hy.1).const_mul _),
      fderiv_const_mul (hg y hy.1), fderiv_const_mul (hb y hy.1), sub_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc σ σ, hσ2, one_mul]
    apply sub_neg.mpr
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul, abs_mul, hσ, hτ, one_mul, one_mul]
    exact hd y hy.1
  have ha0 := at_barrier_max hy.1 hc (ha y hy.1) (hh y hy.1) (dG y hy.1)
    (σ := σ) hy.2 hD (fun z hz hqz => hm ⟨hz, hqz⟩)
  have hn : σ ≠ 0 := by intro h0; simp [h0] at hσ
  refine ⟨y, hy.1, (mul_eq_zero.mp ha0).resolve_left hn, ?_⟩
  have hbx : |σ * b x| ≤ δ := by rw [abs_mul, hσ, one_mul]; exact hbδ x hx
  have hby : |σ * b y| ≤ δ := by rw [abs_mul, hσ, one_mul]; exact hbδ y hy.1
  have hgy : τ * g y ≤ |g y| := by
    apply (le_abs_self _).trans
    rw [abs_mul, hτ, one_mul]
  have hxy : G x ≤ G y := hm hx'
  unfold G at hxy
  linarith [(abs_le.mp hbx).2, (abs_le.mp hby).1]

end QS.CoreBinormal
