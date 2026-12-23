module

public import QS.Proofs.FlatFrontierSignal
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Gain one factor of the slope by taking one marked derivative and
undoing an azimuthal derivative by periodicity. The estimates are uniform
over all slopes and use no continuation outside a component. -/

public section

namespace QS.FrontierMarked

open Set Real FlatCollar FrontierPeriodic Filter Topology
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {f g : E3 → ℝ} {k : ℤ × ℤ}
include hv hG

theorem gain_one (hf : ContDiffOn ℝ ∞ f d.V) (hg : ContDiffOn ℝ ∞ g d.V)
    (he : ∀ x ∈ d.V, step d (z d) g x = f x)
    {r : ℝ} {J : Set ℝ} (hJ : d.IsSlopeComponent ε k J r) (hi : d.SlopeInvariant J k r f)
    {y : Domain} (hy : y.1 ∈ J) (i : ℕ) {c : ℝ} (hc : 0 ≤ c) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ p : Domain, p.1 = y.1 → c * ‖iteratedFDeriv ℝ i (read d G (step d k f)) p‖ ≤ L) :
    c * |r| * ‖iteratedFDeriv ℝ i (read d G f) y‖ ≤ L * (2*π) := by
  have ht : 0 ≤ c * |r| := by positivity
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    positivity
  have hsub : J ⊆ Icc 0 ε := fun _ => hJ.mem_strip
  have hsf := read_smooth hv hG hsub hf
  have hsg := read_smooth hv hG hsub hg
  have hb' (p : Domain) (hp : p.1 = y.1) :
      ‖iteratedFDeriv ℝ i (dir e (read d G f)) p‖ ≤ L / (c * |r|) := by
    have h := hb p hp
    rw [read_slope_norm hv hG hf hJ hi (by rwa [hp]), ← mul_assoc, mul_comm] at h
    exact (le_div_iff₀ hpos).mpr h
  have h := estimate hJ.open' hsg hsf (hsf.dir hJ.open' e)
    (fun p hp => read_primitive hv hG hg he (hsub hp)) (fun _ _ => rfl)
    (div_nonneg hL ht) hy i hb'
  calc
    _ ≤ c * |r| * (L / (c * |r|) * (2*π)) := mul_le_mul_of_nonneg_left h ht
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']

/-- The linear estimate is preserved by any polynomial weight in the slope
when the signal is a marked Z derivative. -/
theorem weighted (hC : d.ClosureRules) (k : ℤ × ℤ) (hf : ContDiffOn ℝ ∞ f d.V)
    (hg : ContDiffOn ℝ ∞ g d.V) (he : ∀ x ∈ d.V, step d (z d) g x = f x)
    (hb : d.ScalarBound 1 f) (j m : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, ∀ J r, d.IsSlopeComponent ε k J r →
      d.SlopeInvariant J k r f → ∀ y ∈ strip τ, y.1 ∈ J → ∀ i ≤ m,
      |r| ^ j * ‖iteratedFDeriv ℝ i (read d G f) y‖ ≤ C * d.F τ ^ (1-γ) := by
  induction j generalizing f g with
  | zero =>
    obtain ⟨C,hC',η,hη,h⟩ := (read_bound hv hG hC hf hb).2 m γ hγ hγ' hγ'
    refine ⟨C,hC',η,hη,fun τ hτ _ _ _ _ y hy _ i hi => ?_⟩
    rw [pow_zero, one_mul]
    exact h τ hτ _ rfl y hy i hi
  | succ j ih =>
    have he' : ∀ x ∈ d.V, step d (z d) (step d k g) x = step d k f x := by
      intro x hx
      rw [step_comm hv hg (z d) k hx]
      have h : step d (z d) g =ᶠ[nhds x] f :=
        Filter.eventually_of_mem (hv.frontier.band.label.isOpen.mem_nhds hx) he
      exact DFunLike.congr_fun h.fderiv_eq _
    obtain ⟨C,hC',η,hη,h⟩ := ih (smooth_step hv k hf) (smooth_step hv k hg) he'
      (step_bound hv k hf hb)
    refine ⟨C * (2*π), by positivity, η, hη, ?_⟩
    intro τ hτ J r hJ hi y hy hyJ i hm
    have hx := d.F_nonneg_of_valid hv τ ⟨hτ.1,hτ.2.trans hη.2⟩
    rw [pow_succ, mul_right_comm C]
    refine gain_one hv hG hf hg he hJ hi hyJ i (by positivity) (by positivity) ?_
    intro p hp
    exact h τ hτ J r hJ (step_invariant hv hf hi k) p
      ⟨by rw [hp]; exact hy.1,trivial⟩ (by rwa [hp]) i hm

theorem weighted_norm (hC : d.ClosureRules) (k : ℤ × ℤ) (hf : ContDiffOn ℝ ∞ f d.V)
    (hg : ContDiffOn ℝ ∞ g d.V) (he : ∀ x ∈ d.V, step d (z d) g x = f x)
    (hb : d.ScalarBound 1 f) (j m : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, ∀ J r, d.IsSlopeComponent ε k J r →
      d.SlopeInvariant J k r f → ∀ y ∈ strip τ, y.1 ∈ J → ∀ i ≤ m,
      slopeNorm r ^ j * ‖iteratedFDeriv ℝ i (read d G f) y‖ ≤ C * d.F τ ^ (1-γ) := by
  obtain ⟨C,hC',η,hη,h⟩ := weighted hv hG hC k hf hg he hb j m γ hγ hγ'
  obtain ⟨D,hD,δ,hδ,h'⟩ := (read_bound hv hG hC hf hb).2 m γ hγ hγ' hγ'
  refine ⟨2^j * (C+D),by positivity,min η δ,⟨lt_min hη.1 hδ.1,
    (min_le_left _ _).trans hη.2⟩,?_⟩
  intro τ hτ J r hJ hi y hy hyJ i hm
  have hτ' : τ ∈ Ioc 0 η := ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩
  have h1 := h τ hτ' J r hJ hi y hy hyJ i hm
  have h2 := h' τ ⟨hτ.1,hτ.2.trans (min_le_right _ _)⟩ _ rfl y hy i hm
  have hn : slopeNorm r ≤ 2 * max 1 |r| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg r) (le_max_right (1:ℝ) |r|) 2
    rw [sq_abs] at hsq
    nlinarith [le_max_left (1:ℝ) |r|]
  have hx := d.F_nonneg_of_valid hv τ ⟨hτ.1,hτ'.2.trans hη.2⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (slopeNorm_pos r).le hn j)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc, mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |r| 1 with hle|hle
  · rw [max_eq_left hle,one_pow,one_mul]
    exact h2.trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_right hle]
    exact h1.trans (le_add_of_nonneg_right (by positivity))

theorem weighted_sigma (hC : d.ClosureRules) (k : ℤ × ℤ) (hs : d.ScalarBound 1 d.sigmaA)
    (j : ℕ) :
    d.BoundOn 1 {p | ∃ J r, d.IsSlopeComponent ε k J r ∧
      p = (J, fun y => ((slopeNorm r ^ j : ℝ) : ℂ) * d.sigma G y)} := by
  have he : ∀ x ∈ d.V, step d (z d) (FrontierJets.logField d) x = d.sigmaA x := by
    intro x hx
    have h : d.Z x = axis d (z d) x :=
      Translation.gen_eq hv.frontier.band hv.frontier.translation hx
    unfold sigmaA translationSigma
    rw [h]
    rfl
  have hd := read_smooth hv hG (J := Icc 0 ε) subset_rfl hv.sigma_smooth
  have heq (r : ℝ) : (fun y => ((slopeNorm r ^ j : ℝ) : ℂ) * d.sigma G y) =
      (slopeNorm r ^ j) • read d G d.sigmaA := by
    funext y
    rw [Pi.smul_apply,Complex.real_smul]
    rfl
  constructor
  · refine ⟨ε,⟨hG.width,hG.le_width⟩,?_⟩
    rintro _ ⟨J,r,hJ,rfl⟩ y hy _
    rw [heq]
    exact (hd.smooth _ hy.1).const_smul (slopeNorm r ^ j)
  · intro m γ hγ hγ' _
    obtain ⟨C,hC',η,hη,h⟩ := weighted_norm hv hG hC k hv.sigma_smooth
      (FrontierJets.smooth_log hv) he hs j m γ hγ hγ'
    refine ⟨C,hC',η,hη,?_⟩
    rintro τ hτ _ ⟨J,r,hJ,rfl⟩ y hy hyJ i hm
    dsimp only at hyJ ⊢
    rw [heq,iteratedFDeriv_const_smul_apply (contDiffAt_infty.mp
      (hd.smooth _ (hJ.mem_strip hyJ)) i),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (slopeNorm_pos r).le j)]
    exact h τ hτ J r hJ hJ.sigma y hy hyJ i hm

end QS.FrontierMarked
