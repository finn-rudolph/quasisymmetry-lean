module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
import QS.Proofs.JointBoozerFamily
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-! The global orientation of `RegularAngularAction` (`statements/RegularAngularAction.md`).

On each leaf the profile pair `(A₀(t), a₀(t))` of a primitive representation is determined up
to one sign, and near each point of the regular interval some choice of signs is smooth (a
smooth joint family with a fixed primitive pair, from `JointBoozerAtlas`).
`exists_smooth_sign` glues these local choices into one sign function on the whole interval
`I`.

The square `z(t) = (A₀(t) + i a₀(t))²` does not depend on the signs, so it is continuous on
`I` and nowhere zero. An open interval is simply connected (it is convex, hence contractible),
so Mathlib's `Complex.exists_continuousOn_pow_eq` gives a continuous square root `f` of `z` on
`I`. Then `f = ε (A₀ + i a₀)` with `ε = ±1`, and near each point `f` is a constant sign times
the smooth local choice (a continuous `±1`-valued ratio on a small interval). -/

public section

namespace QS.RegularAction

open scoped ContDiff Topology
open Filter

/-- An open interval is simply connected. -/
private theorem isSimplyConnected_of_ordConnected {I : Set ℝ} (hIc : I.OrdConnected) (hIne : I.Nonempty) :
    IsSimplyConnected I :=
  @SimplyConnectedSpace.ofContractible I _ ((convex_iff_ordConnected.2 hIc).contractibleSpace hIne)

private theorem cpx_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

private theorem cpx_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

private theorem cpx_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  rw [cpx_re, Complex.zero_re] at h1
  rw [cpx_im, Complex.zero_im] at h2
  rcases h with h | h <;> contradiction

/-- **Global sign.** Pairs `(A₀, a₀)` that are nowhere `(0, 0)` on an open interval and locally
smooth up to sign have a smooth global choice of signs. -/
theorem exists_smooth_sign {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected) (hIne : I.Nonempty)
    {A₀ a₀ : ℝ → ℝ} (hne : ∀ t ∈ I, A₀ t ≠ 0 ∨ a₀ t ≠ 0)
    (hloc : ∀ t ∈ I, ∃ D : Set ℝ, IsOpen D ∧ t ∈ D ∧ ∃ A₁ a₁ : ℝ → ℝ, ContDiffOn ℝ ∞ A₁ D ∧
      ContDiffOn ℝ ∞ a₁ D ∧ ∀ r ∈ D ∩ I, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ A₁ r = σ * A₀ r ∧
        a₁ r = σ * a₀ r) :
    ∃ ε : ℝ → ℝ, (∀ t ∈ I, ε t = 1 ∨ ε t = -1) ∧ ContDiffOn ℝ ∞ (fun t => ε t * A₀ t) I ∧
      ContDiffOn ℝ ∞ (fun t => ε t * a₀ t) I := by
  classical
  set z₀ : ℝ → ℂ := fun t => (A₀ t : ℂ) + (a₀ t : ℂ) * Complex.I with hz₀
  -- the square does not see the signs, so it is continuous
  have hg : ContinuousOn (fun t => z₀ t ^ 2) I := by
    intro t ht
    obtain ⟨D, hDo, htD, A₁, a₁, hA₁, ha₁, hσ⟩ := hloc t ht
    have hcA : ContinuousAt A₁ t := hA₁.continuousOn.continuousAt (hDo.mem_nhds htD)
    have hca : ContinuousAt a₁ t := ha₁.continuousOn.continuousAt (hDo.mem_nhds htD)
    have hc : ContinuousAt (fun r => ((A₁ r : ℂ) + (a₁ r : ℂ) * Complex.I) ^ 2) t :=
      (((Complex.continuous_ofReal.continuousAt.comp hcA).add
        ((Complex.continuous_ofReal.continuousAt.comp hca).mul continuousAt_const)).pow 2)
    apply ContinuousAt.continuousWithinAt
    refine hc.congr ?_
    filter_upwards [inter_mem (hDo.mem_nhds htD) (hIo.mem_nhds ht)] with r hr
    obtain ⟨σ, hσ1, h1, h2⟩ := hσ r hr
    simp only [z₀, h1, h2]
    rcases hσ1 with rfl | rfl <;> push_cast <;> ring
  have h0 : (0 : ℂ) ∉ (fun t => z₀ t ^ 2) '' I := by
    rintro ⟨t, ht, h⟩
    exact cpx_ne_zero (hne t ht) (pow_eq_zero_iff two_ne_zero |>.1 h)
  obtain ⟨f, hfc, hf⟩ :=
    Complex.exists_continuousOn_pow_eq (isSimplyConnected_of_ordConnected hIc hIne) hIo hg h0
      two_ne_zero
  set ε : ℝ → ℝ := fun t => if f t = z₀ t then 1 else -1 with hε
  have hfε : ∀ t, f t = (ε t : ℂ) * z₀ t := by
    intro t
    by_cases h' : f t = z₀ t
    · have : ε t = 1 := by simp [ε, h']
      rw [this, h']; simp
    · have : ε t = -1 := by simp [ε, h']
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hf t) with h | h
      · exact absurd h h'
      · rw [this, h]; simp
  have hre : ∀ t, (f t).re = ε t * A₀ t := fun t => by rw [hfε t]; simp [z₀]
  have him : ∀ t, (f t).im = ε t * a₀ t := fun t => by rw [hfε t]; simp [z₀]
  -- near each point `f` is a constant sign times a smooth local choice
  have key : ∀ t ∈ I, ∃ c : ℝ, ∃ A₁ a₁ : ℝ → ℝ, ContDiffAt ℝ ∞ A₁ t ∧ ContDiffAt ℝ ∞ a₁ t ∧
      ∀ᶠ r in 𝓝 t, (f r).re = c * A₁ r ∧ (f r).im = c * a₁ r := by
    intro t ht
    obtain ⟨D, hDo, htD, A₁, a₁, hA₁, ha₁, hσ⟩ := hloc t ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hDo.inter hIo) t ⟨htD, ht⟩
    set J := Metric.ball t δ
    have hJo : IsOpen J := Metric.isOpen_ball
    have hJc : IsPreconnected J := (convex_ball t δ).isPreconnected
    have htJ : t ∈ J := Metric.mem_ball_self hδ
    have hden : ∀ r ∈ J, A₁ r ^ 2 + a₁ r ^ 2 ≠ 0 := by
      intro r hr
      obtain ⟨σ, hσ1, h1, h2⟩ := hσ r (hball hr)
      have hσ0 : σ ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
      rcases hne r (hball hr).2 with hn | hn
      · have : A₁ r ≠ 0 := by rw [h1]; exact mul_ne_zero hσ0 hn
        positivity
      · have : a₁ r ≠ 0 := by rw [h2]; exact mul_ne_zero hσ0 hn
        positivity
    -- the sign relating `f` to the local choice
    have hsgn : ∀ r ∈ J, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ (f r).re = c * A₁ r ∧ (f r).im = c * a₁ r := by
      intro r hr
      obtain ⟨σ, hσ1, h1, h2⟩ := hσ r (hball hr)
      have hε1 : ε r = 1 ∨ ε r = -1 := by
        by_cases h : f r = z₀ r <;> simp [ε, h]
      refine ⟨ε r * σ, ?_, ?_, ?_⟩
      · rcases hσ1 with rfl | rfl <;> rcases hε1 with h | h <;> rw [h] <;> norm_num
      · rw [hre, h1]; rcases hσ1 with rfl | rfl <;> ring
      · rw [him, h2]; rcases hσ1 with rfl | rfl <;> ring
    set τ : ℝ → ℝ := fun r => ((f r).re * A₁ r + (f r).im * a₁ r) / (A₁ r ^ 2 + a₁ r ^ 2)
    have hτ : ∀ r ∈ J, ∀ c : ℝ, (f r).re = c * A₁ r → (f r).im = c * a₁ r → τ r = c := by
      intro r hr c h1 h2
      simp only [τ, h1, h2]
      field_simp [hden r hr]
    have hτc : ContinuousOn τ J := by
      have hfJ : ContinuousOn f J := hfc.mono fun r hr => (hball hr).2
      have hAJ : ContinuousOn A₁ J := hA₁.continuousOn.mono fun r hr => (hball hr).1
      have haJ : ContinuousOn a₁ J := ha₁.continuousOn.mono fun r hr => (hball hr).1
      exact (((Complex.continuous_re.comp_continuousOn hfJ).mul hAJ).add
        ((Complex.continuous_im.comp_continuousOn hfJ).mul haJ)).div
        ((hAJ.pow 2).add (haJ.pow 2)) hden
    have hτint : ∀ r ∈ J, ∃ k : ℤ, τ r = k := by
      intro r hr
      obtain ⟨c, hc1, h1, h2⟩ := hsgn r hr
      rw [hτ r hr c h1 h2]
      rcases hc1 with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
    refine ⟨τ t, A₁, a₁, hA₁.contDiffAt (hDo.mem_nhds htD), ha₁.contDiffAt (hDo.mem_nhds htD), ?_⟩
    filter_upwards [hJo.mem_nhds htJ] with r hr
    obtain ⟨c, -, h1, h2⟩ := hsgn r hr
    have e := JointBoozer.eq_of_int_valued hJo hJc hτc hτint htJ hr
    rw [hτ r hr c h1 h2] at e
    rw [← e]
    exact ⟨h1, h2⟩
  have hreε : (fun t => ε t * A₀ t) = fun t => (f t).re := funext fun t => (hre t).symm
  have himε : (fun t => ε t * a₀ t) = fun t => (f t).im := funext fun t => (him t).symm
  refine ⟨ε, fun t _ => by by_cases h : f t = z₀ t <;> simp [ε, h], ?_, ?_⟩
  · rw [hreε]
    intro t ht
    obtain ⟨c, A₁, a₁, hA₁, -, hev⟩ := key t ht
    refine ContDiffAt.contDiffWithinAt ?_
    exact (contDiffAt_const.mul hA₁).congr_of_eventuallyEq (hev.mono fun r hr => hr.1)
  · rw [himε]
    intro t ht
    obtain ⟨c, A₁, a₁, -, ha₁, hev⟩ := key t ht
    refine ContDiffAt.contDiffWithinAt ?_
    exact (contDiffAt_const.mul ha₁).congr_of_eventuallyEq (hev.mono fun r hr => hr.2)

end QS.RegularAction
