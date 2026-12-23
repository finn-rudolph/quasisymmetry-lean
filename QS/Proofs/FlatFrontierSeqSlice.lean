module

public import QS.Proofs.FlatFrontierSeqJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Smooth parameter dependence of transverse derivatives, and exponentials
of phases with subpower frequencies. -/

@[expose] public section

namespace QS.FrontierSeq

open Filter Topology
open scoped ContDiff

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def dx (f : P × ℝ → F) (z : P × ℝ) :=
  deriv (fun v => f (z.1,v)) z.2

theorem smooth_dx {f : P × ℝ → F} {z : P × ℝ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dx f) z := by
  have hh : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (0,1)) z :=
    (h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [(h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with w hw
  have hl : HasDerivAt (fun v => (w.1,v)) (0,1) w.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hw.differentiableAt_one.hasFDerivAt.comp_hasDerivAt _ hl).deriv

theorem smooth_slice {f : P × ℝ → F} {z : P × ℝ} (h : ContDiffAt ℝ ∞ f z) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun w : P × ℝ => iteratedDeriv j (fun t => f (w.1,t)) w.2) z := by
  induction j with
  | zero => simpa
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact smooth_dx ih

variable {s : Scale} {x : ℕ → ℝ} {a : ℝ} {p : ℕ → P} {b : P}

theorem slice_limit {f : P × ℝ → F} (h : ContDiffAt ℝ ∞ f (b,a))
    (hp : Tendsto p atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 a)) (j : ℕ) :
    Tendsto (fun i => iteratedDeriv j (fun t => f (p i,t)) (x i)) atTop
      (𝓝 (iteratedDeriv j (fun t => f (b,t)) a)) :=
  (smooth_slice h j).continuousAt.tendsto.comp (hp.prodMk_nhds hx)

namespace Scale

theorem regular (s : Scale) {f : P × ℝ → ℂ} (h : ContDiffAt ℝ ∞ f (b,a))
    (hp : Tendsto p atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 a))
    (hs : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ f (p i,x i)) :
    s.Jet x 0 (fun i t => f (p i,t)) := by
  refine ⟨?_,fun j => s.limit (slice_limit h hp hx j)⟩
  filter_upwards [hs] with i hi
  exact hi.comp (x i) (contDiffAt_const.prodMk contDiffAt_id)

theorem ordinary (s : Scale) {f : ℝ → ℂ} (h : ContDiffAt ℝ ∞ f a)
    (hx : Tendsto x atTop (𝓝 a)) (hs : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ f (x i)) :
    s.Jet x 0 (fun _ => f) :=
  s.regular (f := fun z : ℝ × ℝ => f z.2) (h.comp (0,a) contDiffAt_snd)
    tendsto_const_nhds hx (hs.mono fun i hi => hi.comp (0,x i) contDiffAt_snd)

theorem Jet.exp_unit {f : Curve} (hf : s.Jet x 0 f)
    (hu : ∀ᶠ i in atTop, ‖Complex.exp (f i (x i))‖ = 1) :
    s.Jet x 0 (fun i y => Complex.exp (f i y)) := by
  have he : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (fun y => Complex.exp (f i y)) (x i) :=
    hf.smooth.mono fun _ h => h.cexp
  refine ⟨he,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact s.bounded (C := 1) (hu.mono fun _ h => h.le)
    | succ j =>
      have H (l : ℕ) (hl : l ∈ Finset.range (j+1)) :=
        ((ih l (Finset.mem_range.mp hl)).const_mul (j.choose l)).right (hf.diff.bound (j-l))
      refine (Scale.sum (Finset.range (j+1)) (f := fun l i =>
        (j.choose l : ℂ) * iteratedDeriv l (fun y => Complex.exp (f i y)) (x i) *
        iteratedDeriv (j-l) (deriv (f i)) (x i)) H).congr ?_
      filter_upwards [hf.smooth,he] with i hi hi'
      have h : deriv (fun y => Complex.exp (f i y)) =ᶠ[𝓝 (x i)]
          (fun y => Complex.exp (f i y)) * deriv (f i) := by
        filter_upwards [(hi.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy
        exact hy.differentiableAt_one.hasDerivAt.cexp.deriv
      rw [iteratedDeriv_succ',h.iteratedDeriv_eq j,iteratedDeriv_mul
        (hi'.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) ((smooth_deriv hi).of_le (by simp))]

end Scale

end QS.FrontierSeq
