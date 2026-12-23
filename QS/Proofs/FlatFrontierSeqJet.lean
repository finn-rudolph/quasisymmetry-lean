module

public import QS.Proofs.FlatFrontierAsymptotic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A differential calculus of one-variable errors along a sequence. -/

@[expose] public section

namespace QS.FrontierSeq.Scale

open Filter Topology
open scoped ContDiff

abbrev Curve := ℕ → ℝ → ℂ

structure Jet (s : Scale) (x : ℕ → ℝ) (k : ℝ) (f : Curve) : Prop where
  smooth : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) (x i)
  bound : ∀ j, s.Ord k (fun i => iteratedDeriv j (f i) (x i))

variable {s : Scale} {x : ℕ → ℝ} {a b k : ℝ} {f g : Curve}

theorem Jet.value (hf : s.Jet x k f) : s.Ord k (fun i => f i (x i)) := by
  simpa using hf.bound 0

theorem Jet.weaken (hf : s.Jet x k f) (h : a ≤ k) : s.Jet x a f :=
  ⟨hf.smooth,fun j => (hf.bound j).weaken h⟩

theorem Jet.congr (hf : s.Jet x k f) (he : ∀ᶠ i in atTop, f i =ᶠ[𝓝 (x i)] g i) :
    s.Jet x k g := by
  constructor
  · filter_upwards [hf.smooth,he] with i hi h
    exact hi.congr_of_eventuallyEq h.symm
  · exact fun j => (hf.bound j).congr (he.mono fun _ h => h.iteratedDeriv_eq j)

theorem Jet.add (hf : s.Jet x k f) (hg : s.Jet x k g) : s.Jet x k (fun i y => f i y + g i y) := by
  constructor
  · filter_upwards [hf.smooth,hg.smooth] with i h h'
    exact h.add h'
  intro j
  refine ((hf.bound j).add (hg.bound j)).congr ?_
  filter_upwards [hf.smooth,hg.smooth] with i h h'
  exact (iteratedDeriv_add (n := j) (h.of_le (by simp)) (h'.of_le (by simp))).symm

theorem Jet.sub (hf : s.Jet x k f) (hg : s.Jet x k g) : s.Jet x k (fun i y => f i y - g i y) := by
  constructor
  · filter_upwards [hf.smooth,hg.smooth] with i h h'
    exact h.sub h'
  intro j
  refine ((hf.bound j).sub (hg.bound j)).congr ?_
  filter_upwards [hf.smooth,hg.smooth] with i h h'
  exact (iteratedDeriv_sub (n := j) (h.of_le (by simp)) (h'.of_le (by simp))).symm

theorem Jet.mul (hf : s.Jet x a f) (hg : s.Jet x b g) : s.Jet x (a+b) (fun i y => f i y * g i y) := by
  constructor
  · filter_upwards [hf.smooth,hg.smooth] with i h h'
    exact h.mul h'
  intro j
  have H (l : ℕ) := ((hf.bound l).const_mul (j.choose l)).mul (hg.bound (j-l))
  refine (Scale.sum (Finset.range (j+1)) (f := fun l i =>
    (j.choose l : ℂ) * iteratedDeriv l (f i) (x i) * iteratedDeriv (j-l) (g i) (x i))
    (fun l _ => H l)).congr ?_
  filter_upwards [hf.smooth,hg.smooth] with i h h'
  exact (iteratedDeriv_mul (n := j) (h.of_le (by simp)) (h'.of_le (by simp))).symm

theorem Jet.left (hf : s.Jet x k f) (hg : s.Jet x 0 g) :
    s.Jet x k (fun i y => g i y * f i y) := (hg.mul hf).weaken (by simp)

theorem Jet.right (hf : s.Jet x k f) (hg : s.Jet x 0 g) :
    s.Jet x k (fun i y => f i y * g i y) := (hf.mul hg).weaken (by simp)

theorem smooth_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ → F}
    {y : ℝ} (hh : ContDiffAt ℝ ∞ h y) : ContDiffAt ℝ ∞ (deriv h) y :=
  (hh.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const

theorem Jet.diff (hf : s.Jet x k f) : s.Jet x k (fun i => deriv (f i)) := by
  refine ⟨hf.smooth.mono (fun _ h => smooth_deriv h),fun j => ?_⟩
  simpa only [iteratedDeriv_succ'] using hf.bound (j+1)

theorem Ord.jet {c : ℕ → ℂ} (hc : s.Ord k c) (x : ℕ → ℝ) :
    s.Jet x k (fun i _ => c i) := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,?_⟩
  rintro (_|j)
  · simpa using hc
  · simpa [iteratedDeriv_succ',funext_iff] using s.zero k

theorem jet_sum {ι : Type} (t : Finset ι) {f : ι → Curve}
    (h : ∀ j ∈ t, s.Jet x k (f j)) : s.Jet x k (fun i y => ∑ j ∈ t, f j i y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (s.zero k).jet x
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun l hl => h _ (Finset.mem_insert_of_mem hl))

/-- Dividing by the tested amplitude costs its value only. In particular it need not
be bounded away from zero in a common neighbourhood of the points of the sequence. -/
theorem Jet.divide (h : s.Jet x k (fun i y => f i y * g i y)) (hg : s.Jet x 0 g)
    (hf : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) (x i))
    (h0 : ∀ᶠ i in atTop, ‖g i (x i)‖ = 1) : s.Jet x k f := by
  refine ⟨hf,fun j => ?_⟩
  induction j generalizing f g with
  | zero =>
    have hinv := s.bounded (f := fun i => (g i (x i))⁻¹) (C := 1)
      (h0.mono fun i hi => by rw [norm_inv,hi,inv_one])
    refine (h.value.right hinv).congr ?_
    filter_upwards [h0] with i hi
    have hg0 : g i (x i) ≠ 0 := norm_ne_zero_iff.mp (by rw [hi]; exact one_ne_zero)
    simp [hg0]
  | succ j ih =>
    have hm : s.Jet x k (fun i y => deriv (f i) y * (g i y * g i y)) := by
      refine ((h.diff.right hg).sub (h.right hg.diff)).congr ?_
      filter_upwards [hf,hg.smooth] with i h₁ h₂
      filter_upwards [(h₁.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
        (h₂.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with z hz hz'
      simp only [deriv_fun_mul hz.differentiableAt_one hz'.differentiableAt_one]
      ring
    simp only [iteratedDeriv_succ']
    exact ih hm (hg.right hg) (hf.mono fun _ h => smooth_deriv h)
      (h0.mono fun i hi => by simp [hi])

end QS.FrontierSeq.Scale
