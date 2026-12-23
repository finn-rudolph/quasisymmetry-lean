module

public import QS.Proofs.FlatFrontierSeqSlice
public import QS.Proofs.FlatFrontierRowMatrix
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A unit-size observation on the sequence forces flatness of the limiting
determinant. Only entrywise smoothness and the adjugate identity are used. -/

public section

namespace QS.FrontierSeq

open Set Filter Topology Matrix FrontierRows Scale
open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : Scale} {x : ℕ → ℝ} {a : ℝ} {p : ℕ → P} {b : P} {k : ℝ}

theorem force_flat {f : P × ℝ → ℂ} {g : Curve} {c : ℕ → ℂ}
    (hp : Tendsto p atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 a))
    (hf : ContDiffAt ℝ ∞ f (b,a)) (hs : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ f (p i,x i))
    (hk : 1 < k) (hg : s.Jet x 1 g) (hc : s.Ord (-1) c)
    (hu : ∀ᶠ i in atTop, ‖c i * g i (x i)‖ = 1)
    (he : s.Jet x k (fun i z => f (p i,z) * g i z)) (j : ℕ) :
    iteratedDeriv j (fun z => f (b,z)) a = 0 := by
  have H := (hc.jet x).mul hg
  rw [neg_add_cancel] at H
  have hh : s.Jet x (-1+k) (fun i z => f (p i,z) * (c i * g i z)) := by
    refine ((hc.jet x).mul he).congr ?_
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => mul_left_comm _ _ _
  have h := hh.divide H (s.regular hf hp hx hs).smooth hu
  exact tendsto_nhds_unique (slice_limit hf hp hx j) ((h.bound j).tendsto (by linarith))

variable {n : ℕ} {M : P × ℝ → Matrix (Fin (n+1)) (Fin (n+1)) ℂ}

theorem force_flat_det {g : ℕ → ℝ → Fin (n+1) → ℂ} {c : ℕ → ℂ}
    (hp : Tendsto p atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 a))
    (hf : ∀ l j, ContDiffAt ℝ ∞ (fun z => M z l j) (b,a))
    (hs : ∀ᶠ i in atTop, ∀ l j, ContDiffAt ℝ ∞ (fun z => M z l j) (p i,x i))
    (hk : 1 < k) (hg : s.Jet x 1 (fun i z => g i z 0)) (hc : s.Ord (-1) c)
    (hu : ∀ᶠ i in atTop, ‖c i * g i (x i) 0‖ = 1)
    (he : ∀ l, s.Jet x k (fun i z => ((M (p i,z)) *ᵥ (g i z)) l)) (j : ℕ) :
    iteratedDeriv j (fun z => (M (b,z)).det) a = 0 := by
  refine force_flat (f := fun z => (M z).det) hp hx (smooth_det hf)
    (hs.mono fun _ h => smooth_det h) hk hg hc hu ?_ j
  have ht (l) := s.regular (f := fun z => (M z).adjugate 0 l)
    (smooth_adj hf _ _) hp hx (hs.mono fun i h => smooth_adj h _ _)
  have he' : s.Jet x k (fun i z =>
      ((M (p i,z)).adjugate *ᵥ ((M (p i,z)) *ᵥ (g i z))) 0) := by
    exact jet_sum Finset.univ (f := fun l i z => (M (p i,z)).adjugate 0 l *
      ((M (p i,z)) *ᵥ (g i z)) l) (fun l _ => (he l).left (ht l))
  refine he'.congr (Eventually.of_forall fun i => Eventually.of_forall fun z => ?_)
  dsimp only
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]

end QS.FrontierSeq
