module

public import QS.Proofs.FlatFrontierStrips
public import QS.Proofs.FlatFrontierDirections
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import QS.Proofs.FlatFrontierDisplace
import QS.Proofs.FlatFrontierEstimatesSubstitution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! A trace of a linear error has zero transverse jet. Equality on the closed
half-strip suffices at the join by uniqueness of the one-sided derivatives. -/

public section

namespace QS.FrontierStrip

open Set Filter Topology FlatCollar
open scoped ContDiff

theorem flat_pull {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : E → F} {g : F → H} {x : E} (hp : ContDiffAt ℝ ∞ φ x)
    (hg : ContDiffAt ℝ ∞ g (φ x)) (hz : ∀ i, ‖iteratedFDeriv ℝ i g (φ x)‖ = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (g ∘ φ) x = 0 := by
  let L : ℝ := 1 + ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i φ x‖
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have he := norm_iteratedFDeriv_comp_le_at' hg hp n (C := 0) (D := L)
    (fun j _ => (hz j).le) (fun i hi hi' => by
      have hsum := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i φ x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))
      apply le_trans _ (le_self_pow₀ hL (by omega))
      exact hsum.trans (le_add_of_nonneg_left one_pos.le))
  rw [mul_zero,zero_mul] at he
  exact norm_le_zero_iff.mp he

theorem trace {d : FlatCollar} (hv : d.Valid) {f : E3 → ℝ} (hf : d.ScalarBound 1 f) (m : ℝ) :
    ContDiffAt ℝ ∞ (fun z => f (d.base (z,m))) 0 ∧
    ∀ i : ℕ, iteratedFDeriv ℝ i (fun z => f (d.base (z,m))) 0 = 0 := by
  let φ (z : ℝ) := (z,m,(0:ℝ))
  let g : Signal := fun y => (f (d.χ y) : ℂ)
  obtain ⟨η,hη,hs⟩ := hf.1
  have hg : ContDiffAt ℝ ∞ g (φ 0) := hs _ rfl _ ⟨⟨le_rfl,hη.1.le⟩,trivial⟩
  have hp : ContDiffAt ℝ ∞ φ 0 := contDiffAt_id.prodMk contDiffAt_const
  have hz : ∀ i, iteratedFDeriv ℝ i (g ∘ φ) 0 = 0 := flat_pull hp hg
    (FlatFrontierLevel.bound_zero hv hf (g := g) rfl (y := φ 0) ⟨⟨le_rfl,le_rfl⟩,trivial⟩)
  have h := hg.comp 0 hp
  refine ⟨Complex.reCLM.contDiff.contDiffAt.comp 0 h, fun i => ?_⟩
  have he := Complex.reCLM.norm_iteratedFDeriv_comp_left (n := i) h (by simp)
  rw [hz,norm_zero,mul_zero] at he
  exact norm_le_zero_iff.mp he

theorem trace_eq {d : FlatCollar} (hv : d.Valid) {f : E3 → ℝ} (hf : d.ScalarBound 1 f)
    (m : ℝ) {a b : ℝ → ℝ} (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0)
    {ε} (hε : 0 < ε) (he : ∀ z ∈ Icc 0 ε, a z - b z = f (d.base (z,m))) (i : ℕ) :
    iteratedDeriv i a 0 = iteratedDeriv i b 0 := by
  obtain ⟨hs,hz⟩ := trace hv hf m
  have h := jets_on (uniqueDiffOn_Icc hε) (x := 0) ⟨le_rfl,hε.le⟩
    (f := a-b) (ha.sub hb) hs (fun z h => he z h) i
  rw [hz,iteratedFDeriv_sub_apply (contDiffAt_infty.mp ha i)
    (contDiffAt_infty.mp hb i),sub_eq_zero] at h
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,h]

end QS.FrontierStrip
