module

public import QS.Proofs.CoreVariationKit
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Commutators with the magnetic derivative in coordinates.

For a field `B` and a scalar `g`, both smooth on an open set `W`:
* `dirB B g = Σₖ Bₖ ∂ₖ g` (`= dg(B)`, `fderiv_eq_dirB`), `lap g = Σᵢ ∂ᵢ∂ᵢ g`,
  `strainHess B g = M : ∇²g = Σᵢⱼ ∂ⱼBᵢ ∂ᵢ∂ⱼ g`, `strainTrace B Y = tr(M ∇Y) = Σᵢⱼ ∂ⱼBᵢ ∂ᵢYⱼ`;
* `dirB_pd`: `D ∂ᵢ g = ∂ᵢ (D g) - Σₖ ∂ᵢBₖ ∂ₖ g`, i.e. `[D, ∂ᵢ] = -(∂ᵢBₖ) ∂ₖ`;
* `dirB_lap`: `D Δg = Δ(D g) - 2 S' g - (ΔB)·∇g` with `S' g = Σᵢₖ ∂ᵢBₖ ∂ᵢ∂ₖ g`,
  and `strainHess_eq` identifies `S'` with `S`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- `D g = B·∇g` in coordinates. -/
@[expose] noncomputable def dirB (B : E3 → E3) (g : E3 → ℝ) : E3 → ℝ :=
  fun z => ∑ k : Fin 3, comp B k z * pd k g z

/-- The coordinate Laplacian. -/
@[expose] noncomputable def lap (g : E3 → ℝ) : E3 → ℝ := fun z => ∑ i : Fin 3, pd i (pd i g) z

/-- `S g = M : ∇²g = Σᵢⱼ ∂ⱼBᵢ ∂ᵢ∂ⱼ g`. -/
@[expose] noncomputable def strainHess (B : E3 → E3) (g : E3 → ℝ) : E3 → ℝ :=
  fun z => ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) z * pd i (pd j g) z

/-- `T_Y = tr(M ∇Y) = Σᵢⱼ ∂ⱼBᵢ ∂ᵢYⱼ`. -/
@[expose] noncomputable def strainTrace (B Y : E3 → E3) : E3 → ℝ :=
  fun z => ∑ i : Fin 3, ∑ j : Fin 3, pd j (comp B i) z * pd i (comp Y j) z

theorem fderiv_eq_dirB (B : E3 → E3) (g : E3 → ℝ) (z : E3) :
    fderiv ℝ g z (B z) = dirB B g z := by
  rw [fderiv_eq_sum_pd]; rfl

section Commute

variable {W : Set E3} {B : E3 → E3} {g : E3 → ℝ}

private theorem dA {f : E3 → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {y : E3} (hy : y ∈ W) :
    DifferentiableAt ℝ f y :=
  differentiableAt_of_contDiffOn hW hf hy

theorem contDiffOn_dirB (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (dirB B g) W := by
  have e : dirB B g = fun z => ∑ k : Fin 3, comp B k z * pd k g z := rfl
  rw [e]
  exact ContDiffOn.sum fun k _ => (contDiffOn_comp hB k).mul (contDiffOn_pd hW hg k)

theorem contDiffOn_lap (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) : ContDiffOn ℝ ∞ (lap g) W := by
  have e : lap g = fun z => ∑ i : Fin 3, pd i (pd i g) z := rfl
  rw [e]
  exact ContDiffOn.sum fun i _ => contDiffOn_pd hW (contDiffOn_pd hW hg i) i

/-- `∂ᵢ (D g) = Σₖ (∂ᵢBₖ ∂ₖ g + Bₖ ∂ᵢ∂ₖ g)`. -/
theorem pd_dirB (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W) (i : Fin 3)
    {y : E3} (hy : y ∈ W) :
    pd i (dirB B g) y =
      ∑ k : Fin 3, (pd i (comp B k) y * pd k g y + comp B k y * pd i (pd k g) y) := by
  have e : dirB B g = fun z => ∑ k : Fin 3, comp B k z * pd k g z := rfl
  rw [e, pd_sum Finset.univ (fun k z => comp B k z * pd k g z) (fun k _ =>
    (dA hW (contDiffOn_comp hB k) hy).mul (dA hW (contDiffOn_pd hW hg k) hy))]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact pd_mul (dA hW (contDiffOn_comp hB k) hy) (dA hW (contDiffOn_pd hW hg k) hy) i

/-- `[D, ∂ᵢ] g = -Σₖ ∂ᵢBₖ ∂ₖ g`. -/
theorem dirB_pd (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W) (i : Fin 3)
    {y : E3} (hy : y ∈ W) :
    dirB B (pd i g) y = pd i (dirB B g) y - ∑ k : Fin 3, pd i (comp B k) y * pd k g y := by
  rw [pd_dirB hW hB hg i hy]
  have hc : ∀ k, pd i (pd k g) y = pd k (pd i g) y := fun k =>
    pd_comm (hg.contDiffAt (hW.mem_nhds hy)) i k
  simp only [dirB, hc, Fin.sum_univ_three]
  ring

/-- `D Δg = Δ(D g) - 2 Σᵢₖ ∂ᵢBₖ ∂ᵢ∂ₖ g - Σₖ ΔBₖ ∂ₖ g`. -/
theorem dirB_lap (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hg : ContDiffOn ℝ ∞ g W)
    {y : E3} (hy : y ∈ W) :
    dirB B (lap g) y =
      lap (dirB B g) y - 2 * ∑ i : Fin 3, ∑ k : Fin 3, pd i (comp B k) y * pd i (pd k g) y -
        ∑ k : Fin 3, lap (comp B k) y * pd k g y := by
  have sB : ∀ k, ContDiffOn ℝ ∞ (comp B k) W := contDiffOn_comp hB
  have s1 : ∀ k, ContDiffOn ℝ ∞ (pd k g) W := contDiffOn_pd hW hg
  have s2 : ∀ i k, ContDiffOn ℝ ∞ (pd i (pd k g)) W := fun i k => contDiffOn_pd hW (s1 k) i
  -- `∂ₖ Δg = Δ ∂ₖ g`
  have h3 : ∀ i k, pd k (pd i (pd i g)) y = pd i (pd i (pd k g)) y := by
    intro i k
    rw [← pd_comm ((s1 i).contDiffAt (hW.mem_nhds hy)) i k]
    exact pd_congr hW (fun z hz => pd_comm (hg.contDiffAt (hW.mem_nhds hz)) k i) i hy
  have hlap : ∀ k, pd k (lap g) y = ∑ i : Fin 3, pd i (pd i (pd k g)) y := by
    intro k
    have e : lap g = fun z => ∑ i : Fin 3, pd i (pd i g) z := rfl
    rw [e, pd_sum _ _ (fun i _ => dA hW (s2 i i) hy)]
    exact Finset.sum_congr rfl fun i _ => h3 i k
  -- `∂ᵢ∂ᵢ (D g)`
  have hD : ∀ i, pd i (pd i (dirB B g)) y =
      ∑ k : Fin 3, (pd i (pd i (comp B k)) y * pd k g y +
        2 * (pd i (comp B k) y * pd i (pd k g) y) + comp B k y * pd i (pd i (pd k g)) y) := by
    intro i
    have hc := pd_congr hW (fun z hz => pd_dirB hW hB hg i hz) i hy
    rw [hc, pd_sum Finset.univ
      (fun k z => pd i (comp B k) z * pd k g z + comp B k z * pd i (pd k g) z)
      (fun k _ => ((dA hW (contDiffOn_pd hW (sB k) i) hy).mul
        (dA hW (s1 k) hy)).add ((dA hW (sB k) hy).mul (dA hW (s2 i k) hy)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_add (f := fun z => pd i (comp B k) z * pd k g z)
        (g := fun z => comp B k z * pd i (pd k g) z)
        ((dA hW (contDiffOn_pd hW (sB k) i) hy).mul (dA hW (s1 k) hy))
        ((dA hW (sB k) hy).mul (dA hW (s2 i k) hy)),
      pd_mul (dA hW (contDiffOn_pd hW (sB k) i) hy) (dA hW (s1 k) hy),
      pd_mul (dA hW (sB k) hy) (dA hW (s2 i k) hy)]
    ring
  simp only [dirB, lap, hlap, hD, Fin.sum_univ_three]
  ring

/-- `S' = S`: `Σᵢₖ ∂ᵢBₖ ∂ᵢ∂ₖ g = Σᵢⱼ ∂ⱼBᵢ ∂ᵢ∂ⱼ g`. -/
theorem strainHess_eq (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) {y : E3} (hy : y ∈ W) :
    ∑ i : Fin 3, ∑ k : Fin 3, pd i (comp B k) y * pd i (pd k g) y = strainHess B g y := by
  have hc : ∀ i k, pd i (pd k g) y = pd k (pd i g) y := fun i k =>
    pd_comm (hg.contDiffAt (hW.mem_nhds hy)) i k
  simp only [strainHess, Fin.sum_univ_three]
  rw [hc 0 1, hc 0 2, hc 1 2]
  ring

end Commute

end QS.CoreVariation
