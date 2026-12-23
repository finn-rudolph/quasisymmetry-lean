module

public import QS.Proofs.CoreVariation
public import QS.Defs.RotationJets
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Both variations are flat on the core.

With `G = K - R` flat at a core point (`MatchesRotationToAllOrders`), on the open set of the
variation setting

* `U = aK - R = a G - (A⁻¹ ⟨B, G⟩) R`, because `a - 1 = (⟨B, R⟩ - ⟨B, K⟩)/A`;
* `V = [R, B] = DG(B) - DB(G)`, because `[K, B] = 0`.

Each term is a continuous bilinear expression in a smooth factor and a flat factor
(`flat_bilinear`, from Mathlib's Leibniz bound `norm_iteratedFDerivWithin_le_of_bilinear`).
The result is `flat_variations`. -/

public section

namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

section General

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- A smooth bilinear expression in smooth factors is smooth. -/
theorem contDiffOn_bilinear (β : E' →L[ℝ] F' →L[ℝ] G') {s : Set E3} {f : E3 → E'}
    {g : E3 → F'} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun y => β (f y) (g y)) s :=
  β.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg)

/-- A bilinear expression in two smooth factors, one of them flat at `x`, is flat at `x`. -/
theorem flat_bilinear (β : E' →L[ℝ] F' →L[ℝ] G') {s : Set E3} (hs : IsOpen s) {f : E3 → E'}
    {g : E3 → F'} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) {x : E3} (hx : x ∈ s)
    (hflat : (∀ n : ℕ, iteratedFDeriv ℝ n f x = 0) ∨ ∀ n : ℕ, iteratedFDeriv ℝ n g x = 0)
    (n : ℕ) : iteratedFDeriv ℝ n (fun y => β (f y) (g y)) x = 0 := by
  have h := β.norm_iteratedFDerivWithin_le_of_bilinear hf hg hs.uniqueDiffOn hx (n := n)
    (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at h
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f s x‖ * ‖iteratedFDerivWithin ℝ (n - i) g s x‖ = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (n - i) hs hx]
    rcases hflat with h1 | h1
    · rw [h1 i, norm_zero]; ring
    · rw [h1 (n - i), norm_zero]; ring
  rw [hsum, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- Flatness depends only on the germ. -/
theorem flat_congr {f g : E3 → E'} {x : E3} (h : f =ᶠ[𝓝 x] g)
    (hf : ∀ n : ℕ, iteratedFDeriv ℝ n f x = 0) (n : ℕ) : iteratedFDeriv ℝ n g x = 0 := by
  rw [← (h.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hf n

/-- The derivative of a flat map is flat. -/
theorem flat_fderiv {f : E3 → E'} {x : E3} (hf : ∀ n : ℕ, iteratedFDeriv ℝ n f x = 0)
    (n : ℕ) : iteratedFDeriv ℝ n (fderiv ℝ f) x = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, hf (n + 1), norm_zero]

/-- A difference of flat maps, smooth near `x`, is flat. -/
theorem flat_sub {f g : E3 → E'} {s : Set E3} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) {x : E3} (hx : x ∈ s) (hf0 : ∀ n : ℕ, iteratedFDeriv ℝ n f x = 0)
    (hg0 : ∀ n : ℕ, iteratedFDeriv ℝ n g x = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f y - g y) x = 0 := by
  show iteratedFDeriv ℝ n (f - g) x = 0
  rw [iteratedFDeriv_sub_apply ((hf.contDiffAt (hs.mem_nhds hx)).of_le (mod_cast le_top))
    ((hg.contDiffAt (hs.mem_nhds hx)).of_le (mod_cast le_top)), hf0 n, hg0 n, sub_zero]

end General

variable {W Γ : Set E3} {B K : E3 → E3} {p : E3 → ℝ} {o e : E3}

/-- **`U` and `V` are flat on the core.** -/
theorem flat_variations (hS : Setting W B K p) (hM : MatchesRotationToAllOrders Γ K o e)
    {x : E3} (hxΓ : x ∈ Γ) (hxW : x ∈ W) (n : ℕ) :
    iteratedFDeriv ℝ n (varU B K o e) x = 0 ∧ iteratedFDeriv ℝ n (varV B o e) x = 0 := by
  have hW := hS.isOpen
  have hR : ContDiffOn ℝ ∞ (rotationField o e) W := (contDiff_rot o e).contDiffOn
  have hG : ContDiffOn ℝ ∞ (fun y => K y - rotationField o e y) W := hS.generator_smooth.sub hR
  have hG0 : ∀ m : ℕ, iteratedFDeriv ℝ m (fun y => K y - rotationField o e y) x = 0 :=
    fun m => hM x hxΓ m
  have hA : ContDiffOn ℝ ∞ (angularPairing B K) W := by
    have e1 : angularPairing B K = fun y => inner ℝ (B y) (K y) := rfl
    rw [e1]; exact hS.field_smooth.inner ℝ hS.generator_smooth
  have hAinv : ContDiffOn ℝ ∞ (fun y => (angularPairing B K y)⁻¹) W :=
    hA.inv fun y hy => hS.pairing_ne y hy
  have hBR : ContDiffOn ℝ ∞ (fun y => inner ℝ (B y) (rotationField o e y)) W :=
    hS.field_smooth.inner ℝ hR
  have hcoeff : ContDiffOn ℝ ∞ (coeff B K o e) W := by
    have e1 : coeff B K o e = fun y => inner ℝ (B y) (rotationField o e y) /
        angularPairing B K y := rfl
    rw [e1]; exact hBR.div hA fun y hy => hS.pairing_ne y hy
  -- the scalar `⟨B, G⟩ / A`
  have hs1 : ContDiffOn ℝ ∞ (fun y => innerSL ℝ (B y) (K y - rotationField o e y)) W :=
    contDiffOn_bilinear (innerSL ℝ) hS.field_smooth hG
  have hs10 := flat_bilinear (innerSL ℝ) hW hS.field_smooth hG hxW (Or.inr hG0)
  have hs2 : ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.mul ℝ ℝ
      (angularPairing B K y)⁻¹ (innerSL ℝ (B y) (K y - rotationField o e y))) W :=
    contDiffOn_bilinear _ hAinv hs1
  have hs20 := flat_bilinear (ContinuousLinearMap.mul ℝ ℝ) hW hAinv hs1 hxW (Or.inr hs10)
  -- the two terms of `U`
  have ht1 := contDiffOn_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hcoeff hG
  have ht10 := flat_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hW hcoeff hG hxW (Or.inr hG0)
  have ht2 := contDiffOn_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hs2 hR
  have ht20 := flat_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hW hs2 hR hxW (Or.inl hs20)
  have hU := flat_sub hW ht1 ht2 hxW ht10 ht20
  -- the two terms of `V`
  have hDG : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => K y - rotationField o e y)) W :=
    hG.fderiv_of_isOpen hW (by simp)
  have hDB : ContDiffOn ℝ ∞ (fderiv ℝ B) W := hS.field_smooth.fderiv_of_isOpen hW (by simp)
  have hDG0 := flat_fderiv hG0
  have hv1 := contDiffOn_bilinear (ContinuousLinearMap.apply ℝ E3) hS.field_smooth hDG
  have hv10 := flat_bilinear (ContinuousLinearMap.apply ℝ E3) hW hS.field_smooth hDG hxW
    (Or.inr hDG0)
  have hv2 := contDiffOn_bilinear (ContinuousLinearMap.apply ℝ E3) hG hDB
  have hv20 := flat_bilinear (ContinuousLinearMap.apply ℝ E3) hW hG hDB hxW (Or.inl hG0)
  have hV := flat_sub hW hv1 hv2 hxW hv10 hv20
  constructor
  · refine flat_congr ?_ hU n
    filter_upwards [hW.mem_nhds hxW] with y hy
    have h0 := hS.pairing_ne y hy
    simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
      innerSL_apply_apply, varU, coeff]
    have hA' : angularPairing B K y = inner ℝ (B y) (K y) := rfl
    rw [inner_sub_right]
    rw [hA'] at h0 ⊢
    have key : (inner ℝ (B y) (K y))⁻¹ *
        (inner ℝ (B y) (K y) - inner ℝ (B y) (rotationField o e y)) =
        1 - inner ℝ (B y) (rotationField o e y) / inner ℝ (B y) (K y) := by
      field_simp
    rw [key, smul_sub, sub_smul, one_smul]
    abel
  · refine flat_congr ?_ hV n
    filter_upwards [hW.mem_nhds hxW] with y hy
    have hc := hS.commute y hy
    rw [VectorField.lieBracket, sub_eq_zero] at hc
    simp only [ContinuousLinearMap.apply_apply]
    rw [varV, VectorField.lieBracket,
      fderiv_fun_sub (hS.dK hy) (differentiableAt_rot o e y), sub_apply,
      map_sub, hc]
    abel

end QS.CoreBinormal
