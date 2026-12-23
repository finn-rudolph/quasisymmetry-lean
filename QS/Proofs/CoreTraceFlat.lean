module

public import QS.Defs.RotationJets
public import QS.Proofs.CoreVariation
public import QS.Proofs.CoreVariationKit
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.PropagateFlat
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Flatness at a point.

A function is flat at `x` if all its iterated derivatives vanish there. Flatness is preserved by
bilinear operations with a smooth partner (Leibniz bound), by derivatives, by continuous linear
maps, by differences, and by local equality.

* `flat_varU`, `flat_varV`: `U = aK - R` and `V = [R, B]` are flat at every core point where
  `K - R` is flat: `U = a(K - R) - (B·(K - R)/A) R` and `V = [B, K - R]` near the core.
* `IsFlatAt.pds`: coordinate derivatives of a smooth flat function are flat. -/

public section

namespace QS.CoreTrace

open Set Filter Topology
open scoped ContDiff
open QS.CoreVariation

section Kit

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Flatness at a point: every iterated derivative vanishes there. -/
@[expose] def IsFlatAt (f : E3 → E) (x : E3) : Prop := ∀ m : ℕ, iteratedFDeriv ℝ m f x = 0

theorem IsFlatAt.congr {f g : E3 → E} {x : E3} {W : Set E3} (hW : IsOpen W) (hx : x ∈ W)
    (h : EqOn f g W) (hf : IsFlatAt f x) : IsFlatAt g x := fun m => by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hW.mem_nhds hx) h
  rw [← (hev.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hf m

/-- A bilinear expression with a flat left factor and a smooth right factor is flat. -/
theorem IsFlatAt.bilinear_left (L : E →L[ℝ] F →L[ℝ] G) {f : E3 → E} {g : E3 → F} {x : E3}
    {W : Set E3} (hW : IsOpen W) (hx : x ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hg : ContDiffOn ℝ ∞ g W) (hflat : IsFlatAt f x) :
    IsFlatAt (fun y => L (f y) (g y)) x := fun m => by
  have hb := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg hW.uniqueDiffOn hx
    (n := m) (by exact_mod_cast le_top)
  have hz : ∀ i : ℕ, iteratedFDeriv ℝ i _ x = 0 := hflat
  simp only [iteratedFDerivWithin_of_isOpen _ hW hx, hz, norm_zero, mul_zero,
    zero_mul, Finset.sum_const_zero] at hb
  exact norm_le_zero_iff.1 hb

/-- A bilinear expression with a smooth left factor and a flat right factor is flat. -/
theorem IsFlatAt.bilinear_right (L : E →L[ℝ] F →L[ℝ] G) {f : E3 → E} {g : E3 → F} {x : E3}
    {W : Set E3} (hW : IsOpen W) (hx : x ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hg : ContDiffOn ℝ ∞ g W) (hflat : IsFlatAt g x) :
    IsFlatAt (fun y => L (f y) (g y)) x := fun m => by
  have hb := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg hW.uniqueDiffOn hx
    (n := m) (by exact_mod_cast le_top)
  have hz : ∀ i : ℕ, iteratedFDeriv ℝ i _ x = 0 := hflat
  simp only [iteratedFDerivWithin_of_isOpen _ hW hx, hz, norm_zero, mul_zero,
    Finset.sum_const_zero] at hb
  exact norm_le_zero_iff.1 hb

/-- The derivative of a flat function is flat. -/
theorem IsFlatAt.fderivFlat {f : E3 → E} {x : E3} (hflat : IsFlatAt f x) :
    IsFlatAt (_root_.fderiv ℝ f) x := fun m => by
  have h := congrArg norm (hflat (m + 1))
  rw [← norm_iteratedFDeriv_fderiv, norm_zero, norm_eq_zero] at h
  exact h

/-- A continuous linear image of a flat function is flat. -/
theorem IsFlatAt.comp_left (L : E →L[ℝ] F) {f : E3 → E} {x : E3} (hf : ContDiffAt ℝ ∞ f x)
    (hflat : IsFlatAt f x) : IsFlatAt (L ∘ f) x := fun m => by
  rw [L.iteratedFDeriv_comp_left hf (i := m) (by exact_mod_cast le_top), hflat m]
  ext v
  simp

theorem IsFlatAt.sub {f g : E3 → E} {x : E3} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hfl : IsFlatAt f x) (hgl : IsFlatAt g x) : IsFlatAt (fun y => f y - g y) x := fun m => by
  show iteratedFDeriv ℝ m (f - g) x = 0
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)), hfl m, hgl m, sub_zero]

end Kit

/-- Flat agreement with the rotation is flatness of `K - R`. -/
theorem isFlatAt_of_matches {Γ : Set E3} {K : E3 → E3} {o e : E3}
    (h : MatchesRotationToAllOrders Γ K o e) {x : E3} (hx : x ∈ Γ) :
    IsFlatAt (fun y => K y - rotationField o e y) x := h x hx

/-- Components of a flat vector field are flat. -/
theorem IsFlatAt.component {X : E3 → E3} {x : E3} (hX : ContDiffAt ℝ ∞ X x)
    (hflat : IsFlatAt X x) (i : Fin 3) : IsFlatAt (QS.CoreVariation.comp X i) x :=
  hflat.comp_left (EuclideanSpace.proj i) hX

/-- A coordinate derivative of a smooth flat function is flat. -/
theorem IsFlatAt.pd {f : E3 → ℝ} {x : E3} {W : Set E3} (hW : IsOpen W) (hx : x ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (hflat : IsFlatAt f x) (i : Fin 3) :
    IsFlatAt (QS.CoreVariation.pd i f) x := by
  have hd : ContDiffAt ℝ ∞ (_root_.fderiv ℝ f) x :=
    (hf.fderiv_of_isOpen hW (by simp)).contDiffAt (hW.mem_nhds hx)
  exact hflat.fderivFlat.comp_left
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) hd

/-- Iterated coordinate derivatives of a smooth flat function are flat. -/
theorem IsFlatAt.pds {f : E3 → ℝ} {x : E3} {W : Set E3} (hW : IsOpen W) (hx : x ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (hflat : IsFlatAt f x) :
    ∀ l : List (Fin 3), IsFlatAt (QS.CoreVariation.pds l f) x
  | [] => hflat
  | i :: l => (IsFlatAt.pds hW hx hf hflat l).pd hW hx (contDiffOn_pds hW hf l) i

section Variations

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ}

/-- `U = a(K - R) - (B·(K - R)/A) R` on the setting. -/
theorem varU_eq_flatForm (hS : Setting W B K p) (o e : E3) {y : E3} (hy : y ∈ W) :
    varU B K o e y = coeff B K o e y • (K y - rotationField o e y) -
      (inner ℝ (B y) (K y - rotationField o e y) * (angularPairing B K y)⁻¹) •
        rotationField o e y := by
  have h0 := hS.pairing_ne y hy
  have hg : inner ℝ (B y) (K y - rotationField o e y) * (angularPairing B K y)⁻¹ =
      1 - coeff B K o e y := by
    rw [inner_sub_right, coeff]
    have hA : inner ℝ (B y) (K y) = angularPairing B K y := rfl
    rw [hA]
    field_simp
  rw [hg, varU, sub_smul, one_smul, smul_sub]
  abel

/-- `V = [B, K - R]` on the setting, using `[K, B] = 0`. -/
theorem varV_eq_flatForm (hS : Setting W B K p) (o e : E3) {y : E3} (hy : y ∈ W) :
    varV B o e y = fderiv ℝ (fun z => K z - rotationField o e z) y (B y) -
      fderiv ℝ B y (K y - rotationField o e y) := by
  have hc := hS.commute y hy
  rw [VectorField.lieBracket] at hc
  rw [fderiv_fun_sub (hS.dK hy) (differentiableAt_rot o e y), varV, VectorField.lieBracket]
  simp only [ContinuousLinearMap.sub_apply, map_sub]
  rw [sub_eq_zero] at hc
  rw [hc]
  abel

theorem flat_varU {Γ : Set E3} {o e : E3} (hmatch : MatchesRotationToAllOrders Γ K o e)
    (hS : Setting W B K p) {x : E3} (hx : x ∈ Γ) (hxW : x ∈ W) :
    IsFlatAt (varU B K o e) x := by
  have hW := hS.isOpen
  have hD : ContDiffOn ℝ ∞ (fun z => K z - rotationField o e z) W :=
    hS.generator_smooth.sub (contDiff_rot o e).contDiffOn
  have hflat := isFlatAt_of_matches hmatch hx
  have hR : ContDiffOn ℝ ∞ (rotationField o e) W := (contDiff_rot o e).contDiffOn
  have hA : ContDiffOn ℝ ∞ (fun z => (angularPairing B K z)⁻¹) W :=
    (hS.field_smooth.inner ℝ hS.generator_smooth).inv hS.pairing_ne
  have hBD : ContDiffOn ℝ ∞ (fun z => inner ℝ (B z) (K z - rotationField o e z)) W :=
    hS.field_smooth.inner ℝ hD
  have h1 : IsFlatAt (fun z => coeff B K o e z • (K z - rotationField o e z)) x :=
    IsFlatAt.bilinear_right (ContinuousLinearMap.lsmul ℝ ℝ) hW hxW (hS.coeff_smooth o e) hD
      hflat
  have hin : IsFlatAt (fun z => inner ℝ (B z) (K z - rotationField o e z)) x :=
    IsFlatAt.bilinear_right (innerSL ℝ) hW hxW hS.field_smooth hD hflat
  have hg : IsFlatAt (fun z => inner ℝ (B z) (K z - rotationField o e z) *
      (angularPairing B K z)⁻¹) x :=
    IsFlatAt.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) hW hxW hBD hA hin
  have h2 : IsFlatAt (fun z => (inner ℝ (B z) (K z - rotationField o e z) *
      (angularPairing B K z)⁻¹) • rotationField o e z) x :=
    IsFlatAt.bilinear_left (ContinuousLinearMap.lsmul ℝ ℝ) hW hxW (hBD.mul hA) hR hg
  have hat : ∀ {f : E3 → E3}, ContDiffOn ℝ ∞ f W → ContDiffAt ℝ ∞ f x := fun hf =>
    hf.contDiffAt (hW.mem_nhds hxW)
  have h3 := IsFlatAt.sub (hat ((hS.coeff_smooth o e).smul hD))
    (hat ((hBD.mul hA).smul hR)) h1 h2
  exact h3.congr hW hxW fun y hy => (varU_eq_flatForm hS o e hy).symm

theorem flat_varV {Γ : Set E3} {o e : E3} (hmatch : MatchesRotationToAllOrders Γ K o e)
    (hS : Setting W B K p) {x : E3} (hx : x ∈ Γ) (hxW : x ∈ W) :
    IsFlatAt (varV B o e) x := by
  have hW := hS.isOpen
  have hD : ContDiffOn ℝ ∞ (fun z => K z - rotationField o e z) W :=
    hS.generator_smooth.sub (contDiff_rot o e).contDiffOn
  have hflat := isFlatAt_of_matches hmatch hx
  have hdD : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => K z - rotationField o e z)) W :=
    hD.fderiv_of_isOpen hW (by simp)
  have hdB : ContDiffOn ℝ ∞ (fderiv ℝ B) W := hS.field_smooth.fderiv_of_isOpen hW (by simp)
  have h1 : IsFlatAt (fun z => fderiv ℝ (fun z => K z - rotationField o e z) z (B z)) x :=
    IsFlatAt.bilinear_left (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)) hW hxW hdD
      hS.field_smooth hflat.fderivFlat
  have h2 : IsFlatAt (fun z => fderiv ℝ B z (K z - rotationField o e z)) x :=
    IsFlatAt.bilinear_right (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)) hW hxW hdB hD hflat
  have hat : ∀ {f : E3 → E3}, ContDiffOn ℝ ∞ f W → ContDiffAt ℝ ∞ f x := fun hf =>
    hf.contDiffAt (hW.mem_nhds hxW)
  have hc1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun z => K z - rotationField o e z) z (B z))
      W := hdD.clm_apply hS.field_smooth
  have hc2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ B z (K z - rotationField o e z)) W :=
    hdB.clm_apply hD
  have h3 := IsFlatAt.sub (hat hc1) (hat hc2) h1 h2
  exact h3.congr hW hxW fun y hy => (varV_eq_flatForm hS o e hy).symm

end Variations

end QS.CoreTrace
