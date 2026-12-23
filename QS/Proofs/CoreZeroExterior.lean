module

public import QS.Defs.Space
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.LinearCombination

/-! Exterior derivative of the amplitude equation. Take the alternating derivative before dividing
by χ or a (the shear). Eliminating both first derivatives of χ by this equation gives an
identity of smooth functions, even at their zero sets. The second slot can be K, or the fixed
vector L when using the transverse equation. -/

@[expose] public section

namespace QS.CoreZero

open Filter Topology
open scoped ContDiff

noncomputable section

abbrev Form := E3 → E3 →L[ℝ] ℂ

def extD (Ω : Form) (x u v : E3) : ℂ :=
  fderiv ℝ Ω x u v - fderiv ℝ Ω x v u

/-- The amplitude equation holds throughout a neighborhood. All these
fields may depend on the choice of a fixed fitted rotation. -/
structure AmplitudeAt (a χ : E3 → ℂ) (Ω S : Form) (x : E3) : Prop where
  shear : ContDiffAt ℝ ∞ a x
  smooth : ContDiffAt ℝ ∞ χ x
  principal : ContDiffAt ℝ ∞ Ω x
  remainder : ContDiffAt ℝ ∞ S x
  eq : ∀ᶠ p in 𝓝 x, ∀ v : E3,
    a p * a p * fderiv ℝ χ p v = Ω p v * χ p + S p v

/-- Pointwise differentiated equation in the v slot. -/
private theorem differentiated {a χ : E3 → ℂ} {Ω S : Form} {x : E3}
    (ha : DifferentiableAt ℝ a x) (hc : ContDiffAt ℝ 2 χ x)
    (ho : DifferentiableAt ℝ Ω x) (hs : DifferentiableAt ℝ S x)
    (eqn : ∀ᶠ p in 𝓝 x, ∀ v : E3, a p * a p * fderiv ℝ χ p v = Ω p v * χ p + S p v)
    (u v : E3) :
    2 * a x * fderiv ℝ a x u * fderiv ℝ χ x v +
      a x * a x * fderiv ℝ (fderiv ℝ χ) x u v =
    fderiv ℝ Ω x u v * χ x + Ω x v * fderiv ℝ χ x u + fderiv ℝ S x u v := by
  have dc := hc.differentiableAt (by norm_num)
  have ddc := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have d {f : Form} (h : DifferentiableAt ℝ f x) :
      DifferentiableAt ℝ (fun p => f p v) x := h.clm_apply (differentiableAt_const v)
  have e {f : Form} (h : DifferentiableAt ℝ f x) :
      fderiv ℝ (fun p => f p v) x u = fderiv ℝ f x u v := by
    rw [fderiv_clm_apply h (differentiableAt_const v)]
    simp
  have daa : DifferentiableAt ℝ (fun p => a p * a p) x := ha.mul ha
  have doc : DifferentiableAt ℝ (fun p => Ω p v * χ p) x := (d ho).mul dc
  have eq : (fun p => a p * a p * fderiv ℝ χ p v) =ᶠ[𝓝 x] fun p => Ω p v * χ p + S p v :=
    eqn.mono fun _ h => h v
  have h := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_fun_mul daa (d ddc), fderiv_fun_mul ha ha, fderiv_fun_add doc (d hs),
    fderiv_fun_mul (d ho) dc] at h
  simp only [add_apply, smul_apply, smul_eq_mul, e ddc, e ho, e hs] at h
  linear_combination h

/-- The polynomial form of closedness. Subscripts are fixed ambient slots
in this formula, before the choice of a varying second vector. -/
theorem AmplitudeAt.closed {a χ : E3 → ℂ} {Ω S : Form} {x : E3}
    (h : AmplitudeAt a χ Ω S x) :
    ∀ᶠ p in 𝓝 x, ∀ u v : E3,
      a p * χ p * (a p * extD Ω p u v - 2 * fderiv ℝ a p u * Ω p v +
        2 * fderiv ℝ a p v * Ω p u) =
      (Ω p u + 2 * a p * fderiv ℝ a p u) * S p v -
        (Ω p v + 2 * a p * fderiv ℝ a p v) * S p u - a p * a p * extD S p u v := by
  filter_upwards [(h.shear.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
    (h.smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
    (h.principal.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
    (h.remainder.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
    eventually_eventually_nhds.mpr h.eq] with p ha hc ho hs he
  intro u v
  have d := differentiated (ha.differentiableAt (by simp)) hc
    (ho.differentiableAt (by simp)) (hs.differentiableAt (by simp)) he
  have huv := d u v
  have hvu := d v u
  rw [hc.isSymmSndFDerivAt (by norm_num) u v] at huv
  have pu := he.self_of_nhds u
  have pv := he.self_of_nhds v
  unfold extD
  linear_combination
    -(a p * a p) * huv + (a p * a p) * hvu +
    (Ω p u + 2 * a p * fderiv ℝ a p u) * pv -
    (Ω p v + 2 * a p * fderiv ℝ a p v) * pu

end

end QS.CoreZero
