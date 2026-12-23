module

public import QS.Proofs.CoreZeroScale
public import QS.Proofs.CoreZeroExterior
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Evaluate the polynomial form of closedness and its L derivative
on a sequence of spatial points. There is one amplitude and remainder
per fitted rotation. Each fit is fixed throughout spatial differentiation. -/

@[expose] public section

namespace QS.CoreZero

open Filter Topology
open scoped ContDiff

noncomputable section

/-- Values and one L derivative. The field f may vary with the index. -/
structure Sample (x L : ℕ → E3) (f : ℕ → E3 → ℂ) (v d : Scalar) : Prop where
  value : ∀ j, f j (x j) = v j
  diff : ∀ j, DifferentiableAt ℝ (f j) (x j)
  deriv : ∀ j, fderiv ℝ (f j) (x j) (L j) = d j

namespace Sample

variable {x L : ℕ → E3} {f g : ℕ → E3 → ℂ} {v d w e : Scalar}

theorem of_diff (h : ∀ j, DifferentiableAt ℝ (f j) (x j)) :
    Sample x L f (fun j => f j (x j)) (fun j => fderiv ℝ (f j) (x j) (L j)) :=
  ⟨fun _ => rfl, h, fun _ => rfl⟩

theorem const (x L : ℕ → E3) (r : ℂ) :
    Sample x L (fun _ _ => r) (fun _ => r) 0 where
  value _ := rfl
  diff _ := differentiableAt_const r
  deriv _ := by simp

theorem add (hf : Sample x L f v d) (hg : Sample x L g w e) :
    Sample x L (fun j p => f j p + g j p) (v + w) (d + e) where
  value j := by rw [hf.value j, hg.value j]; rfl
  diff j := (hf.diff j).add (hg.diff j)
  deriv j := by rw [fderiv_fun_add (hf.diff j) (hg.diff j), add_apply, hf.deriv, hg.deriv]; rfl

theorem sub (hf : Sample x L f v d) (hg : Sample x L g w e) :
    Sample x L (fun j p => f j p - g j p) (v - w) (d - e) where
  value j := by rw [hf.value j, hg.value j]; rfl
  diff j := (hf.diff j).sub (hg.diff j)
  deriv j := by rw [fderiv_fun_sub (hf.diff j) (hg.diff j), sub_apply, hf.deriv, hg.deriv]; rfl

theorem mul (hf : Sample x L f v d) (hg : Sample x L g w e) :
    Sample x L (fun j p => f j p * g j p) (v * w) (d * w + v * e) where
  value j := by rw [hf.value j, hg.value j]; rfl
  diff j := (hf.diff j).mul (hg.diff j)
  deriv j := by
    rw [fderiv_fun_mul (hf.diff j) (hg.diff j), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hf.value, hg.value, hf.deriv, hg.deriv]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring

theorem two (hf : Sample x L f v d) :
    Sample x L (fun j p => 2 * f j p) (2 * v) (2 * d) := by
  simpa only [two_mul] using hf.add hf

theorem eq (hf : Sample x L f v d) (hg : Sample x L g w e)
    (h : ∀ j, f j =ᶠ[𝓝 (x j)] g j) : v = w ∧ d = e := by
  constructor
  · funext j
    rw [← hf.value, ← hg.value]
    exact (h j).self_of_nhds
  · funext j
    rw [← hf.deriv, ← hg.deriv, (h j).fderiv_eq]

end Sample

/-- Sampled values and derivatives of a complex one-form and its
exterior derivative against a fixed first slot and a moving field K. -/
def slot (Ω : ℕ → Form) (u : ℕ → E3) (j : ℕ) (p : E3) := Ω j p (u j)
def flowSlot (Ω : ℕ → Form) (K : E3 → E3) (j : ℕ) (p : E3) := Ω j p (K p)
def curlSlot (Ω : ℕ → Form) (K : E3 → E3) (u : ℕ → E3) (j : ℕ) (p : E3) :=
  extD (Ω j) p (u j) (K p)

theorem slot_diff {Ω : ℕ → Form} {x : ℕ → E3}
    (h : ∀ j, ContDiffAt ℝ ∞ (Ω j) (x j)) (u : ℕ → E3) (j : ℕ) :
    DifferentiableAt ℝ (slot Ω u j) (x j) :=
  ((h j).differentiableAt (by simp)).clm_apply (differentiableAt_const _)

theorem flowSlot_diff {Ω : ℕ → Form} {x : ℕ → E3} {K : E3 → E3}
    (h : ∀ j, ContDiffAt ℝ ∞ (Ω j) (x j)) (hk : ∀ j, DifferentiableAt ℝ K (x j))
    (j : ℕ) : DifferentiableAt ℝ (flowSlot Ω K j) (x j) :=
  ((h j).differentiableAt (by simp)).clm_apply (hk j)

theorem curlSlot_diff {Ω : ℕ → Form} {x : ℕ → E3} {K : E3 → E3}
    (h : ∀ j, ContDiffAt ℝ ∞ (Ω j) (x j)) (hk : ∀ j, DifferentiableAt ℝ K (x j))
    (u : ℕ → E3) (j : ℕ) : DifferentiableAt ℝ (curlSlot Ω K u j) (x j) := by
  have d := ((h j).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have c := differentiableAt_const (𝕜 := ℝ) (x := x j) (u j)
  exact ((d.clm_apply c).clm_apply (hk j)).sub ((d.clm_apply (hk j)).clm_apply c)

/-- Crossed equation with u fixed, K moving, differentiated once in L.
The normalization χ(x) = 1 is by a spatially constant factor per sample. -/
theorem sampled_crossing {x L u : ℕ → E3} {K : E3 → E3}
    {α : E3 → ℂ} {χ : ℕ → E3 → ℂ} {Ω S : ℕ → Form}
    {a z q y m T T' F F' H H' W W' U U' V V' J J' : Scalar}
    (law : ∀ j, AmplitudeAt α (χ j) (Ω j) (S j) (x j))
    (ha : Sample x L (fun _ => α) a z) (hc : Sample x L χ 1 q)
    (hy : Sample x L (fun j p => fderiv ℝ α p (u j)) y m)
    (ht : Sample x L (fun _ p => fderiv ℝ α p (K p)) T T')
    (hf : Sample x L (slot Ω u) F F') (hh : Sample x L (flowSlot Ω K) H H')
    (hw : Sample x L (curlSlot Ω K u) W W')
    (hU : Sample x L (slot S u) U U') (hV : Sample x L (flowSlot S K) V V')
    (hJ : Sample x L (curlSlot S K u) J J') :
    let R := a * W - 2 * y * H + 2 * T * F
    let R' := z * W + a * W' - (2 * m * H + 2 * y * H') + (2 * T' * F + 2 * T * F')
    a * R = (F + 2 * a * y) * V - (H + 2 * a * T) * U - a * a * J ∧
    (z + a * q) * R + a * R' =
      (F' + (2 * z * y + 2 * a * m)) * V + (F + 2 * a * y) * V' -
      ((H' + (2 * z * T + 2 * a * T')) * U + (H + 2 * a * T) * U') -
      ((z * a + a * z) * J + a * a * J') := by
  have hR := ((ha.mul hw).sub ((hy.two).mul hh)).add (ht.two.mul hf)
  have hL := (ha.mul hc).mul hR
  have hB := (((hf.add ((ha.two.mul hy))).mul hV).sub
    ((hh.add (ha.two.mul ht)).mul hU)).sub ((ha.mul ha).mul hJ)
  exact (by simpa only [mul_one] using hL.eq hB (fun j =>
    (law j).closed.mono fun p hp => hp (u j) (K p)))

end

end QS.CoreZero
