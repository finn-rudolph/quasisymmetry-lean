module

public import QS.Proofs.ZeroMomentCurve
public import QS.Defs.Moments
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp

/-! Derivatives of the curve data `k`, `x = k'/k`, `τ`, `w = k²`, `wτ` and of the moment `S` along a
smooth curve of positive curvature. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff

/-- `w τ` along the curve. -/
@[expose] noncomputable def wtf (η : ℝ → E3) : ℝ → ℝ := fun l => wf η l * Frenet.torsion η l

theorem hasDerivAt_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (l : ℝ) :
    HasDerivAt f (deriv f l) l :=
  ((hf.differentiable (by simp)) l).hasDerivAt

theorem deriv_yf (η : ℝ → E3) (lam : ℝ) : deriv (yf η lam) = deriv (Frenet.torsion η) := by
  funext l
  exact deriv_sub_const (f := Frenet.torsion η) (x := l) (lam / 2)

section Jets

variable {η : ℝ → E3} (hs : ContDiff ℝ ∞ η) (hk : ∀ l, 0 < Frenet.curvature η l)
include hs hk

theorem jets_smooth :
    ContDiff ℝ ∞ (Frenet.curvature η) ∧ ContDiff ℝ ∞ (xf η) ∧ ContDiff ℝ ∞ (deriv (xf η)) ∧
    ContDiff ℝ ∞ (deriv (deriv (xf η))) ∧ ContDiff ℝ ∞ (Frenet.torsion η) ∧
    ContDiff ℝ ∞ (deriv (Frenet.torsion η)) ∧ ContDiff ℝ ∞ (deriv (deriv (Frenet.torsion η))) ∧
    ContDiff ℝ ∞ (wf η) := by
  have hx := contDiff_xf hs hk
  have hx1 := (contDiff_infty_iff_deriv.1 hx).2
  have ht := contDiff_torsion hs hk
  have ht1 := (contDiff_infty_iff_deriv.1 ht).2
  exact ⟨contDiff_curvature hs hk, hx, hx1, (contDiff_infty_iff_deriv.1 hx1).2, ht, ht1,
    (contDiff_infty_iff_deriv.1 ht1).2, contDiff_wf hs hk⟩

theorem deriv_curvature_eq (l : ℝ) :
    deriv (Frenet.curvature η) l = Frenet.curvature η l * xf η l := by
  have := (hk l).ne'
  unfold xf
  field_simp

theorem hasDerivAt_wf (l : ℝ) : HasDerivAt (wf η) (2 * wf η l * xf η l) l := by
  have h := (hasDerivAt_of_smooth (jets_smooth hs hk).1 l).fun_pow 2
  rw [deriv_curvature_eq hs hk] at h
  exact h.congr_deriv (by unfold wf; norm_num; ring)

theorem hasDerivAt_wtf (l : ℝ) :
    HasDerivAt (wtf η) (2 * wf η l * xf η l * Frenet.torsion η l +
      wf η l * deriv (Frenet.torsion η) l) l :=
  (hasDerivAt_wf hs hk l).fun_mul (hasDerivAt_of_smooth (jets_smooth hs hk).2.2.2.2.1 l)

theorem deriv_wtf_eq :
    deriv (wtf η) = fun l => 2 * wf η l * xf η l * Frenet.torsion η l +
      wf η l * deriv (Frenet.torsion η) l :=
  funext fun l => (hasDerivAt_wtf hs hk l).deriv

/-- `(wτ)'' = w(4x²τ + 2x'τ + 4xτ' + τ'')`. -/
theorem deriv_deriv_wtf (l : ℝ) :
    deriv (deriv (wtf η)) l = wf η l * (4 * xf η l ^ 2 * Frenet.torsion η l +
      2 * deriv (xf η) l * Frenet.torsion η l + 4 * xf η l * deriv (Frenet.torsion η) l +
      deriv (deriv (Frenet.torsion η)) l) := by
  obtain ⟨-, hx, hx1, -, ht, ht1, -, -⟩ := jets_smooth hs hk
  have hw := hasDerivAt_wf hs hk l
  have hx' := hasDerivAt_of_smooth hx l
  have ht' := hasDerivAt_of_smooth ht l
  have ht1' := hasDerivAt_of_smooth ht1 l
  have h := (((hw.const_mul 2).fun_mul hx').fun_mul ht').fun_add (hw.fun_mul ht1')
  rw [deriv_wtf_eq hs hk, h.deriv]
  ring

theorem differentiable_deriv_wtf : Differentiable ℝ (deriv (wtf η)) := by
  obtain ⟨-, hx, -, -, ht, ht1, -, hw⟩ := jets_smooth hs hk
  rw [deriv_wtf_eq hs hk]
  have h1 := hw.differentiable (by simp)
  have h2 := hx.differentiable (by simp)
  have h3 := ht.differentiable (by simp)
  have h4 := ht1.differentiable (by simp)
  exact (((h1.const_mul 2).fun_mul h2).fun_mul h3).fun_add (h1.fun_mul h4)

/-- `S'` for the moment `S` of `ZeroHessianMoments` with constant `E`. -/
theorem hasDerivAt_S (E lam l : ℝ) :
    HasDerivAt (Moments.S E (xf η) (yf η lam))
      (xf η l * deriv (deriv (Frenet.torsion η)) l - yf η lam l * deriv (deriv (xf η)) l +
        (2 * xf η l * deriv (xf η) l + 2 * yf η lam l * deriv (Frenet.torsion η) l) *
          yf η lam l +
        (E + Moments.r (xf η) (yf η lam) l) * deriv (Frenet.torsion η) l) l := by
  obtain ⟨-, hx, hx1, -, ht, ht1, -, -⟩ := jets_smooth hs hk
  have hx' := hasDerivAt_of_smooth hx l
  have hx1' := hasDerivAt_of_smooth hx1 l
  have hy' : HasDerivAt (yf η lam) (deriv (Frenet.torsion η) l) l :=
    (hasDerivAt_of_smooth ht l).sub_const (lam / 2)
  have hy1' : HasDerivAt (deriv (yf η lam)) (deriv (deriv (Frenet.torsion η)) l) l := by
    rw [deriv_yf η lam]
    exact hasDerivAt_of_smooth ht1 l
  have hr : HasDerivAt (Moments.r (xf η) (yf η lam))
      (2 * xf η l * deriv (xf η) l + 2 * yf η lam l * deriv (Frenet.torsion η) l) l := by
    have := (hx'.fun_pow 2).fun_add (hy'.fun_pow 2)
    exact this.congr_deriv (by norm_num)
  have h := ((hx'.fun_mul hy1').fun_sub (hy'.fun_mul hx1')).fun_add ((hr.const_add E).fun_mul hy')
  exact h.congr_deriv (by rw [deriv_yf η lam]; ring)

theorem contDiff_S (E lam : ℝ) : ContDiff ℝ ∞ (Moments.S E (xf η) (yf η lam)) := by
  obtain ⟨-, hx, hx1, -, ht, ht1, -, -⟩ := jets_smooth hs hk
  have hy : ContDiff ℝ ∞ (yf η lam) := contDiff_yf hs hk lam
  have hy1 : ContDiff ℝ ∞ (deriv (yf η lam)) := by rw [deriv_yf η lam]; exact ht1
  unfold Moments.S Moments.r
  exact ((hx.mul hy1).sub (hy.mul hx1)).add
    ((contDiff_const.add ((hx.pow 2).add (hy.pow 2))).mul hy)

end Jets

end QS.ZeroMoment
