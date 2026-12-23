module

public import QS.Proofs.FlatFrontierPair
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! The two-point test is nondegenerate for every real phase shift j, as
long as the positive normalized strengths G at the two points differ. -/

public section

namespace QS.FrontierPair

open Filter Topology Matrix FrontierRows FrontierStrip FrontierSeq FrontierSeq.Scale
open scoped ContDiff

theorem limit_det {A B : Test} (p : Plane) (x : ℝ) (a b g h j : ℂ)
    (ha : A ((0,p),x) = ![a*g,0,a]) (hb : B ((0,p),x) = ![b*(h+j^2),b*(-2*j),b]) :
    (mat A B ((0,p),x)).det = a^2 * b^2 * ((h-g+j^2)^2 + 4*j^2*g) := by
  have he : mat A B ((0,p),x) =
      !![a*g,0,a,0; 0,a*g,0,a; b*(h+j^2),b*(-2*j),b,0; 0,b*(h+j^2),b*(-2*j),b] := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [mat,pad,next,u,ha,hb]
  rw [he,Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  ring

theorem gap {g h j : ℝ} (hg : 0 < g) (he : h ≠ g) :
    ((h : ℂ) - g + (j : ℂ)^2)^2 + 4*(j : ℂ)^2*g ≠ 0 := by
  have H : 0 < (h-g+j^2)^2 + 4*j^2*g := by
    by_cases hj : j = 0
    · simpa [hj] using sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  exact_mod_cast H.ne'

theorem obstruction {A B : Test} {s : Scale} {x : ℕ → ℝ} {p : ℕ → Param} {b : Param}
    {g : Curve} {c : ℕ → ℂ}
    (hp : Tendsto p atTop (𝓝 b)) (hx : Tendsto x atTop (𝓝 0))
    (ha : ContDiffAt ℝ ∞ A (b,0)) (hb : ContDiffAt ℝ ∞ B (b,0))
    (hs : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ A (p i,x i) ∧ ContDiffAt ℝ ∞ B (p i,x i))
    (hv : Visible (fun z => (mat A B (b,z)).det))
    (hg : s.Jet x 1 g) (hc : s.Ord (-1) c) (hu : ∀ᶠ i in atTop, ‖c i * g i (x i)‖ = 1)
    (he : s.Jet x 2 (fun i => eval A (p i) (g i)))
    (hf : s.Jet x 2 (fun i => eval B (p i) (g i))) : False := by
  obtain ⟨j,hj⟩ := hv.ne
  apply hj
  have hnext (C : Test) (hC : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ C (p i,x i))
      (h : s.Jet x 2 (fun i => eval C (p i) (g i))) :
      s.Jet x 2 (fun i z => next C (p i,z) ⬝ᵥ jets (p i) (g i) z) := by
    have hu' := s.limit (u_smooth.continuous.continuousAt.tendsto.comp hp)
    refine (h.diff.left (hu'.jet x)).congr ?_
    filter_upwards [hC,hg.smooth] with i hi hgi
    exact next_eval hi hgi
  refine force_flat_det (M := mat A B) (g := fun i z => jets (p i) (g i) z)
    hp hx (smooth_mat ha hb) (hs.mono fun _ h => smooth_mat h.1 h.2) (by norm_num : (1:ℝ) < 2)
    hg hc hu ?_ j
  intro l
  fin_cases l
  · exact he
  · exact hnext A (hs.mono fun _ h => h.1) he
  · exact hf
  · exact hnext B (hs.mono fun _ h => h.2) hf

end QS.FrontierPair
