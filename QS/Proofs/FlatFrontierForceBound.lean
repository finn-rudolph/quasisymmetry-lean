module

public import QS.Proofs.FlatFrontierFullDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! Collect the finitely many residuals and their transverse derivatives
into one sequence of higher order than a peak. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq

variable {s : Scale} {k : ℝ} {a : ℕ → ℂ}

theorem order_norm (h : s.Ord k a) : s.Ord k (fun i => (‖a i‖ : ℂ)) := by
  apply Scale.ord_of_bound
  intro b hb
  obtain ⟨C,-,hh⟩ := h.norm_le hb
  exact ⟨C,by simpa using hh⟩

theorem order_vec {v : ℕ → Vec} (h : ∀ j, s.Ord k (fun i => v i j)) :
    s.Ord k (fun i => (‖v i‖ : ℂ)) := by
  have H := Scale.sum Finset.univ (f := fun j i => (‖v i j‖ : ℂ)) (fun j _ => order_norm (h j))
  apply Scale.ord_of_bound
  intro b hb
  obtain ⟨C,-,hh⟩ := H.norm_le hb
  refine ⟨C,?_⟩
  filter_upwards [hh] with i hi
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hi
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_norm] using
    (show ‖v i‖ ≤ _ from (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg
      (s := Finset.univ) (f := fun j => ‖v i j‖) fun _ _ => norm_nonneg _)).mpr
      (fun j => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) |>.trans hi)

theorem order_vecX {x : ℕ → ℝ} {v : ℕ → ℝ → Vec}
    (h : ∀ j, s.Jet x k (fun i z => v i z j)) :
    s.Ord k (fun i => (‖deriv (v i) (x i)‖ : ℂ)) := by
  apply order_vec
  intro j
  apply (h j).diff.value.congr
  filter_upwards [Filter.eventually_all.mpr fun j => (h j).smooth] with i hi
  rw [deriv_pi (fun l => (hi l).differentiableAt (by simp))]

structure Cost (W : Full) (d : FlatCollar) (G : E3 → E3) (n : ℤ) (y : Plane) (e : ℝ) : Prop where
  U : ‖W.fast d G n y‖ ≤ e
  W' : ‖W.slowEq d G n y‖ ≤ e
  row : ‖W.row d G n y‖ ≤ e
  V : ‖chartX (W.fast d G n) y‖ ≤ e
  R : ‖chartX (W.slowEq d G n) y‖ ≤ e
  rowX : ‖chartX (W.row d G n) y‖ ≤ e

theorem Forcing.bound {d : FlatCollar} {G : E3 → E3} {W : Full} (h : Forcing W d G)
    (q : Sample d) (hn : q.scale.Ord 0 (fun i => (q.n i : ℂ))) (m : ℕ → ℝ) :
    ∃ k : ℝ, 1 < k ∧ ∃ e : ℕ → ℂ, q.scale.Ord k e ∧
      ∀ i, Cost W d G (q.n i) (q.x i,m i) ‖e i‖ := by
  obtain ⟨k,hk,hU,hW,hL⟩ := h q hn m
  have h1 := order_vec (v := fun i => W.fast d G (q.n i) (q.x i,m i)) fun j => (hU j).value
  have h2 := order_norm hW.value
  have h3 := order_vec (v := fun i => W.row d G (q.n i) (q.x i,m i)) fun j => (hL j).value
  have h4 := order_vecX (v := fun i z => W.fast d G (q.n i) (z,m i)) hU
  have h5 := order_norm hW.diff.value
  have h6 := order_vecX (v := fun i z => W.row d G (q.n i) (z,m i)) hL
  refine ⟨k,hk,_,(((((h1.add h2).add h3).add h4).add h5).add h6),fun i => ?_⟩
  simp only [← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  constructor <;> refine le_trans ?_ (le_abs_self _) <;>
    change _ ≤ ‖W.fast d G (q.n i) (q.x i,m i)‖ + ‖W.slowEq d G (q.n i) (q.x i,m i)‖ +
      ‖W.row d G (q.n i) (q.x i,m i)‖ + ‖chartX (W.fast d G (q.n i)) (q.x i,m i)‖ +
      ‖chartX (W.slowEq d G (q.n i)) (q.x i,m i)‖ + ‖chartX (W.row d G (q.n i)) (q.x i,m i)‖ <;>
    linarith only [norm_nonneg (W.fast d G (q.n i) (q.x i,m i)),
      norm_nonneg (W.slowEq d G (q.n i) (q.x i,m i)),norm_nonneg (W.row d G (q.n i) (q.x i,m i)),
      norm_nonneg (chartX (W.fast d G (q.n i)) (q.x i,m i)),
      norm_nonneg (chartX (W.slowEq d G (q.n i)) (q.x i,m i)),
      norm_nonneg (chartX (W.row d G (q.n i)) (q.x i,m i))]

end QS.FrontierOrbit
