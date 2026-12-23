module

public import QS.Proofs.FlatFrontierFixedShape
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.LinearCombination

/-! Reflection in the arclength parameter. Reflecting successively
in two turns translates a primitive whose derivative depends only on x.
The primitive is periodic, so its values at the turns agree. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

theorem acceleration_reflect {x g : ℝ → ℝ} {a b : ℝ}
    (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (hx : ∀ t, x t ∈ Icc a b) (hd : Differentiable ℝ x)
    (hdd : ∀ t, HasDerivAt (deriv x) (g (x t)) t)
    {t : ℝ} (ht : deriv x t = 0) (u : ℝ) : x (t+u) = x (t-u) := by
  obtain ⟨K,hK⟩ := hg.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  let v (_ : ℝ) (p : Plane) := (p.2, g p.1)
  let S (_ : ℝ) := {p : Plane | p.1 ∈ Icc a b}
  have hlip : ∀ t, LipschitzOnWith (max 1 K) (v t) (S t) := by
    intro t
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [Prod.dist_eq,Prod.dist_eq]
    change max (dist p.2 q.2) (dist (g p.1) (g q.1)) ≤ _
    apply max_le
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity)
        (by simp))
    · exact (hK.dist_le_mul _ hp _ hq).trans
        (mul_le_mul (by simp) (le_max_left _ _) dist_nonneg (by positivity))
  let f (z : ℝ) := (x (t+z),deriv x (t+z))
  let h (z : ℝ) := (x (t-z),-deriv x (t-z))
  have hf (z) : HasDerivAt f (v z (f z)) z ∧ f z ∈ S z :=
    ⟨(((hd (t+z)).hasDerivAt).comp_const_add t z).prodMk ((hdd _).comp_const_add t z),hx _⟩
  have hh (z) : HasDerivAt h (v z (h z)) z ∧ h z ∈ S z := by
    refine ⟨?_,hx _⟩
    have hh := ((hdd (t-z)).comp_const_sub t z).neg
    rw [neg_neg] at hh
    exact (((hd (t-z)).hasDerivAt).comp_const_sub t z).prodMk hh
  have he : f 0 = h 0 := by simp [f,h,ht]
  exact congrArg Prod.fst (congrFun (ODE_solution_unique_univ hlip hf hh he) u)

theorem primitive_reflect {x j g : ℝ → ℝ} {m : ℝ}
    (he : ∀ u, x (m+u) = x (m-u)) (hd : ∀ t, HasDerivAt j (g (x t)) t) (t : ℝ) :
    j (2*m-t) + j t = 2*j m := by
  have hz (u : ℝ) : HasDerivAt (fun v => j (m+v) + j (m-v)) 0 u := by
    refine (((hd (m+u)).comp_const_add m u).add ((hd (m-u)).comp_const_sub m u)).congr_deriv ?_
    rw [he,add_neg_cancel]
  have h := is_const_of_deriv_eq_zero (fun z => (hz z).differentiableAt)
    (fun z => (hz z).deriv) (m-t) 0
  rwa [show m + (m-t) = 2*m-t by ring,sub_sub_cancel,add_zero,sub_zero,← two_mul] at h

theorem primitive_turns {x j g : ℝ → ℝ} {L a b : ℝ} (hL : 0 < L)
    (ha : ∀ u, x (a+u) = x (a-u)) (hb : ∀ u, x (b+u) = x (b-u))
    (hd : ∀ t, HasDerivAt j (g (x t)) t) (hp : Function.Periodic j L) : j a = j b := by
  have hc : Continuous j := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨m,hm,hu⟩ := (isCompact_Icc (a := 0) (b := L)).exists_isMaxOn
    (nonempty_Icc.mpr hL.le) hc.continuousOn
  have hmax (z) : j z ≤ j m := by
    obtain ⟨u,ht,he⟩ := hp.exists_mem_Ico₀ hL z
    rw [he]
    exact hu ⟨ht.1,ht.2.le⟩
  linarith [primitive_reflect ha hd m, primitive_reflect hb hd m,
    primitive_reflect ha hd (2*b-m),primitive_reflect hb hd (2*a-m),
    hmax (2*a-(2*b-m)),hmax (2*b-(2*a-m))]

namespace Shell

variable {d : FlatCollar} (hv : d.Valid) (s : Shell d)

noncomputable def speed (x : ℝ) := 4 * x * ((x*s.F-s.A^2)⁻¹ *
  (x*s.F-s.A^2-x*(s.K-s.P*x/2)^2))

noncomputable def acc (x : ℝ) := deriv s.speed x / 2

theorem speed_smooth {x} (hx : x ∈ Icc s.a s.b) : ContDiffAt ℝ ∞ s.speed x := by
  have hn := (s.den_pos hx).ne'
  unfold speed
  fun_prop (disch := assumption)

theorem acc_smooth : ContDiffOn ℝ ∞ s.acc (Icc s.a s.b) :=
  fun _ hx => (((s.speed_smooth hx).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt.div_const 2

include hv

theorem speed_eq (t : ℝ) : deriv (squareR d) t ^ 2 = s.speed (squareR d t) := by
  have ha : d.scaleT (0,t) ^ 2 = 1 := by rw [← sq_abs,scale_abs hv,one_pow]
  rw [(square_deriv hv t).deriv,mul_pow,mul_pow,mul_pow,ha,s.radial t,s.ell_sq hv,speed,squareR]
  ring

theorem smooth_x : ContDiff ℝ ∞ (squareR d) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  have h := (over_base hv le_rfl hv.regular.smooth_rho).smooth (0,t) ⟨le_rfl,hv.width.le⟩
  exact (h.comp t (f := fun z => ((0:ℝ),z)) (contDiffAt_const.prodMk contDiffAt_id)).pow 2

theorem acc_eq (m : ℝ) : HasDerivAt (deriv (squareR d)) (s.acc (squareR d m)) m := by
  let x := squareR d
  have hx : ContDiff ℝ ∞ x := smooth_x hv
  have hx' : ContDiff ℝ ∞ (deriv x) := (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hx'' : ContDiff ℝ ∞ (deriv (deriv x)) := (hx'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have he : deriv (deriv x) m = s.acc (x m) := by
    refine s.off_turn hx''.continuous
      (s.acc_smooth.continuousOn.comp_continuous hx.continuous s.mem) ?_ m
    intro t ht
    have hne : deriv x t ≠ 0 := by
      rw [show deriv x t = _ from (square_deriv hv t).deriv]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (radius_pos hv t).ne')
        (mul_ne_zero (hv.scaleT_ne (center_box hv)) ht)
    have h₁ := (hx'.differentiable (by simp) t).hasDerivAt
    have h₂ := ((s.speed_smooth (s.mem t)).differentiableAt (by simp)).hasDerivAt.comp t
      (hx.differentiable (by simp) t).hasDerivAt
    have hh := (h₁.mul h₁).unique (h₂.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (sq (deriv x z)).symm.trans (s.speed_eq hv z)))
    apply mul_right_cancel₀ hne
    change deriv (deriv x) t * deriv x t = deriv s.speed (x t) / 2 * deriv x t
    linear_combination hh / 2
  exact (hx'.differentiable (by simp) m).hasDerivAt.congr_deriv he

include s in
theorem reflect {m} (ht : radialT d m = 0) (u : ℝ) :
    squareR d (m+u) = squareR d (m-u) := by
  refine acceleration_reflect s.acc_smooth s.mem ((smooth_x hv).differentiable (by simp))
    (s.acc_eq hv) ?_ u
  rw [(square_deriv hv m).deriv,ht,mul_zero,mul_zero]

end Shell

end QS.FlatFixed
