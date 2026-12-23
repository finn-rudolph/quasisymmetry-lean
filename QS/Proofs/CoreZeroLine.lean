module

public import QS.Proofs.CoreZeroTaylor
public import QS.Statements.MagneticTimeAnalytic
import QS.Proofs.NonzeroJoinGeometry
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Propagation from Taylor data at one point. Use only trajectory analyticity from
`MagneticTimeAnalytic`, separately for γ and Φ(w,γ). -/

public section

namespace QS.CoreZero

open Set Filter Topology MagneticTime

variable {U : Set E3} {B K : E3 → E3} {p : E3 → ℝ} {I : Set ℝ}
  {f g : ℝ → E3} {o e : E3} {w t : ℝ} {Φ : ℝ → E3 → E3}

theorem vanish_analytic (hf : AnalyticAt ℝ f t)
    (h : ∀ n, iteratedDeriv n f t = 0) : ∀ᶠ s in 𝓝 t, f s = 0 := by
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have hc := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (n := analyticOrderNatAt f t + 1) hf).mpr fun i _ => h i
  rw [← Nat.cast_analyticOrderNatAt hn] at hc
  exact (Nat.not_succ_le_self _ (by exact_mod_cast hc))

theorem trajectory_diff (h : IsScalarMHD U B p) (hg : IsMagneticTrajectory U B I g)
    (n : ℕ) (ht : t ∈ I) :
    HasDerivAt (fun s => lieCoeff B n (g s)) (lieCoeff B (n+1) (g t)) t :=
  (dif h.isOpen (contDiffOn_lieCoeff h.isOpen h.field_smooth n) (hg.interior ht)).hasFDerivAt
    |>.comp_hasDerivAt t ((hg.velocity t ht).hasDerivAt (hg.isOpen.mem_nhds ht))

theorem iterated_difference (h : IsScalarMHD U B p) (hf : IsMagneticTrajectory U B I f)
    (hg : IsMagneticTrajectory U B I g) (o e : E3) (w : ℝ) (n : ℕ) :
    ∀ t ∈ I, iteratedDeriv n (fun s => f s - rotatePoint o e w (g s)) t =
      lieCoeff B n (f t) - rotatePoint (center n o) e w (lieCoeff B n (g t)) := by
  induction n with
  | zero => intro t _; simp [center, lieCoeff_zero]
  | succ n ih =>
    intro t ht
    have eq : iteratedDeriv n (fun s => f s - rotatePoint o e w (g s)) =ᶠ[𝓝 t]
        fun s => lieCoeff B n (f s) - rotatePoint (center n o) e w (lieCoeff B n (g s)) := by
      filter_upwards [hg.isOpen.mem_nhds ht] with s hs
      exact ih s hs
    rw [iteratedDeriv_succ, eq.deriv_eq]
    have dh := (hasFDerivAt_rotatePoint (center n o) e w _).comp_hasDerivAt t
      (trajectory_diff h hg n ht)
    have dd := ((trajectory_diff h hf n ht).sub dh).deriv
    change deriv (fun s => lieCoeff B n (f s) - rotatePoint (center n o) e w (lieCoeff B n (g s))) t = _ at dd
    simpa only [Function.comp_def, center, Nat.succ_ne_zero, ite_false,
      rotatePoint_eq_rotateCLM, zero_add, sub_zero] using dd

theorem propagate_data (ha : MagneticTimeAnalytic) (h : IsScalarMHD U B p)
    (hf : IsMagneticTrajectory U B I f) (hg : IsMagneticTrajectory U B I g) (ht : t ∈ I)
    (jet : ∀ n, lieCoeff B n (f t) = rotatePoint (center n o) e w (lieCoeff B n (g t))) :
    ∀ s ∈ I, f s = rotatePoint o e w (g s) := by
  have af := (ha U B p h).1 _ _ hf
  have ag := (ha U B p h).1 _ _ hg
  have ar : AnalyticOnNhd ℝ (fun s => rotatePoint o e w (g s)) I := by
    intro s hs
    simp only [rotatePoint_eq_rotateCLM]
    exact analyticAt_const.add
      (((rotateCLM e w).analyticAt _).comp ((ag s hs).sub analyticAt_const))
  have ev := vanish_analytic (f := fun s => f s - rotatePoint o e w (g s))
    ((af t ht).sub (ar t ht)) fun n =>
      (iterated_difference h hf hg o e w n t ht).trans (sub_eq_zero.mpr (jet n))
  exact af.eqOn_of_preconnected_of_eventuallyEq ar hg.interval.isPreconnected ht
    (ev.mono fun _ hs => sub_eq_zero.mp hs)

theorem image_trajectory (h : IsScalarMHD U B p) (hg : IsMagneticTrajectory U B I g)
    (act : IsFreeCircleAction U Φ K)
    (inv : ∀ x ∈ U, ∀ u : ℝ, fderiv ℝ (Φ u) x (B x) = B (Φ u x)) (w : ℝ) :
    IsMagneticTrajectory U B I (fun s => Φ w (g s)) := by
  refine ⟨hg.isOpen, hg.interval, hg.nonempty,
    fun _ hs => (act.image_eq w) ▸ mem_image_of_mem _ (hg.interior hs), ?_⟩
  intro s hs
  have hx := hg.interior hs
  have d := dif h.isOpen (NonzeroJoin.contDiffOn_flow_slice act w) hx
  have dv := d.hasFDerivAt.comp_hasDerivAt s
    ((hg.velocity s hs).hasDerivAt (hg.isOpen.mem_nhds hs))
  rw [inv _ hx w] at dv
  exact dv.hasDerivWithinAt

end QS.CoreZero
